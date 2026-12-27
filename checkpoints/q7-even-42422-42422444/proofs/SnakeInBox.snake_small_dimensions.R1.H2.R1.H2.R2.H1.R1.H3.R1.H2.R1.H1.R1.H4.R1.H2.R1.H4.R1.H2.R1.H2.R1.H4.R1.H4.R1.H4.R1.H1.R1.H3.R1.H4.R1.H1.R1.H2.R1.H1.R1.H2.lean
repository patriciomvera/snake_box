import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s40379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 7305649328194964455450) (lf 57349)) (node (lf 12953329823) (lf 963886877550231636) (lf 8191327260602071187536) (lf 12953329823)) (node (lf 4362477601) (lf 98962489540660) (lf 4362477601) (lf 4362477601)) (node (lf 1794139) (lf 7674638242969750470664) (lf 1794139) (lf 1794139))) (node (node (lf 1138699) (lf 3440975) (lf 7305793446681575456800) (lf 1138699)) (node (lf 129204227498147) (lf 7084324429206577840156) (lf 129204227498147) (lf 129204227498147)) (node (lf 47834057990211) (lf 8043699256020504772672) (lf 47834057990211) (lf 47834057990211)) (node (lf 15369789603) (lf 1044912086343401484) (lf 15369789603) (lf 15369789603))) (node (node (lf 10403094675) (lf 1105931) (lf 7010591501604692099110) (lf 10403094675)) (node (lf 105564995961004) (lf 125355869110316) (lf 105564995961004) (lf 105564995961004)) (node (lf 130306155323595) (lf 981896875395989580) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 8560226075896518934540) (lf 15906726093) (lf 15906726093))) (node (node (lf 6862900449933387776138) (lf 94567328907308) (lf 8560181059691454447664) (lf 6862900449933387776138)) (node (lf 12953526453) (lf 125358553464916) (lf 12953526453) (lf 12953526453)) (node (lf 5704933443) (lf 828737101985136648) (lf 5704933443) (lf 5704933443)) (node (lf 794689) (lf 909815090625380374) (lf 794689) (lf 794689)))) (node (node (node (lf 1335429) (lf 3244337) (lf 8191183115727181119514) (lf 1335429)) (node (lf 15235080355) (lf 117656804655190) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 7527136373262611120182) (lf 4765294659) (lf 4765294659)) (node (lf 999920078253801626) (lf 8560145008904202862600) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 81000834017453136398098442) (lf 3473751) (lf 8560262115688654241824) (lf 81000834017453136398098442)) (node (lf 103915728511147) (lf 8412535038512355262492) (lf 103915728511147) (lf 103915728511147)) (node (lf 57729259987013) (lf 8486466149786613104704) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307766132901) (lf 7674566187574735667212) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10537312389) (lf 963856091493089308) (lf 7674737338654227218470) (lf 10537312389)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 8707800064226900869260) (lf 1035945568885276758) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925351) (lf 7305631310497920057364) (lf 1925351) (lf 1925351))) (node (node (lf 103914654638235) (lf 954863185889493046) (lf 7969885253729721565240) (lf 103914654638235)) (node (lf 855787295844221098) (lf 15704342624) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 46734814781461) (lf 7969687068957837836296) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211529) (lf 792726996127137814) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 6789140497428692369440) (lf 4630585349)) (node (lf 810742502000967812) (lf 125353654517856) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336097181763) (lf 8634031089679745056822) (lf 42336097181763) (lf 42336097181763)) (node (lf 105784551419033653416149022) (lf 7969930263337716285448) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 385035) (lf 3514795) (lf 7305739405685070168100) (lf 385035)) (node (lf 8707655931444491223180) (lf 1053928081825792028) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 57729796874249) (lf 8855473088855513284672) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 7231889365801174908940) (lf 15638257863) (lf 15638257863))) (node (node (lf 84023517546408279781031942) (lf 12886040640) (lf 7674674290458467172394) (lf 84023517546408279781031942)) (node (lf 846777897163571348) (lf 12483035194) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 13893198023) (lf 5903588682303826657288) (lf 13893198023) (lf 13893198023)) (node (lf 16174948529) (lf 7453313349478921994260) (lf 16174948529) (lf 16174948529))) (node (node (lf 8117414157133615939724) (lf 105562445185088) (lf 8560181067388035842110) (lf 8117414157133615939724)) (node (lf 1564735) (lf 864785691287486508) (lf 1564735) (lf 1564735)) (node (lf 990910679573102740) (lf 6272631650169745866760) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3326223) (lf 891813885987192854) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 7453250305681208459296) (lf 13221798021)) (node (lf 1035923583015338118) (lf 94568469331996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111747289221) (lf 102261024423994) (lf 117111747289221) (lf 117111747289221)) (node (lf 6510338081) (lf 7305577262904345001996) (lf 6510338081) (lf 6510338081))) (node (node (lf 1140957193) (lf 3285391) (lf 7674755351953225105444) (lf 1140957193)) (node (lf 12819226795) (lf 8634040082585348653084) (lf 12819226795) (lf 12819226795)) (node (lf 8043708269824413548682) (lf 119853210615880) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175145191) (lf 8560117989505461846028) (lf 16175145191) (lf 16175145191))) (node (node (lf 1269787) (lf 15301640203) (lf 7010591507102250238000) (lf 1269787)) (node (lf 855785096552530086) (lf 14362001480) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 53331750363153) (lf 6124985639985762959368) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 7969930269934786052116) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966595743) (lf 128652189450312) (lf 8560262135479863541828) (lf 14966595743)) (node (lf 12953575599) (lf 1053936877919010860) (lf 12953575599) (lf 12953575599)) (node (lf 122060287959250) (lf 7674593206973476683784) (lf 122060287959250) (lf 122060287959250)) (node (lf 3277083) (lf 936859778536783894) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548869) (lf 3326247) (lf 7305658335394219212826) (lf 548869)) (node (lf 2617548835) (lf 981901273039798283) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 8633995059783214399540) (lf 106115691389105) (lf 106115691389105)) (node (lf 1558295504352788506) (lf 7231952413996934955016) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 614411) (lf 3244369) (lf 8191237162221244547104) (lf 614411)) (node (lf 8633859947400709554314) (lf 774704904257503260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98530627489893313900199942) (lf 8633995066380284166208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442787) (lf 7231817308207136849932) (lf 15772442787) (lf 15772442787))) (node (node (lf 14161240211) (lf 9328918535) (lf 7674674288259443916838) (lf 14161240211)) (node (lf 131954281685164) (lf 100067638165556) (lf 131954281685164) (lf 131954281685164)) (node (lf 112713566560397) (lf 963886874932985940) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 936830091722407956) (lf 16175177901) (lf 16175177901))) (node (node (lf 8043618172539877081226) (lf 819754097288069172) (lf 8560199074089963962416) (lf 8043618172539877081226)) (node (lf 1531963) (lf 119861129461846) (lf 1531963) (lf 1531963)) (node (lf 6107586579) (lf 909801896485765128) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 792723697592205334) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3473717) (lf 7453367395972985421850) (lf 1597575)) (node (lf 1351717) (lf 1035945571099918422) (lf 1351717) (lf 1351717)) (node (lf 6644392003) (lf 8412580088802280210486) (lf 6644392003) (lf 6644392003)) (node (lf 14832853197) (lf 7969876220142187741192) (lf 14832853197) (lf 14832853197))) (node (node (lf 112711552835717) (lf 3277145) (lf 7453232293481722200100) (lf 112711552835717)) (node (lf 95119232770189) (lf 864776895194464284) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120453641) (lf 8412697187890150195264) (lf 44535120453641) (lf 44535120453641)) (node (lf 1044961022799544484) (lf 7231862344203410636812) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 14295408773) (lf 1053928084040663068) (lf 7674755353052736733222) (lf 14295408773)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 1695823) (lf 1035947767908532314) (lf 1695823) (lf 1695823)) (node (lf 1925295) (lf 7231862348601457147924) (lf 1925295) (lf 1925295))) (node (node (lf 121506572230805) (lf 1080963975187660854) (lf 7969903268128231079992) (lf 121506572230805)) (node (lf 855786745484361882) (lf 128658296356966) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12544182333624451366932) (lf 6272613635771236352008) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326217) (lf 999892582073188374) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3244351) (lf 7674584212968361459744) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 128649974775819) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042021443) (lf 1026920777310273590) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070935) (lf 8560262102494514708488) (lf 14967070935) (lf 14967070935))) (node (node (lf 647215) (lf 3506533) (lf 7305766427282834440228) (lf 647215)) (node (lf 1433647) (lf 918820092333621276) (lf 1433647) (lf 1433647)) (node (lf 1663051) (lf 112156629106760) (lf 1663051) (lf 1663051)) (node (lf 15504007335) (lf 7969759128750899150860) (lf 15504007335) (lf 15504007335))) (node (node (lf 12416360585) (lf 13690830859) (lf 7305793452179133595690) (lf 12416360585)) (node (lf 1499191) (lf 12885491776) (lf 1499191) (lf 1499191)) (node (lf 1695943) (lf 6493884492663606050824) (lf 1695943) (lf 1695943)) (node (lf 132506789224625) (lf 7305793440084505690132) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214846491) (lf 112159514787912) (lf 8560199081786545356862) (lf 2214846491)) (node (lf 34638576148527) (lf 864785692898099244) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232775720983) (lf 7305649318299359805448) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 891817184522125334) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3408201) (lf 7305703374689027883040) (lf 319495)) (node (lf 1400875) (lf 105563585773596) (lf 1400875) (lf 1400875)) (node (lf 954875284410613892) (lf 1080966172667281466) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 12986944728738332016672) (lf 8191020978444014092300) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 2214731785) (lf 3424627) (lf 8560226089090658467876) (lf 2214731785)) (node (lf 1564847) (lf 1080949679992864796) (lf 1564847) (lf 1564847)) (node (lf 8634058124478159274122) (lf 126450683084872) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 58830516477995) (lf 7453367388276404027404) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 85231410240267290920763402) (lf 15436177510) (lf 7674674293757002055728) (lf 85231410240267290920763402)) (node (lf 104465887019174) (lf 15435874376) (lf 104465887019174) (lf 104465887019174)) (node (lf 101553901350691461298487312) (lf 7231790284410349322248) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1900728) (lf 882790193923571734) (lf 1900728) (lf 1900728))) (node (node (lf 1318945) (lf 963882479503720524) (lf 8191264204709729747014) (lf 1318945)) (node (lf 12819325103) (lf 819754094670823476) (lf 12819325103) (lf 12819325103)) (node (lf 1777753) (lf 6494019600652427411464) (lf 1777753) (lf 1777753)) (node (lf 3440925) (lf 999913472794427414) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548875) (lf 3260715) (lf 6789167515727921758234) (lf 548875)) (node (lf 6644097059) (lf 1026937272333533268) (lf 6644097059) (lf 6644097059)) (node (lf 106115557105825) (lf 1026919677798645812) (lf 106115557105825) (lf 106115557105825)) (node (lf 121510733439131) (lf 7969822176946659196936) (lf 121510733439131) (lf 121510733439131))) (node (node (lf 1663115) (lf 3391829) (lf 7969885240535582031904) (lf 1663115)) (node (lf 1417261) (lf 7822230220953321111580) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 954868680561950784) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727339076) (lf 7969687071156861091852) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 10182836931262867980292) (lf 774704906874748956) (lf 7305766428382346068006) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 117659824472116) (lf 3557187619) (lf 3557187619)) (node (lf 130306155323589) (lf 1035944469373648980) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 7231817312605183361044) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15944730714125) (lf 954862082686615563) (lf 7674701319752812838968) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 131955757547606) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14295916691) (lf 1044909887320145928) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 936838887815544854) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3424567) (lf 7674737332057157451802) (lf 1335443)) (node (lf 10773348923200854310916) (lf 119855827910746) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 100062001168438) (lf 15235326147) (lf 15235326147)) (node (lf 14832738461) (lf 7674737322161552801800) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828891447050372) (lf 3473755) (lf 7453250307880231714852) (lf 918828891447050372)) (node (lf 97318390243469) (lf 8043645193033766928412) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933703852101) (lf 1026926274868412480) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273482279) (lf 8560027917512914272268) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 117110136348821) (lf 12080701492) (lf 7969930279830390702118) (lf 117110136348821)) (node (lf 1387139475112869908) (lf 126456051843126) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 5302214727) (lf 1035953265466703968) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 6789149498030877360148) (lf 1974385) (lf 1974385))) (node (node (lf 121506840682645) (lf 963872583899070522) (lf 8191291218610912624696) (lf 121506840682645)) (node (lf 12685107357) (lf 810742497369554988) (lf 12685107357) (lf 12685107357)) (node (lf 117112149942421) (lf 7231844327605877866504) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 891809487940616214) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 6789149504627947126816) (lf 10000343173)) (node (lf 56628540203047) (lf 1035953267681312868) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042086981) (lf 8486529194683838267446) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038159) (lf 5903624713299868942348) (lf 14967038159) (lf 14967038159))) (node (node (lf 1695883) (lf 3424615) (lf 7453367401470543560740) (lf 1695883)) (node (lf 3154468903) (lf 7896161312436369653788) (lf 3154468903) (lf 3154468903)) (node (lf 99740291179273090748661770) (lf 981901273039798344) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908841) (lf 7453277316283856453644) (lf 1908841) (lf 1908841))) (node (node (lf 14563942537) (lf 14228217940) (lf 8560172049193664806954) (lf 14563942537)) (node (lf 65424767508519) (lf 119859653066816) (lf 65424767508519) (lf 65424767508519)) (node (lf 53331750412361) (lf 7453115184498247565320) (lf 53331750412361) (lf 53331750412361)) (node (lf 811091) (lf 8560172037099036901396) (lf 811091) (lf 811091))) (node (node (lf 2080595991) (lf 117657073008712) (lf 7969885260326791331908) (lf 2080595991)) (node (lf 11732417495893935505438) (lf 8855301941074556616748) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 65426780905495) (lf 8560027915313891016712) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211543) (lf 909834881834975254) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3162443) (lf 7231952427191074488352) (lf 1630343)) (node (lf 90067113590792198824411146) (lf 117658213859356) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1026937276964839556) (lf 981890277923422272) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6778806339) (lf 738667307118805004) (lf 6778806339) (lf 6778806339))) (node (node (lf 5436088337) (lf 3252619) (lf 7674611237864660615206) (lf 5436088337)) (node (lf 11215908654132681342992) (lf 8855491083462813499420) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 1053967664244621384) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 7674737324360576057356) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 120407194837147) (lf 16107266160) (lf 7453340386469849055280) (lf 120407194837147)) (node (lf 171528109367350) (lf 119860458373196) (lf 171528109367350) (lf 171528109367350)) (node (lf 14027440332) (lf 7969660047360073564168) (lf 14027440332) (lf 14027440332)) (node (lf 1941725) (lf 972862187813158934) (lf 1941725) (lf 1941725))) (node (node (lf 53328528777233) (lf 112156629106699) (lf 8191327255104513048646) (lf 53328528777233)) (node (lf 7084410014100092207262) (lf 7822284277342989189172) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332287332425) (lf 7453250292487068925960) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211553) (lf 6789122479731647971354) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 7453277323980437848090) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1080980468130512980) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305052832) (lf 8634103146174271488052) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 122610245001371) (lf 7305766411889671651336) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 42334217805837) (lf 3539285) (lf 8191264183819008819232) (lf 42334217805837)) (node (lf 26941055082509) (lf 7527091322972686172188) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575865442438) (lf 8855392024062220468288) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 128108474425541) (lf 6789122472035066576908) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 12147925139) (lf 85770967253020) (lf 7453367402570055188518) (lf 12147925139)) (node (lf 12148170915) (lf 126455917625396) (lf 12148170915) (lf 12148170915)) (node (lf 121509793800333) (lf 8634112170965712289876) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175161519) (lf 7969687075554907602964) (lf 16175161519) (lf 16175161519))) (node (node (lf 1279039888305635340) (lf 1026919677798285323) (lf 7969876246530466807864) (lf 1279039888305635340)) (node (lf 103916399583387) (lf 128657491050586) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698569923) (lf 7231817306008113594376) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 891803990382395414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1089541) (lf 3359035) (lf 8560199061995336056858) (lf 1089541)) (node (lf 99517413499013) (lf 1053962168901124186) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161633475) (lf 918834385984782390) (lf 14161633475) (lf 14161633475)) (node (lf 53332690034767) (lf 7674755336560062316552) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 139271) (lf 3318163) (lf 7305703376888051138596) (lf 139271)) (node (lf 103915460010125) (lf 8633941003393546321948) (lf 103915460010125) (lf 103915460010125)) (node (lf 48933166948361) (lf 8486529200181396406336) (lf 48933166948361) (lf 48933166948361)) (node (lf 13208400238713586106406) (lf 7453232280287582666764) (lf 13208400238713586106406) (lf 13208400238713586106406))) (node (node (lf 10256632915856606773254) (lf 12214951990) (lf 7453277332776530870314) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 12482838586) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027448523) (lf 1080992560946430048) (lf 14027448523) (lf 14027448523)) (node (lf 7583965233) (lf 7453250299084138692628) (lf 7583965233) (lf 7583965233))) (node (node (lf 121506572181645) (lf 954868683179196480) (lf 8560172060188781084734) (lf 121506572181645)) (node (lf 12685058221) (lf 819749696624312364) (lf 12685058221) (lf 12685058221)) (node (lf 990910679573217476) (lf 7969714090555602108424) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3211535) (lf 999895880608120854) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 7453232291282698944544) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 1053968765702455398) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747289283) (lf 864793389479493690) (lf 117111747289283) (lf 117111747289283)) (node (lf 6510338137) (lf 6493920523659648335884) (lf 6510338137) (lf 6510338137))) (node (node (lf 1433759) (lf 3441003) (lf 7453376408669798318116) (lf 1433759)) (node (lf 11879702695) (lf 8486457122796149047324) (lf 11879702695) (lf 11879702695)) (node (lf 129206375243971) (lf 1053958868151468104) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454227529) (lf 7305739392490930634764) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 118757994430600) (lf 1106016) (lf 7674755355251759988778) (lf 118757994430600)) (node (lf 93696104730989123407855654) (lf 128655746220096) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418185) (lf 8559919828922833928200) (lf 62127843418185) (lf 62127843418185)) (node (lf 1859763) (lf 8560181044298291658772) (lf 1859763) (lf 1859763))) (node (node (lf 6375596055) (lf 9328918600) (lf 8560199085085080240196) (lf 6375596055)) (node (lf 106115691405471) (lf 954857685445673004) (lf 106115691405471) (lf 106115691405471)) (node (lf 119311441748167) (lf 7010510420318724866056) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326231) (lf 936857579513495574) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740205138888510980100) (lf 3375437) (lf 7231979448788838760480) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 128653330300956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56629748359235) (lf 1053947873035092032) (lf 56629748359235) (lf 56629748359235)) (node (lf 7181459491) (lf 891789696731103244) (lf 7181459491) (lf 7181459491))) (node (node (lf 1812111379) (lf 3416479) (lf 7305703377987562766374) (lf 1812111379)) (node (lf 106114751783085) (lf 116559775957036) (lf 106114751783085) (lf 106114751783085)) (node (lf 1495237412451287052) (lf 1080992560946430024) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15772246187) (lf 7674755338759085572108) (lf 15772246187) (lf 15772246187))) (node (node (lf 102815008776339) (lf 963864887586111532) (lf 7969876242132420296752) (lf 102815008776339)) (node (lf 12416639157) (lf 131955086458956) (lf 12416639157) (lf 12416639157)) (node (lf 16107839692) (lf 738665108095549448) (lf 16107839692) (lf 16107839692)) (node (lf 1827007) (lf 792721498568917014) (lf 1827007) (lf 1827007))) (node (node (lf 10625756967207516225552) (lf 1035940073541779532) (lf 8191291228506517274698) (lf 10625756967207516225552)) (node (lf 35738356162593) (lf 8412580087702768582708) (lf 35738356162593) (lf 35738356162593)) (node (lf 14564384981) (lf 7010555456314998652936) (lf 14564384981) (lf 14564384981)) (node (lf 3195173) (lf 7674566195271317061658) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 7453223280784909303834) (lf 90117)) (node (lf 12953329821) (lf 963886874261880843) (lf 8560262142076933308496) (lf 12953329821)) (node (lf 106115691421881) (lf 1053941275965325364) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909840411) (lf 7969786148149640167432) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 106507) (lf 3457359) (lf 7453367399271520305184) (lf 106507)) (node (lf 129205167038635) (lf 774704902646890524) (lf 129205167038635) (lf 129205167038635)) (node (lf 56630151012419) (lf 918839883542921280) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772475619) (lf 6051225687487578062860) (lf 15772475619) (lf 15772475619))) (node (node (lf 12013707411) (lf 100064618266635) (lf 7231952430489609371686) (lf 12013707411)) (node (lf 131953275027628) (lf 126455380754476) (lf 131953275027628) (lf 131953275027628)) (node (lf 114912724082829) (lf 1026932871938179148) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 828743699054903316) (lf 15906726061) (lf 15906726061))) (node (node (lf 8043492070650799079562) (lf 1053936877918584843) (lf 7674755358550294872112) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 126458065109076) (lf 12953526453) (lf 12953526453)) (node (lf 6107619411) (lf 855758700152012808) (lf 6107619411) (lf 6107619411)) (node (lf 211113749512256) (lf 936836688792256534) (lf 211113749512256) (lf 211113749512256)))) (node (node (node (lf 1597573) (lf 3309873) (lf 7453340374375221149722) (lf 1597573)) (node (lf 12013887651) (lf 117654187327499) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 990912328639266970) (lf 7305793433487435923464) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 81000834017453136196747268) (lf 3490135) (lf 8560289137286418513952) (lf 81000834017453136196747268)) (node (lf 97318390292621) (lf 8486322014807327686684) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 8634040102376557953088) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108474179749) (lf 7969714092754625363980) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 12147990677) (lf 981870486713761803) (lf 7969885243834116915238) (lf 12147990677)) (node (lf 12550824099) (lf 12214403126) (lf 12550824099) (lf 12550824099)) (node (lf 8707854109071898132620) (lf 1053959967663194198) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772475599) (lf 7453205263087864905748) (lf 15772475599) (lf 15772475599))) (node (node (lf 121506840682651) (lf 963870384875814966) (lf 8191246182614638837816) (lf 121506840682651)) (node (lf 855787295844221082) (lf 16107044960) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 48933972254741) (lf 8559982879317617229832) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227913) (lf 891806189405683734) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3522875) (lf 7010501426313609642016) (lf 1409392645)) (node (lf 1026919682631049378) (lf 126452897726560) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 46734143692867) (lf 963870382258569270) (lf 46734143692867) (lf 46734143692867)) (node (lf 12913153249393756454942) (lf 8191291192222633558024) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 385031) (lf 3375461) (lf 7453313358275015016484) (lf 385031)) (node (lf 8707709976289488486540) (lf 1080949679992668188) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 57730333745161) (lf 8855491103254022799424) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 7305676342096147333132) (lf 15638257831) (lf 15638257831))) (node (node (lf 10805747849) (lf 1105992) (lf 8191183124523274141738) (lf 10805747849)) (node (lf 828761849185206420) (lf 126456320278586) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14966972619) (lf 6051162634893771505672) (lf 14966972619) (lf 14966972619)) (node (lf 132507057856721) (lf 7674674278363839266836) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8117414155484147122316) (lf 1080969472745799744) (lf 7674755366246876266558) (lf 8117414155484147122316)) (node (lf 35738356244535) (lf 7527136367765052981292) (lf 35738356244535) (lf 35738356244535)) (node (lf 1761367) (lf 6493992579054663139336) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 909828284765110294) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3260743) (lf 8560054950105794822176) (lf 1105927)) (node (lf 1035927981061849222) (lf 98966515908636) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125907840311429) (lf 1026922976333332538) (lf 125907840311429) (lf 125907840311429)) (node (lf 53332287299617) (lf 7453151215494289850380) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 2214731789) (lf 3482023) (lf 7969903257133114802212) (lf 2214731789)) (node (lf 1433771) (lf 981870487116922908) (lf 1433771) (lf 1433771)) (node (lf 8634004080183119200394) (lf 1026940568519524424) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175145189) (lf 7305766414088694906892) (lf 16175145189) (lf 16175145189))) (node (node (lf 32437539397651) (lf 15301959780) (lf 7231952435987167510576) (lf 32437539397651)) (node (lf 104465954169010) (lf 14630469704) (lf 104465954169010) (lf 104465954169010)) (node (lf 62127843385361) (lf 6493920521460625080328) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986667575) (lf 8560226080294565445652) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095707) (lf 131948912115723) (lf 8560289157077627813956) (lf 12819095707)) (node (lf 12953575583) (lf 1080958476085887020) (lf 12953575583) (lf 12953575583)) (node (lf 118761685926086) (lf 7969741112153366380552) (lf 118761685926086) (lf 118761685926086)) (node (lf 3293467) (lf 972888576092618774) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548871) (lf 3162411) (lf 7453232287984164061210) (lf 548871)) (node (lf 2885984291) (lf 981901276328181844) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 954862083492184116) (lf 106115691389089) (lf 106115691389089)) (node (lf 122610379350219) (lf 7305739390291907379208) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1155211) (lf 3260753) (lf 8560172043696106668064) (lf 1155211)) (node (lf 8633913991695816810634) (lf 8486276978811053899804) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 98531217785703672605851654) (lf 8855355995265201438784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8634112179769926238370) (lf 7305604284502109274124) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 945853788618653843) (lf 9060483083) (lf 7969822193439333613606) (lf 945853788618653843)) (node (lf 1466419) (lf 105565196386356) (lf 1466419) (lf 1466419)) (node (lf 121509793849485) (lf 981901273442500692) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 1044916484389912596) (lf 15906676941) (lf 15906676941))) (node (node (lf 1286173) (lf 819754097556504628) (lf 8560226095687728234544) (lf 1286173)) (node (lf 34638576050203) (lf 14362083414) (lf 34638576050203) (lf 34638576050203)) (node (lf 14430150867) (lf 936823494652641288) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 828752495148040214) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3506485) (lf 7674728324857902694426) (lf 1204363)) (node (lf 55528894275619) (lf 1053959969877868630) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 8633941017687197483062) (lf 13356277955) (lf 13356277955)) (node (lf 14832853149) (lf 8191237149027105013768) (lf 14832853149) (lf 14832853149))) (node (node (lf 112711552966797) (lf 3342681) (lf 8560036937906308562980) (lf 112711552966797)) (node (lf 103915460059277) (lf 7527136358968959959068) (lf 103915460059277) (lf 103915460059277)) (node (lf 57730333745223) (lf 8486484164185122619456) (lf 57730333745223) (lf 57730333745223)) (node (lf 1062975421309026468) (lf 7305649320498383061004) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 14295670933) (lf 11543830572) (lf 7969903258232626429990) (lf 14295670933)) (node (lf 29140480991253) (lf 119858981978166) (lf 29140480991253) (lf 29140480991253)) (node (lf 5436465227) (lf 1053962166686449754) (lf 5436465227) (lf 5436465227)) (node (lf 1892559) (lf 7453223277486374420500) (lf 1892559) (lf 1892559))) (node (node (lf 103914386186381) (lf 102259413696523) (lf 8191264197013148352568) (lf 103914386186381)) (node (lf 12953559227) (lf 131956831289446) (lf 12953559227) (lf 12953559227)) (node (lf 1531270608053633044) (lf 6493974564656153624584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178765) (lf 828759092217905174) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3277119) (lf 8560027928508030550048) (lf 4630683653)) (node (lf 1026919682631049348) (lf 128652189450336) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 46734412161093) (lf 1035927976699232310) (lf 46734412161093) (lf 46734412161093)) (node (lf 122610245099679) (lf 8560289124092278980616) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 81605370723245044590002182) (lf 3539301) (lf 7453340379872779288612) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 8412634117704157593628) (lf 3288719403) (lf 3288719403)) (node (lf 58829979623499) (lf 1035940071326974024) (lf 58829979623499) (lf 58829979623499)) (node (lf 127008828350631) (lf 8560054939110678544396) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14563844233) (lf 13691347020) (lf 7453367404769078444074) (lf 14563844233)) (node (lf 34638441930791) (lf 112163071557696) (lf 34638441930791) (lf 34638441930791)) (node (lf 1827023) (lf 6789032397843495747592) (lf 1827023) (lf 1827023)) (node (lf 1085497268139327664) (lf 7453367392674450538516) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2214846487) (lf 116557292929096) (lf 7969930293024530235454) (lf 2214846487)) (node (lf 34638576148511) (lf 8412580083304722071596) (lf 34638576148511) (lf 34638576148511)) (node (lf 48934106488855) (lf 7453223270889304653832) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293461) (lf 909831583300042774) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3424585) (lf 7453277327278972731424) (lf 581639)) (node (lf 32438747504683) (lf 10469572636) (lf 32438747504683) (lf 32438747504683)) (node (lf 1026932878448541828) (lf 918839882200711232) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859683) (lf 8559955859918876213260) (lf 1859683) (lf 1859683))) (node (node (lf 3288473609) (lf 3473779) (lf 6789167522324991524902) (lf 3288473609)) (node (lf 1450033) (lf 8486529180390187106332) (lf 1450033) (lf 1450033)) (node (lf 1679437) (lf 128649974775880) (lf 1679437) (lf 1679437)) (node (lf 199018786078794) (lf 7674728317161321299980) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 85232590831888008332066826) (lf 15704612970) (lf 8191183127821809025072) (lf 85232590831888008332066826)) (node (lf 1515577) (lf 15704342600) (lf 1515577) (lf 1515577)) (node (lf 101553901350691461298454544) (lf 7305577260705321746440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1769656) (lf 891797393312530454) (lf 1769656) (lf 1769656))) (node (node (lf 35736342749213) (lf 963882479772155980) (lf 7969930297422576746566) (lf 35736342749213)) (node (lf 12819325087) (lf 7084387492795500675124) (lf 12819325087) (lf 12819325087)) (node (lf 53332287348821) (lf 6789167505832317108232) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490077) (lf 1044949469739221014) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 286739) (lf 3309867) (lf 7305676349792728727578) (lf 286739)) (node (lf 6644129827) (lf 1026937272601968724) (lf 6644129827) (lf 6644129827)) (node (lf 106115288670369) (lf 1035926877187604532) (lf 106115288670369) (lf 106115288670369)) (node (lf 121510733373595) (lf 8191183105831576469512) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1155085) (lf 3424597) (lf 8560181050895361425440) (lf 1155085)) (node (lf 26941055131685) (lf 810733701276532764) (lf 26941055131685) (lf 26941055131685)) (node (lf 963883583311200390) (lf 8412670166292385923136) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1603338648727339044) (lf 6051252709085342334988) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 10182981046450943836164) (lf 774704907143184412) (lf 7453340380972290916390) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 119858847760436) (lf 3959873587) (lf 3959873587)) (node (lf 114912724033677) (lf 1053958868151566420) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175161575) (lf 7305604288900155785236) (lf 16175161575) (lf 16175161575))) (node (node (lf 18143888187405) (lf 963869282075574283) (lf 7305793459875714990136) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 14630518874) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14698602707) (lf 5903651732698609958920) (lf 14698602707) (lf 14698602707)) (node (lf 3285391) (lf 1044925280483049494) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3522871) (lf 7674755346455666966554) (lf 1597587)) (node (lf 10773348927598900822020) (lf 119853210615819) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13624729795) (lf 1026920777310076982) (lf 13624729795) (lf 13624729795)) (node (lf 995415378645057692) (lf 7969885227341442498568) (lf 995415378645057692) (lf 995415378645057692))) (node (node (lf 918828892453707914) (lf 3490139) (lf 7969759141945038684196) (lf 918828892453707914)) (node (lf 130304007577765) (lf 864776896805077020) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874309) (lf 1035933474257371200) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273252903) (lf 6789149493632830849036) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117110136283269) (lf 12080021515) (lf 8191291208715307974694) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 128655075131446) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6375989323) (lf 1053967664244621408) (lf 6375989323) (lf 6375989323)) (node (lf 7584161873) (lf 7305658332095684329492) (lf 7584161873) (lf 7584161873))) (node (node (lf 103914654638221) (lf 963872580610506763) (lf 8560226100085774745656) (lf 103914654638221)) (node (lf 12953559221) (lf 8633886968994110799916) (lf 12953559221) (lf 12953559221)) (node (lf 121510599237829) (lf 7305631303900850290696) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293453) (lf 909823886718533654) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 7010510433512864399392) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1053967664244621323) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 97926090784102505085681668) (lf 864793387868880954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967038111) (lf 6051198665889813790732) (lf 14967038111) (lf 14967038111))) (node (node (lf 1302663) (lf 3457383) (lf 7674728330355460833316) (lf 1302663)) (node (lf 4228243499) (lf 8043735265026314502172) (lf 4228243499) (lf 4228243499)) (node (lf 99740291233317385788735498) (lf 116554675683400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 7969786150348663422988) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14564139169) (lf 14362402902) (lf 7453376411968333201450) (lf 14564139169)) (node (lf 30239992635415) (lf 12885688384) (lf 30239992635415) (lf 30239992635415)) (node (lf 62127843434569) (lf 7674476113383164837896) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 7453376399873705295892) (lf 679987) (lf 679987))) (node (node (lf 4228112411) (lf 119852807815179) (lf 8191246189211708604484) (lf 4228112411)) (node (lf 11732417495893667069982) (lf 94564443029548) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 103367511432038939215151174) (lf 6272640657369000624136) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 936856480001851414) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122313) (lf 3195211) (lf 7305739403486046912544) (lf 1122313)) (node (lf 90068884478223274941366282) (lf 10469769244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630279) (lf 105559559307328) (lf 1630279) (lf 1630279)) (node (lf 7181492323) (lf 765688905285681164) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436219409) (lf 3449251) (lf 8191120071929467584550) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 100067101294636) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388872717) (lf 1080989262411497544) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 7969885229540465754124) (lf 15906726091) (lf 15906726091))) (node (node (lf 102814874558611) (lf 918828887084204043) (lf 7305793455477668479024) (lf 102814874558611)) (node (lf 171528109367348) (lf 13690994764) (lf 171528109367348) (lf 171528109367348)) (node (lf 131955422773452) (lf 8559955857719852957704) (lf 131955422773452) (lf 131955422773452)) (node (lf 1941693) (lf 999883785980035094) (lf 1941693) (lf 1941693))) (node (node (lf 53330676293661) (lf 112159514951756) (lf 8560262136579375169606) (lf 53330676293661)) (node (lf 1581121) (lf 7896071253637961613364) (lf 1581121) (lf 1581121)) (node (lf 12691792317210438565960) (lf 7674611221371986198536) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244321) (lf 7231844337501482516506) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 7305739400187512029210) (lf 1106053)) (node (lf 15235063971) (lf 981902375571374166) (lf 15235063971) (lf 15235063971)) (node (lf 869299194036617376) (lf 8634112153373526245428) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 120410684874907) (lf 7453340364479616499720) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 8560199065293870940192) (lf 80999653353768227677749252)) (node (lf 1351104630041640972) (lf 7822239228152575868956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8486466157489704943750) (lf 8043744292016778559552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474425509) (lf 7231844329804901122060) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 14295408787) (lf 954848891969896476) (lf 7674728331454972461094) (lf 14295408787)) (node (lf 12148170899) (lf 128654940913716) (lf 12148170899) (lf 12148170899)) (node (lf 130305886822541) (lf 981902372954128470) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974503) (lf 6051252713483388846100) (lf 1974503) (lf 1974503))) (node (node (lf 1279038238836817932) (lf 100064618414134) (lf 8560172056890246201400) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 131956025983066) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569875) (lf 7305604282303086018568) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 909818389160312854) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3391803) (lf 6125057710773940551712) (lf 872488965)) (node (lf 125906229502117) (lf 1080983766665396314) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235375299) (lf 8412634131997808754742) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001999) (lf 7969903241739952013320) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 253969) (lf 3342687) (lf 7969786163542802956324) (lf 253969)) (node (lf 130303739076749) (lf 8855301932278463594524) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 8634103152771341254720) (lf 57729259970569) (lf 57729259970569)) (node (lf 13208400238163494748198) (lf 7674593209172499939340) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 10256777031044682629126) (lf 12483387450) (lf 7969786166841337839658) (lf 10256777031044682629126)) (node (lf 103916265447589) (lf 112162668904506) (lf 103916265447589) (lf 103916265447589)) (node (lf 14027448519) (lf 5460866824533992112136) (lf 14027448519) (lf 14027448519)) (node (lf 16175177961) (lf 7453277320681902964756) (lf 16175177961) (lf 16175177961))) (node (node (lf 6936696433977169445004) (lf 963875882433953856) (lf 7453376422963449479230) (lf 6936696433977169445004)) (node (lf 12685058205) (lf 8412535047308448284716) (lf 12685058205) (lf 12685058205)) (node (lf 990910679573217428) (lf 8191075019440519381000) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3244303) (lf 1044931877552914454) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 7674593220167616217120) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 1080990363466727526) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311491) (lf 8412580091001303466042) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332690018337) (lf 6789068428839538032652) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1695903) (lf 3457387) (lf 7674737337554715590692) (lf 1695903)) (node (lf 12819243183) (lf 8634031075386093895708) (lf 12819243183) (lf 12819243183)) (node (lf 129207314784459) (lf 1080980466318344264) (lf 129207314784459) (lf 129207314784459)) (node (lf 1621353597059760200) (lf 7453313345080875483148) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 118759605141652) (lf 786443) (lf 7969903260431649685546) (lf 118759605141652)) (node (lf 93696104730989123407855638) (lf 131954281152576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 44535388905489) (lf 666607513118081032) (lf 44535388905489) (lf 44535388905489)) (node (lf 1728691) (lf 7674755343157132083220) (lf 1728691) (lf 1728691))) (node (node (lf 6375858207) (lf 125353386082376) (lf 7969930296323065118788) (lf 6375858207)) (node (lf 12953575611) (lf 8634031084182186917932) (lf 12953575611) (lf 12953575611)) (node (lf 122610110881991) (lf 7231871349203642138632) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162395) (lf 972886377069330454) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188989884648439812) (lf 3440973) (lf 7305766425083811184672) (lf 1188989884648439812)) (node (lf 102816082665643) (lf 131951865233436) (lf 102816082665643) (lf 102816082665643)) (node (lf 47834058006599) (lf 1080969471201968192) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504023779) (lf 909804095509020684) (lf 15504023779) (lf 15504023779))) (node (node (lf 1812127763) (lf 3383707) (lf 7453277330577507614758) (lf 1812127763)) (node (lf 132503030849709) (lf 117659287601196) (lf 132503030849709) (lf 132503030849709)) (node (lf 1495239061920055308) (lf 954875277631717452) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1062978719843958954) (lf 7969903243938975268876) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 120407194820755) (lf 981879286095626284) (lf 7453376415266868084784) (lf 120407194820755)) (node (lf 12953526455) (lf 117661971955796) (lf 12953526455) (lf 12953526455)) (node (lf 1728595) (lf 747672307484508168) (lf 1728595) (lf 1728595)) (node (lf 1818814) (lf 855771894291628054) (lf 1818814) (lf 1818814))) (node (node (lf 10625756967207516209168) (lf 1053954470104891403) (lf 8560226109981379395658) (lf 10625756967207516209168)) (node (lf 4362592289) (lf 8486367063997741006900) (lf 4362592289) (lf 4362592289)) (node (lf 14564384981) (lf 7231916385199915925512) (lf 14564384981) (lf 14564384981)) (node (lf 3227941) (lf 7969714100451206758426) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 6272640667264605274138) (lf 155653)) (node (lf 105563922088092) (lf 963886877818667092) (lf 8560289163674697580624) (lf 105563922088092)) (node (lf 106115691421873) (lf 1080962874132201524) (lf 106115691421873) (lf 106115691421873)) (node (lf 1558297154224275530) (lf 8560081958509419560968) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 221195) (lf 3178833) (lf 7674728328156437577760) (lf 221195)) (node (lf 129205167055019) (lf 7527046286976412385308) (lf 129205167055019) (lf 129205167055019)) (node (lf 56630687883331) (lf 8412634137495366893632) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504007363) (lf 6125012663782550487052) (lf 15504007363) (lf 15504007363))) (node (node (lf 14161191059) (lf 112159246352395) (lf 7305739406784581795878) (lf 14161191059)) (node (lf 1080969475564880044) (lf 128654404042796) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121509793849541) (lf 1053954470105055308) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 891794094777614356) (lf 16175177957) (lf 16175177957))) (node (node (lf 8043618172539944263818) (lf 1080958476085461003) (lf 7969903263730184568880) (lf 8043618172539944263818)) (node (lf 1515701) (lf 128657088397396) (lf 1515701) (lf 1515701)) (node (lf 5839151171) (lf 882780298318888968) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 1044923081459761174) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3375413) (lf 7969849208440028119066) (lf 1204359)) (node (lf 15235113123) (lf 117657073090646) (lf 15235113123) (lf 15235113123)) (node (lf 5570601027) (lf 8043645207327418089526) (lf 5570601027) (lf 5570601027)) (node (lf 999919527894007962) (lf 7453367386077380771848) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 95118293049477) (lf 3178841) (lf 6789149506826970382372) (lf 95118293049477)) (node (lf 130304007577771) (lf 8633895967397272535068) (lf 130304007577771) (lf 130304007577771)) (node (lf 48933703852103) (lf 8855401031261475225664) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062977070778040516) (lf 8560009903114404757516) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 14295474325) (lf 85770967449628) (lf 8191246172719034187814) (lf 14295474325)) (node (lf 12550824083) (lf 112162400469046) (lf 12550824083) (lf 12550824083)) (node (lf 8707854107422429315212) (lf 1080981565830070358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15772475567) (lf 7674566191972782178324) (lf 15772475567) (lf 15772475567))) (node (node (lf 86322065875085) (lf 100064618610742) (lf 8560181064089500958776) (lf 86322065875085)) (node (lf 855787295844155546) (lf 126459138850916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1531272257522516036) (lf 6051252706886319079432) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260681) (lf 909820588183601174) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3162431) (lf 7305649331493499338784) (lf 2483134469)) (node (lf 1026915284114751620) (lf 126453166162016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55530236715075) (lf 8412679167994082541622) (lf 55530236715075) (lf 55530236715075)) (node (lf 12913153249393488019486) (lf 8560226073697495678984) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 385055) (lf 3424613) (lf 7674674287159932289060) (lf 385055)) (node (lf 8707709974640019669132) (lf 7822338307344378200092) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99135754527527676485877828) (lf 954875276826345544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608413863) (lf 7453250294686092181516) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12416458901) (lf 1138760) (lf 8560118005998136262698) (lf 12416458901)) (node (lf 846776247694688404) (lf 128655343566906) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1695947) (lf 6124949611188743929864) (lf 1695947) (lf 1695947)) (node (lf 132507057856689) (lf 7969822183543728963604) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 8117414157133615890572) (lf 1080969473014235200) (lf 7969903271426765963326) (lf 8117414157133615890572)) (node (lf 35738356244527) (lf 7822284272944942678060) (lf 35738356244527) (lf 35738356244527)) (node (lf 48934106587159) (lf 6789140484234552836104) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195157) (lf 936849882931986454) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3293511) (lf 6789194540624220913696) (lf 73735)) (node (lf 1035927981531652230) (lf 100066027552796) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125908377182341) (lf 1080966172667084858) (lf 125908377182341) (lf 125908377182341)) (node (lf 6510288929) (lf 7674512144379207122956) (lf 6510288929) (lf 6510288929))) (node (node (lf 3288473613) (lf 3359091) (lf 8191264186018032074788) (lf 3288473613)) (node (lf 12819226791) (lf 1026906483659112476) (lf 12819226791) (lf 12819226791)) (node (lf 8634058124478226456714) (lf 1080983764853276744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131957033582820) (lf 7453340366678639755276) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 50031738724379) (lf 15436144742) (lf 7305739412282139934768) (lf 50031738724379)) (node (lf 101167352135846) (lf 786504) (lf 101167352135846) (lf 101167352135846)) (node (lf 101553310987325458780586000) (lf 6789068426640514777096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15638143161) (lf 8560262109091584475156) (lf 15638143161) (lf 15638143161))) (node (node (lf 14966579355) (lf 131950724382792) (lf 7674755370644922777670) (lf 14966579355)) (node (lf 105015911309471) (lf 8634112148975479734316) (lf 105015911309471) (lf 105015911309471)) (node (lf 122060287959238) (lf 8191102041038283653128) (lf 122060287959238) (lf 122060287959238)) (node (lf 3326235) (lf 1044946171204288534) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 155659) (lf 3195179) (lf 7969741122048971030554) (lf 155659)) (node (lf 6644080675) (lf 116557293027412) (lf 6644080675) (lf 6644080675)) (node (lf 106115691323553) (lf 963869282746941492) (lf 106115691323553) (lf 106115691323553)) (node (lf 122610379350171) (lf 7453313342881852227592) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1269899) (lf 3342673) (lf 7453376406470775062560) (lf 1269899)) (node (lf 8633913990596238000266) (lf 8633850931400998748188) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217821732469624815622) (lf 7896161332227578953792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876069) (lf 7453178237092054122508) (lf 1876069) (lf 1876069))) (node (node (lf 1220629) (lf 10470088732) (lf 8191183122324250886182) (lf 1220629)) (node (lf 3691421747) (lf 12080185396) (lf 3691421747) (lf 3691421747)) (node (lf 130305886871693) (lf 8634058127770183745620) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 6051225691885624573972) (lf 15906676909) (lf 15906676909))) (node (node (lf 18143888236565) (lf 98965106786356) (lf 7305766438277950718008) (lf 18143888236565)) (node (lf 32439015923739) (lf 126458199326806) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698586323) (lf 972852292208476168) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 891802890870751254) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3522869) (lf 8560172040397571784730) (lf 1335435)) (node (lf 55528894341157) (lf 1080981567373705302) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 8855301946572114755638) (lf 13624713411) (lf 13624713411)) (node (lf 14832804045) (lf 8560172030501967134728) (lf 14832804045) (lf 14832804045))) (node (node (lf 774704907278172292) (lf 3359067) (lf 6789167521225479897124) (lf 774704907278172292)) (node (lf 130303739125901) (lf 7822284264148849655836) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166964745) (lf 8634058116775067467840) (lf 48933166964745) (lf 48933166964745)) (node (lf 1062977070777794724) (lf 7453223273088327909388) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 99516339626117) (lf 11543085067) (lf 8191264187117543702566) (lf 99516339626117)) (node (lf 31339638464533) (lf 12214599734) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465223) (lf 1080983764853325914) (lf 5436465223) (lf 5436465223)) (node (lf 1892527) (lf 7674584206371291693076) (lf 1892527) (lf 1892527))) (node (node (lf 121506572230797) (lf 954865384644313146) (lf 8560199078488010473528) (lf 121506572230797)) (node (lf 12685107381) (lf 131957099724906) (lf 12685107381) (lf 12685107381)) (node (lf 1531272257522401300) (lf 6789122469836043321352) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195149) (lf 855780690384781334) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3309887) (lf 6272640670563140157472) (lf 4630814725)) (node (lf 30239724199971) (lf 131950455947360) (lf 30239724199971) (lf 30239724199971)) (node (lf 55530505183301) (lf 1053942375477149750) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070927) (lf 666609712141336588) (lf 14967070927) (lf 14967070927))) (node (node (lf 1302667) (lf 3359079) (lf 8560145024297365651492) (lf 1302667)) (node (lf 3288719399) (lf 8486421093999130017820) (lf 3288719399) (lf 3288719399)) (node (lf 58829979639883) (lf 1080976068271767624) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 6789194529629104635916) (lf 15503777959) (lf 15503777959))) (node (node (lf 14564139157) (lf 14228185172) (lf 7674728333653995716650) (lf 14564139157)) (node (lf 34638441930775) (lf 116561118134336) (lf 34638441930775) (lf 34638441930775)) (node (lf 1712209) (lf 7231754255613330292744) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 7674728321559367811092) (lf 974947) (lf 974947))) (node (node (lf 4228128799) (lf 116557561364552) (lf 7453376426261984362564) (lf 4228128799)) (node (lf 96111964126363120197550110) (lf 8486367059599694495788) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 47834326425623) (lf 7674584199774221926408) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326229) (lf 936853181466918934) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122439) (lf 3457353) (lf 7674638256163890004000) (lf 1122439)) (node (lf 32438613270563) (lf 112160655638556) (lf 32438613270563) (lf 32438613270563)) (node (lf 1026937276495052932) (lf 954868679756546112) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913040483) (lf 693631310174011404) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957257) (lf 3506547) (lf 7305676356389798494246) (lf 5435957257)) (node (lf 62126769446959) (lf 8634103132980131954716) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388921925) (lf 131948912312392) (lf 44535388921925) (lf 44535388921925)) (node (lf 199018786078762) (lf 7969876222341210996748) (lf 199018786078762) (lf 199018786078762))) (node (node (lf 85232590957989897410068490) (lf 16107233392) (lf 8560118009296671146032) (lf 85232590957989897410068490)) (node (lf 35737953558581) (lf 16107044936) (lf 35737953558581) (lf 35737953558581)) (node (lf 101553901350691461164236816) (lf 7453151213295266594824) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15571026104) (lf 909811792090447894) (lf 15571026104) (lf 15571026104))) (node (node (lf 53328528793629) (lf 981896874993221643) (lf 8191291226307494019142) (lf 53328528793629)) (node (lf 12819292335) (lf 864790089333997620) (lf 12819292335) (lf 12819292335)) (node (lf 48934106603593) (lf 7231889363602151653384) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522845) (lf 1044953867785797654) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548883) (lf 3375405) (lf 7453250302382673575962) (lf 548883)) (node (lf 11208532131) (lf 1053958870366240852) (lf 11208532131) (lf 11208532131)) (node (lf 869299194305118384) (lf 1053941275965521972) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 122610245066955) (lf 8560117987306438590472) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 42334217707533) (lf 3473749) (lf 7674755349754201849888) (lf 42334217707533)) (node (lf 26941055131661) (lf 8633886960198017777692) (lf 26941055131661) (lf 26941055131661)) (node (lf 1035941177349128326) (lf 8486457142587358347328) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1603336999258325028) (lf 6125039685380314759180) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10182981059645083369476) (lf 819740903148535836) (lf 7674701309857208188966) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 12080382004) (lf 12282405043) (lf 12282405043)) (node (lf 121510062301325) (lf 1080980466318442580) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974507) (lf 7453178241490100633620) (lf 1974507) (lf 1974507))) (node (node (lf 10477894764999764770828) (lf 981883680853491723) (lf 7453367412465659838520) (lf 10477894764999764770828)) (node (lf 105016045559979) (lf 125358956118106) (lf 105016045559979) (lf 105016045559979)) (node (lf 14430134467) (lf 6125012661583527231496) (lf 14430134467) (lf 14430134467)) (node (lf 3293443) (lf 828753594659684374) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597603) (lf 3277113) (lf 7969903251635556663322) (lf 1597603)) (node (lf 125905692565667) (lf 119856096346202) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161600707) (lf 1035927976699035702) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 8191246156226359771144) (lf 1826911) (lf 1826911))) (node (node (lf 7527046286980775231620) (lf 3539291) (lf 8560054952304818077732) (lf 7527046286980775231620)) (node (lf 103915728511117) (lf 8412580074508629049372) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 1053947873035288640) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400238713586335814) (lf 7231871351402665394188) (lf 13208400238713586335814) (lf 13208400238713586335814))) (node (node (lf 7822230220957683957892) (lf 12080734260) (lf 6789194546121779052586) (lf 7822230220957683957892)) (node (lf 1387139475112755220) (lf 131953610063926) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 6375989319) (lf 1080989262411497568) (lf 6375989319) (lf 6375989319)) (node (lf 7584161841) (lf 7453232284685629177876) (lf 7584161841) (lf 7584161841))) (node (node (lf 121506840682637) (lf 981886979388424203) (lf 7305793463174249873470) (lf 121506840682637)) (node (lf 12953559213) (lf 819749695013699628) (lf 12953559213) (lf 12953559213)) (node (lf 119311307415701) (lf 7453205256490795139080) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326221) (lf 936845484885409814) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 7231871362397781671968) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1080989263955099748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681079912863791333380) (lf 7822284280641524072506) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1004422578034032798) (lf 6124985642184786214924) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1433735) (lf 3309929) (lf 7969876235535350530084) (lf 1433735)) (node (lf 4228243495) (lf 954848889352650780) (lf 4228243495) (lf 4228243495)) (node (lf 120410416455883) (lf 1026937269984591944) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273498697) (lf 8560081960708442816524) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14564139145) (lf 14362435670) (lf 7674737340853250474026) (lf 14564139145)) (node (lf 34638307581975) (lf 125357211287616) (lf 34638307581975) (lf 34638307581975)) (node (lf 62128917192783) (lf 7969624018563054534664) (lf 62128917192783) (lf 62128917192783)) (node (lf 1666396739890462770) (lf 7674737328758622568468) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 6375596059) (lf 9060483144) (lf 8560181070686570725444) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 1080958476085690412) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 103367511432038939215151126) (lf 6494001586253917896712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 1044942872669356054) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1188959098322862084) (lf 3244363) (lf 7453313356075991760928) (lf 1188959098322862084)) (node (lf 90068884532267570048622602) (lf 125354795368476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 43435608825923) (lf 1026926274868215872) (lf 43435608825923) (lf 43435608825923)) (node (lf 6913024067) (lf 792710503452557324) (lf 6913024067) (lf 6913024067))) (node (node (lf 1204243) (lf 3187075) (lf 6789194543922755797030) (lf 1204243)) (node (lf 91882494649641645491191824) (lf 102266124582956) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1495239061920104516) (lf 1053968763756265544) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 15772442827) (lf 8191246158425383026700) (lf 15772442827) (lf 15772442827))) (node (node (lf 120407060603027) (lf 918828891312324652) (lf 7453367408067613327408) (lf 120407060603027)) (node (lf 106115288719541) (lf 125358016593996) (lf 106115288719541) (lf 106115288719541)) (node (lf 131955422773452) (lf 693629111150755848) (lf 131955422773452) (lf 131955422773452)) (node (lf 1810621) (lf 738678302235164694) (lf 1810621) (lf 1810621))) (node (node (lf 10625612834976808796176) (lf 1026932874287022156) (lf 8560289158177139441734) (lf 10625612834976808796176)) (node (lf 35738356228145) (lf 8043645206227906461748) (lf 35738356228145) (lf 35738356228145)) (node (lf 1549287205854937160) (lf 7969759126551875895304) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3277089) (lf 7305631313796454940698) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 7453313352777456877594) (lf 1138821)) (node (lf 11476983971) (lf 981902372551442443) (lf 11476983971) (lf 11476983971)) (node (lf 869298094524989600) (lf 7084387493895012302902) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 999920078253867210) (lf 7674701293364533772296) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 81000833945388945089052676) (lf 3408215) (lf 7969930276531855818784) (lf 81000833945388945089052676)) (node (lf 1351106279510409228) (lf 7896026204447548293148) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 44535120453701) (lf 963875879816708160) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497681093) (lf 7305631306099873546252) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 99516339626131) (lf 954848892238331932) (lf 8560172046994641551398) (lf 99516339626131)) (node (lf 12550856883) (lf 131953475846196) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898132676) (lf 8634058128869695373398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974479) (lf 6789122476433113088020) (lf 1974479) (lf 1974479))) (node (node (lf 88521223397525) (lf 918834388602028086) (lf 7453376419664914595896) (lf 88521223397525)) (node (lf 105015911276699) (lf 15301640288) (lf 105015911276699) (lf 105015911276699)) (node (lf 8043744303020015894674) (lf 7453178234893030866952) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3383707) (lf 936839987327189014) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3440955) (lf 6272631663363885400096) (lf 1409359877)) (node (lf 125905692565637) (lf 125353386082400) (lf 125905692565637) (lf 125905692565637)) (node (lf 8338874188302428700867) (lf 8043735279319965663286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690001951) (lf 8191264170624869285896) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 385041) (lf 3408225) (lf 8560081973902582349860) (lf 385041)) (node (lf 6936768500368374268044) (lf 918820090991411228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57730333810761) (lf 8855464081656258527296) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608643271) (lf 8191102043237306908684) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10256777044238822162438) (lf 12886007872) (lf 8560081977201117233194) (lf 10256777044238822162438)) (node (lf 101716973625493) (lf 116560715481146) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966989007) (lf 630578716099051528) (lf 14966989007) (lf 14966989007)) (node (lf 16175145169) (lf 8560081965106489327636) (lf 16175145169) (lf 16175145169))) (node (node (lf 8117288054694580748428) (lf 981890281211904064) (lf 7674737351848366751806) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 8633895976193365557292) (lf 12684992669) (lf 12684992669)) (node (lf 972894631594852500) (lf 8560009900915381501960) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3260687) (lf 855785088431357974) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 8560036935707285307424) (lf 11074183301)) (node (lf 100617059360931) (lf 1080992560946429963) (lf 100617059360931) (lf 100617059360931)) (node (lf 125908377182403) (lf 8855301948771138011194) (lf 125908377182403) (lf 125908377182403)) (node (lf 6510338129) (lf 7010429357724455305228) (lf 6510338129) (lf 6510338129))) (node (node (lf 1695919) (lf 3506539) (lf 7969885242734605287460) (lf 1695919)) (node (lf 1450159) (lf 8043744272225569259548) (lf 1450159) (lf 1450159)) (node (lf 129206509461699) (lf 117654187327560) (lf 129206509461699) (lf 129206509461699)) (node (lf 132506789404901) (lf 7674674273965792755724) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 118759605043336) (lf 1138784) (lf 8191264189316566958122) (lf 118759605043336)) (node (lf 105015777091763) (lf 13690830920) (lf 105015777091763) (lf 105015777091763)) (node (lf 62128917192781) (lf 5682263782215928414216) (lf 62128917192781) (lf 62128917192781)) (node (lf 15168323762) (lf 7969903248337021779988) (lf 15168323762) (lf 15168323762))) (node (node (lf 10805829787) (lf 126452897726536) (lf 8191291225207982391364) (lf 10805829787)) (node (lf 106115691372703) (lf 963864884700430380) (lf 106115691372703) (lf 106115691372703)) (node (lf 122609976631495) (lf 7305658325498614562824) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 999907975236206614) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188989885118226438) (lf 3457357) (lf 7453340377673756033056) (lf 1188989885118226438)) (node (lf 129204361732267) (lf 6715389547731715719196) (lf 129204361732267) (lf 129204361732267)) (node (lf 56630151028807) (lf 7822338327135587500096) (lf 56630151028807) (lf 56630151028807)) (node (lf 15772459235) (lf 936825693675896844) (lf 15772459235) (lf 15772459235))) (node (node (lf 3422740499) (lf 3178881) (lf 7674638259462424887334) (lf 3422740499)) (node (lf 132504104607919) (lf 119858310889516) (lf 132504104607919) (lf 132504104607919)) (node (lf 114912724082885) (lf 8634031101774372962380) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177963) (lf 8191264172823892541452) (lf 16175177963) (lf 16175177963))) (node (node (lf 120409073901723) (lf 94567060471852) (lf 7674737344151785357360) (lf 120409073901723)) (node (lf 12953526455) (lf 119860995244116) (lf 12953526455) (lf 12953526455)) (node (lf 5839167571) (lf 765686706262425608) (lf 5839167571) (lf 5839167571)) (node (lf 925793) (lf 882793492458504214) (lf 925793) (lf 925793))) (node (node (lf 10805829789) (lf 1080976068271767563) (lf 8191327257303536304202) (lf 10805829789)) (node (lf 35737953509409) (lf 8633941016587685855284) (lf 35737953509409) (lf 35737953509409)) (node (lf 1777879) (lf 7305703361494888349704) (lf 1777879) (lf 1777879)) (node (lf 3309861) (lf 8560009910810986151962) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 6789149501329412243482) (lf 286725)) (node (lf 1335331) (lf 981901276059746388) (lf 8560289168072744091736) (lf 1335331)) (node (lf 106115691421857) (lf 918833286473154612) (lf 106115691421857) (lf 106115691421857)) (node (lf 1558297154224275482) (lf 7010591485112017682440) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 352267) (lf 3211601) (lf 7969876233336327274528) (lf 352267)) (node (lf 6862972516324592599178) (lf 7822194192156302082076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630687948871) (lf 8486421113790339317824) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007331) (lf 6789095450437302304780) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013756563) (lf 117656804573195) (lf 7453313359374526644262) (lf 12013756563)) (node (lf 131954281685166) (lf 131952938975276) (lf 131954281685166) (lf 131954281685166)) (node (lf 130305886871749) (lf 1080976068271931468) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 909808493555531796) (lf 16175177933) (lf 16175177933))) (node (node (lf 8043618171440365453450) (lf 1080958477897957420) (lf 8191264192615101841456) (lf 8043618171440365453450)) (node (lf 1581241) (lf 131955623329876) (lf 1581241) (lf 1581241)) (node (lf 6107586627) (lf 891787497707847688) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 765702099425329174) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3424565) (lf 7305793443383040573466) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1026938371845161046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 864791190456238134) (lf 5033746499) (lf 5033746499)) (node (lf 14832853205) (lf 7674728314962298044424) (lf 14832853205) (lf 14832853205))) (node (node (lf 112710479093893) (lf 3227993) (lf 7305658340891777351716) (lf 112710479093893)) (node (lf 103915460059301) (lf 7084387479601361141788) (lf 103915460059301) (lf 103915460059301)) (node (lf 57729796874311) (lf 981890278326222912) (lf 57729796874311) (lf 57729796874311)) (node (lf 1062977070778040484) (lf 6789140486433576091660) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 12147925125) (lf 85771235885084) (lf 8560181054193896308774) (lf 12147925125)) (node (lf 6863008549520194945170) (lf 116560447045686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8707854109071898083468) (lf 1026940568519573594) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925327) (lf 7969714097152671875092) (lf 1925327) (lf 1925327))) (node (node (lf 103914386186389) (lf 1026920779659116598) (lf 7674755362948341383224) (lf 103914386186389)) (node (lf 846779546229620890) (lf 131956697071716) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1531272257522515988) (lf 6125039683181291503624) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293449) (lf 936842186350477334) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3211583) (lf 7453223284083444187168) (lf 4630618117)) (node (lf 1026919682161262724) (lf 128651921014880) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 46734412128323) (lf 981884780768084022) (lf 46734412128323) (lf 46734412128323)) (node (lf 12913148743045081579550) (lf 8191327221019652587528) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 647199) (lf 3457381) (lf 8191183121224739258404) (lf 647199)) (node (lf 8707709976289488437388) (lf 7896125283639350624284) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 99135754527527676485861384) (lf 981896874993221704) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15504007367) (lf 7674611223571009454092) (lf 15504007367) (lf 15504007367))) (node (node (lf 14563942549) (lf 13691314252) (lf 7453340383171314171946) (lf 14563942549)) (node (lf 846777897163456660) (lf 131953878499386) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14966972615) (lf 6272523563778688778248) (lf 14966972615) (lf 14966972615)) (node (lf 132507057660081) (lf 7453340371076686266388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1302559) (lf 112159246352456) (lf 8191264200311683235902) (lf 1302559)) (node (lf 35738356211759) (lf 7896071249239915102252) (lf 35738356211759) (lf 35738356211759)) (node (lf 52232775721031) (lf 7231862342004387381256) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227925) (lf 1044936275599491094) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3342663) (lf 7231916398394055458848) (lf 188423)) (node (lf 8486322024707295297670) (lf 102265050841116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276964839618) (lf 8043744288718243676218) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6510223393) (lf 7969660049559096819724) (lf 6510223393) (lf 6510223393))) (node (node (lf 5435957261) (lf 3391859) (lf 7969930278730879074340) (lf 5435957261)) (node (lf 1433767) (lf 1035913683048071196) (lf 1433767) (lf 1433767)) (node (lf 8634058123378647646346) (lf 125351037239368) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 7305793435686459179020) (lf 1925227) (lf 1925227))) (node (node (lf 50031738740763) (lf 15435874315) (lf 7453313364872084783152) (lf 50031738740763)) (node (lf 104465954168998) (lf 15301640264) (lf 104465954168998) (lf 104465954168998)) (node (lf 101553901283135817486237712) (lf 7010429355525432049672) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1900760) (lf 765696601867108374) (lf 1900760) (lf 1900760))) (node (node (lf 14966841503) (lf 954875280517398604) (lf 7969903275824812474438) (lf 14966841503)) (node (lf 12819325111) (lf 7084369478396991160372) (lf 12819325111) (lf 12819325111)) (node (lf 122060220809414) (lf 8560036922513145774088) (lf 122060220809414) (lf 122060220809414)) (node (lf 3375389) (lf 972891874627551254) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 286731) (lf 3244331) (lf 8191102050933888303130) (lf 286731)) (node (lf 2886000675) (lf 116557561462868) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171377) (lf 981883681256456244) (lf 106115557171377) (lf 106115557171377)) (node (lf 121510733439179) (lf 7674674271766769500168) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 1400971) (lf 3375445) (lf 7674737335355692335136) (lf 1400971)) (node (lf 8633913991695749628042) (lf 7084360458003596869660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 98531217821735768226848774) (lf 8043735284817523802176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 7674539165976971395084) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 46732801187861) (lf 10469212171) (lf 8560118003799113007142) (lf 46732801187861)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 121510062301381) (lf 1026937269984690260) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 6789095454835348815892) (lf 15906480301) (lf 15906480301))) (node (node (lf 18143888236557) (lf 98960878764043) (lf 7453340390867895566392) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 128657222615126) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 14295916739) (lf 999873890375352328) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 909817289648668694) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3359031) (lf 7453376403172240179226) (lf 1597579)) (node (lf 10773132750418740527108) (lf 1080981567642140758) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161584323) (lf 954863182198407222) (lf 14161584323) (lf 14161584323)) (node (lf 14832803997) (lf 7453376393276635529224) (lf 14832803997) (lf 14832803997))) (node (node (lf 918820095354028164) (lf 3440987) (lf 7305676355290286866468) (lf 918820095354028164)) (node (lf 103915728511141) (lf 7896071240443822080028) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 8855419045659984740416) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892455) (lf 7969732107153134878732) (lf 1892455) (lf 1892455))) (node (node (lf 117108525670533) (lf 11543863340) (lf 8560199068592405823526) (lf 117108525670533)) (node (lf 1387139475112869924) (lf 125356540198966) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 6376005711) (lf 8634112174264247173210) (lf 6376005711) (lf 6376005711)) (node (lf 1080992568866095278) (lf 7969732111551181389844) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 88521223348365) (lf 954865381221548043) (lf 7969930289725995352120) (lf 88521223348365)) (node (lf 12685107373) (lf 7084360466799689891884) (lf 12685107373) (lf 12685107373)) (node (lf 119311307530437) (lf 7010483398720960593928) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244301) (lf 882802288551657494) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 6494001599448057430048) (lf 9463472261)) (node (lf 56628540137507) (lf 131950724382816) (lf 56628540137507) (lf 56628540137507)) (node (lf 55531042054213) (lf 1080963973644025910) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967070879) (lf 5682263784414951669772) (lf 14967070879) (lf 14967070879))) (node (node (lf 1433739) (lf 3408231) (lf 7305793448880598712356) (lf 1433739)) (node (lf 4228259887) (lf 8633995046589074866204) (lf 4228259887) (lf 4228259887)) (node (lf 99739700883462732043010058) (lf 963886874261880904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1044962122311188646) (lf 7305703363693911605260) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 12416458889) (lf 14227767307) (lf 7969876238833885413418) (lf 12416458889)) (node (lf 31339772698647) (lf 117660629778496) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750412365) (lf 7305541231908302716936) (lf 53331750412365) (lf 53331750412365)) (node (lf 974931) (lf 7969876226739257507860) (lf 974931) (lf 974931))) (node (node (lf 6375612447) (lf 117656804573256) (lf 7674737355146901635140) (lf 6375612447)) (node (lf 11732417495893935570974) (lf 8633941012189639344172) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 52232641372183) (lf 7969732104954111623176) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 891820483057057814) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3490121) (lf 8560081971703559094304) (lf 1368199)) (node (lf 58827831877675) (lf 116558702215196) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412670172895966150788) (lf 963875879145504832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181475939) (lf 720652908340887564) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288604689) (lf 3539315) (lf 7453250308979743342630) (lf 3288604689)) (node (lf 62126769446957) (lf 8634112140179386712092) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921869) (lf 1035953265466703944) (lf 44535388921869) (lf 44535388921869)) (node (lf 199018785882154) (lf 7453376395475658784780) (lf 199018785882154) (lf 199018785882154))) (node (node (lf 102815008792731) (lf 16107044875) (lf 7305766433879904206896) (lf 102815008792731)) (node (lf 1405158271937331252) (lf 116561923440716) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 132505178595533) (lf 7674512142180183867400) (lf 132505178595533) (lf 132505178595533)) (node (lf 15571026104) (lf 936833390257324054) (lf 15571026104) (lf 15571026104))) (node (node (lf 35736342732817) (lf 981896878281670732) (lf 8560226107782356140102) (lf 35736342732817)) (node (lf 12819292319) (lf 7527136372163099492404) (lf 12819292319) (lf 12819292319)) (node (lf 53332287348809) (lf 7305676339897124077576) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 6051252716781923729434) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 548899) (lf 3457325) (lf 7305703371390492999706) (lf 548899)) (node (lf 11476967587) (lf 1080980467862077524) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118368) (lf 1080962874132398132) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 122610245066907) (lf 7231979435594699227144) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 42334217674757) (lf 3490133) (lf 7969903254934091546656) (lf 42334217674757)) (node (lf 24741897609229) (lf 7084369465202851627036) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 8634031095177303195712) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1603338648727093284) (lf 6493974566855176880140) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 10537312403) (lf 819740903416971292) (lf 7305793449980110340134) (lf 10537312403)) (node (lf 12550840499) (lf 125356405981236) (lf 12550840499) (lf 12550840499)) (node (lf 130306155323533) (lf 8634103163766457532500) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175161551) (lf 7674539170375017906196) (lf 16175161551) (lf 16175161551))) (node (node (lf 1279039888305635348) (lf 98965375418420) (lf 7674728341350577111096) (lf 1279039888305635348)) (node (lf 105016045559963) (lf 126458467762266) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430134419) (lf 6789095448238279049224) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 882796790993436694) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 8191264180520473935898) (lf 7158066364012550996100)) (node (lf 125906229436579) (lf 1026940568519524363) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235342531) (lf 1080963973643829302) (lf 15235342531) (lf 15235342531)) (node (lf 53332690034775) (lf 8560181037701221892104) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 139275) (lf 3162463) (lf 6789194542823244169252) (lf 139275)) (node (lf 130304007577741) (lf 8486367050803601473564) (lf 130304007577741) (lf 130304007577741)) (node (lf 57730333745221) (lf 1080969471202164800) (lf 57730333745221) (lf 57730333745221)) (node (lf 13208400238713586335782) (lf 7305658327697637818380) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 47832447049751) (lf 12214919222) (lf 7305703380186586021930) (lf 47832447049751)) (node (lf 103915996995733) (lf 105565599039546) (lf 103915996995733) (lf 103915996995733)) (node (lf 12322848423588720623686) (lf 1080990361923141728) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 62129454063665) (lf 8560036929110215540756) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103914386137229) (lf 1026922976333217803) (lf 7453367415764194721854) (lf 103914386137229)) (node (lf 12953559197) (lf 7896026213243641315372) (lf 12953559197) (lf 12953559197)) (node (lf 121510330671253) (lf 7674566185375712411656) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 972874282441244694) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 7305658338692754096160) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 1080989262411497483) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 7896071256936496496698) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 53332690018385) (lf 6272559594774731063308) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1695879) (lf 3359083) (lf 8560172045895129923620) (lf 1695879)) (node (lf 11879702699) (lf 8412670146501176623132) (lf 11879702699) (lf 11879702699)) (node (lf 120410282221763) (lf 1035944469373550664) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 7231952416195958210572) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 101165808386184) (lf 14630838362) (lf 7969885246033140170794) (lf 101165808386184)) (node (lf 65424633159703) (lf 126456722931776) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 8190984947447971807240) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795))) (node (node (lf 4228112407) (lf 6443040779) (lf 7674755369545411149892) (lf 4228112407)) (node (lf 106115691405487) (lf 918828888426643500) (lf 106115691405487) (lf 106115691405487)) (node (lf 103367511405016791359471638) (lf 6789149491433807593480) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 909835981346619414) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9740205138888510980100) (lf 3260747) (lf 7674674284960909033504) (lf 9740205138888510980100)) (node (lf 90068884532266470469812234) (lf 126454307012636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 47833655337027) (lf 1035933474257174592) (lf 47833655337027) (lf 47833655337027)) (node (lf 6913024035) (lf 882782497342144524) (lf 6913024035) (lf 6913024035))) (node (node (lf 1543675923) (lf 3219847) (lf 7010555472807673069606) (lf 1543675923)) (node (lf 11216124835161333678096) (lf 105564659515436) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1495239061920104460) (lf 1080990361923141704) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15772442795) (lf 8560181039900245147660) (lf 15772442795) (lf 15772442795))) (node (node (lf 120409073885339) (lf 954857688331354156) (lf 7674728336952530599984) (lf 120409073885339)) (node (lf 12416639157) (lf 126457528238156) (lf 12416639157) (lf 12416639157)) (node (lf 16107839694) (lf 720650709317632008) (lf 16107839694) (lf 16107839694)) (node (lf 15839494332) (lf 747685501624123414) (lf 15839494332) (lf 15839494332))) (node (node (lf 10625756950164884652048) (lf 1026932871938015243) (lf 7969930299621600002122) (lf 10625756950164884652048)) (node (lf 35738356228129) (lf 864790090944610356) (lf 35738356228129) (lf 35738356228129)) (node (lf 1549291054346977352) (lf 6789194527430081380360) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293473) (lf 7453205266386399789082) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 7674674281662374150170) (lf 1204357)) (node (lf 12013854883) (lf 981902375839809622) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 837769592691966006) (lf 1597507) (lf 1597507)) (node (lf 999920078253867162) (lf 7969849198544423469064) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 8560226086891635212320) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 819740900531290140) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933166964805) (lf 8412679173491640680512) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307766132933) (lf 7453205258689818394636) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 117110136283283) (lf 963856091224653852) (lf 7453376409769309945894) (lf 117110136283283)) (node (lf 12282388643) (lf 102266795671606) (lf 12282388643) (lf 12282388643)) (node (lf 8117504253868195217548) (lf 1026938369496318038) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974447) (lf 7231844334202947633172) (lf 1974447) (lf 1974447))) (node (node (lf 88521223397517) (lf 954863185621057590) (lf 7674737348549831868472) (lf 88521223397517)) (node (lf 105015911211163) (lf 15435874400) (lf 105015911211163) (lf 105015911211163)) (node (lf 1744981) (lf 7674539163777948139528) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 1044926379994693654) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 6493992592248802672672) (lf 2483101701)) (node (lf 125906229436549) (lf 125351037239307) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 954863183003811894) (lf 1613893) (lf 1613893)) (node (lf 52232909938767) (lf 8560199052099731406856) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 647185) (lf 3440993) (lf 7010591500505180471332) (lf 647185)) (node (lf 8707709976289488486564) (lf 85768350007324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 48933703852041) (lf 8634112159970596012096) (lf 48933703852041) (lf 48933703852041)) (node (lf 128108608643239) (lf 6789167508031340363788) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 10256777044239291965446) (lf 12885426187) (lf 7453313361573549899818) (lf 10256777044239291965446)) (node (lf 846777897163571364) (lf 117660227125306) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1712335) (lf 5682227753418909384712) (lf 1712335) (lf 1712335)) (node (lf 16175145137) (lf 7305739396888977145876) (lf 16175145137) (lf 16175145137))) (node (node (lf 8117414157133615939732) (lf 105562176749632) (lf 7969885257028256448574) (lf 8117414157133615939732)) (node (lf 7084401006900703232156) (lf 7084387488397454164012) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 990909030104334484) (lf 6125057697579801018376) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3293455) (lf 882806686598234134) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3211591) (lf 7305676353091263610912) (lf 13221666949)) (node (lf 819750800901554310) (lf 1080992562758418538) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 125908377247941) (lf 954865381221662778) (lf 125908377247941) (lf 125908377247941)) (node (lf 53332689952801) (lf 7231790286609372577804) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 927837191354269830) (lf 3539307) (lf 8560181053094384680996) (lf 927837191354269830)) (node (lf 11745452199) (lf 963856088607408156) (lf 11745452199) (lf 11745452199)) (node (lf 129207314768067) (lf 1080981565829988424) (lf 129207314768067) (lf 129207314768067)) (node (lf 15638257893) (lf 8191183108030599725068) (lf 15638257893) (lf 15638257893))) (node (node (lf 118759605141640) (lf 15301927012) (lf 8560199070791429079082) (lf 118759605141640)) (node (lf 105015777091751) (lf 14227767368) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 5903624711100845686792) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 8560199058696801173524) (lf 7986798679) (lf 7986798679))) (node (node (lf 12819112095) (lf 128649974579211) (lf 8560226106682844512324) (lf 12819112095)) (node (lf 12953575607) (lf 981879283209945132) (lf 12953575607) (lf 12953575607)) (node (lf 999917878962176198) (lf 7453232278088559411208) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3244315) (lf 1044943972181000214) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9195012228) (lf 3490125) (lf 8560145022098342395936) (lf 9195012228)) (node (lf 102815948431523) (lf 6862963500321660567580) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630687899719) (lf 7896125303430559924288) (lf 56630687899719) (lf 56630687899719)) (node (lf 15369789635) (lf 999876089398607884) (lf 15369789635) (lf 15369789635))) (node (node (lf 5570224147) (lf 85770966892555) (lf 8191147093527231856678) (lf 5570224147)) (node (lf 132504104607917) (lf 11543511084) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510062301387) (lf 963882476886474828) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906726117) (lf 8560199054298754662412) (lf 15906726117) (lf 15906726117))) (node (node (lf 120409073868947) (lf 94564442800139) (lf 7969885249331675054128) (lf 120409073868947)) (node (lf 1515703) (lf 14227865684) (lf 1515703) (lf 1515703)) (node (lf 6107603027) (lf 792708304429301768) (lf 6107603027) (lf 6107603027)) (node (lf 925761) (lf 891800691847462934) (lf 925761) (lf 925761))) (node (node (lf 106113677910173) (lf 1080976070084001868) (lf 8560262138778398425162) (lf 106113677910173)) (node (lf 4362543137) (lf 8855301945472603127860) (lf 4362543137) (lf 4362543137)) (node (lf 1777877) (lf 7453277314084833198088) (lf 1777877) (lf 1777877)) (node (lf 3162407) (lf 7231862351899992031258) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p40379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc065424b84960952473c8f911ce1d529d7c749060d4eb647887d326e14eae289842b0b6a11a29d4c065007e01d29d3c38b07994e969a18820a7474bfc03e53a18a2602ba9cfc42b09254e762f581f6a73703a416692dca7331e040fb539780ca010425d8076a72b0fe417b53938cbe15aa96ec065263e22e440382530026001c96e531f80ca1e9c3eb931ea5ef4bdc9665391831607da425c8e110954e3e1488300a71b03ec0e8808707160d540b4937127174c343ef478b8032032c3c58788a71322e4409537f83a602149bf485791e2215a9c3c21705854e1639f923490cf213c433538388124e0639f8306a6ff0f340b4884d11721f8a984d30901954df602c82a9042e09029bdc7b9019521de1c580cb10ee05a2919c0cb0ad648cc3db5379807a0194074818d00ee1f140885377a68a07d29bac06501c2026c03b9373a6861eba9b8c0fb027109c61c58270a6df160c31b8606a58301bc960536d810e09c241dc8f910754dae03280e9039607d409c9369a61a1fca9b3c8e110214d96446884f0f694d8e40988b90f654d861588300a6bf022c15893368f2f1e5c446535d9026006445c8794a6b70b6412f52c781964b1c03b52c185b24b029acd30d101d1efe3df80ca912323e44485357861e0cc2930c30f0721202e405926105e14d561079335a66a4b329a9c30f065d1f163e288f70f414d4629f80dea58b0334962534f867a090299ec30f26794d36139934b81961e2c406534991ea202a9a3c8f110054d163f9934391e21e8a9a0c18d03e94bc603492f0a67f019c065930b02814cf619792a3072120e647d8838a677203498b82f28f5b23dc3d652c9a5920bca0b3c7b71016032c0b38278a6731a4c968c75525a2230a99bc05901594c960438069041e4c9499ac27310024cce47b880ca66301a4992532f8392063c065809d26131edc47a87aa8f33022c02780ac8f2f032c3cc87c08f0f1ffc40387870f2e1e7c4329308a65b1eec0655309a61201e2995c8f110c14ca63ff9324a64f201c45c8864a64b083c12a5323884e173c248532180ce1e4a98fc075000a04e298ec05324510bd617a80caa637026c17893198f5a4c5e47b881ea62b019c09c531381224c4629c80dea61f4c2c06547938f26032a986c8f10fa54c2e3e988f10f751e4e3c987bc85eb1efc17a88238f2e208a984c00909154c1e04581af25894c1647a87ce8f1f019c3c7530380ce00fc074930180ea4bfe06592c7a58e1e7a97ec8e10fc14bee101841ca5f30fcc0fa52f7900a1e4e3c987d502714bd612f834902714b6696c87fea5e7074409c52f1807a01d2977c8f50ffd4bb647b87dc90bb23d442e48778fba1e2e47b87b8801705ac3ee87e10f161e4c3dc88770196002c26752eb8fde07da974c08705960ff407792e2a5cf01a41fe825303ea1ffc47a87eea5cb0fcc29492e383ea4b8606592c70fdd061604681848f1f03ec06587b70f721eec3c3878b0f1e1fbc3ee87d303ee05ac31b813aa5bf1f544708804a5bb04e403a92db8f9e4b6647a879ea5af07d408892d58fe24b4e47b87c4a5a323ec472524981224922967c797100d092e40380cb0f2e1efa121c2430042092a966c20f04a54b2e17892c981962074963c8f50f6d4b1602b80aca58701bc17292c1842a097a95fc06f05ca085413052bd804600d412052bb80aa48a20c4c08d031120ce1bd831f06c51e6e3cd8832a5474a8c41c52b98bf21daa110c21f04421d7295bc165032d4ad60868158a5671d7c23f85d2a5630c541a052af86fa1daa956d24d006d4aae1d88123255120be47d882ea5530c5c953c38506814a962c585fb0c5e04942dd52a391f62092950c57f0b4d4a7e314877691d323a43aa47e98fd2224e4798892915b22b447d87e68f3b1e744568604a53b0e4494dc8b31182210294cc88f252f23ec45652958dc21d9a949c60725231d5445788f311d14a3e2e9928d911e226e47d889aa5170e8c1d2832305114a2693f875ca50f1fa4413c8f3104d4a161c38416a507106417ec2fd01bd4a0639d8776a4ff00c4019868aa4fb08941718288a4f70edc3bb527985c20a1a93bc2df051116262bf858908a6006442988f50f0949d6380862909b61472939c5ed24e315f42d2526f803e00cc2344eed9dda0a648bc526d8432085c1d3526b87460e9c047821705c20a22934c217054e0a1a933c3db074548c62199230a4cb02442a0843309d1498e9318e41094e38ca931d25b1c8a12ac718526191ea207292fc3af074d211647a8844a4bb0ed43bb525b897a129471b52598bc648fa000c009000a000429684a50b96122409d925790c6495647087d4a4a7125435e875ca4a30eb418b833ea49f034406b8036a49b086410d875ca49701c42a08492a493150c27452478e960b74922c54b01bd490e3ab85e0a48314f491fc1e10ca922de47a88b6a47b034c102523b8a7a15da91cc307246f0364102523588260c1a919c8f5110948c6048854109c14896048842d244948be29d922d80e210ac24a522b8a7615da914c06d00fd489e036853b0929489627e853909c1488e29d8492a44308fc11b8036a43f1c3c31883bd0eed48763188776a4370b8c1455219843a0a1a90bc4cb0c114856366920ea42704240c152118b1e164401b520f843a0b7c133520d8c6e482e2c18604a41317bc2ab847f0989) (ReplayFast.packedGroup 6 0x1ffe0a18f468fab1f540a7918e8fab0b34034834f25ed059e0b3901921f644e47d9808507160b5410791c682cf201c4238167202a1f547d247e383a601f49b481f48fab0d5403e87d511c220143ff4167859e021c10792cd1eda39ec0e9838b01ca0a5413c880f102623c445c88030f661f8c0b3814f1f02063c04d800502d14b361aa820f010e01a416792cd1d1a0a5499a52cd841e021c167838b238f09e48e2c80f0fa723c43e9807c908f0b3c877900b1f363ae404381d3071603ec14a8275102622e43f18169031e064482c81431e69201e02792288fff01a416782530fb708243e7d31d21611ee604387f3101e07d4139849b83160a443cc43d582923c5209cc20f010e01a49668807100622e447887d7101e04e413980f705224c1c78a416780d20b3c9ff92cc80fb074c034835526e101e603c83d5222645c481191471c363f2ca0387db03a203ac1078085059a01a499481671e8e015c0e8820f010a0b34034818b035e41f403e80cb83a203ac3d188f10fe610040fa407d81d601f424d8273101a23dc3dc87f1103e032c0fb82f30a52154439885772385126e0758075008246dc03e808b052202c4275851323861edc25484bf238e46ec8e280710a8e176c9a7416781f60744075820f010a0b34034803d25e21e7c47a87850f9e1ffc0b3801902760954294841f0906170c8dd807109351f6e0e880eb041e021416680690fb641f4423818b26534ca499282730d5e203c40688f111ee1e8c3dc881f00ea01f406582f3008211f4a0b532981160a4414993372195126e034934f09361e7c35788f526514d3e03a8041273e46da3dbd3eb0a5e197c3db88f50fde22140fc82ef0ad1211e07d81d1010a01a40b587df0fba23c447b87a30fa6200c3dc87f100ea01f49da8255019607dc020847b0d5e1544a0a47db81f60744075820f010a0b343ed8273101e23c43d192f10fc305147a347db81d60214045829105264c1c8658f4700b24bc4056879f031623d43ed816a87ab01e41ea90fb21de377c8058f9b059e021c1c581d301f64d549ff87e102da05a49fd905907f2063479a934f101a23dc42383d0a69f015c04382cf04f209d4103820b05224d3c85453fb831618040758065010e0b3c9e3880f101a23c447b87d30f724fec065912d0a5204ec2e1923ea7f703ac03282cf08e94f1e043808b04f209d41058291266e42a223ac80f101a23c447b87d30f7211d409d47e181f6074c075838b010e0b3c3ef87dd0fc223c447b88e10f8e1fc4408827904ea081c003820b052242a402c93c720b20fe40fa818d269e3cd29e3c05901164c1c0568f35031604449d6c32904814d560e980eb00ca0e2c16793710f9e23d43cf8065010e4c7c45c8813278e09e21eac2d507aa4ffc1aa8f6d1f6636247d2808503a60e2c1078279101e203447888f70f46211c9aa8f8107f20f429aac0eb028a4bc478343d585aa0f546ce901927f63db21eac2d5010a074c1ea81d305aa506489c407980f24d549ff93ad21f643bc6ef900b1d720b3c043838b01d600ec14a8275102622e43d9809b031e064482c940f828a3cd29d6c355281e3db29aac07926aa01e404281d3283643ec8778ddf1f363ae4167838b00ca0a5413a93ad101d506e0e9808500d20b54a0d8dff22723ecc768838b041e03ec070803b04f2203c40688f111ee1e343e988030f7200640a0825b0196508620f84830b861abc294941fa2f65076038849aa8370b540e9808528360f561c5820f04f2203447b884707a9506e16a81d328333e94a058df088eb18fc0654079a22645c481191471c363f2c7728069059a021410780eb03a203ec01d829504e64c94407880d10261abc47888f711721e343d187b9103e1ecc00c807901960bcc04f844108ea505e2a99415a36e46ec91791c2a6ab402c80c8e8d202a01a416a8083052a4d52a09d36704f150461d783a4a6cf4d9c3f0540f810a01a416a83551f6636247d28e7b01d60e2c107803b04f2203c47887a300e9503698f884d91722132a05c0eb25b94e9e16a806903a64e9ca0092cca8131dd420a5407a22645c470d8fcb231e0b34075940583a2500e1a792dca803200c4788848a7ff4ff47cd834d220d4ff61aa834b1f854fee07581d725b94fe647a87daa7ef0d3c59053f591e223dc3fd8803103e08c412a86d305e54fce07b8138a7e31dfc0fc53ef8a964f329f6c21504894d2e9a58278a437023c90d53eb81e614bc06547bd8f7a032a9c6c06927194fa6013802100fd4f9e29d80dea61314f406f52f5a612027a3e4c8e10f911eee03280cb00ca1eec47887d325e94f961fc81f4a7c7075c9e253e186aa1e4a9efc85d0f3d4f760328074a7b71ad4467c8e7119d197632e856aa7b34da40fc53d580ca4f529ebc06500f94f563cf807ca7a70b44966487391ee21ca9e8c08f05ae037a272c09109c94f3e03293cea617032c985813a90c3032c3db87bb11ea23c43cf8861279f01dc004848889d3024427453cd80de0b6406f53cb896a15929e4c07d268a07e29e1c1d3010a4f0a9e3c00700e94f161aa92dca78703ec1aa933ea78309e40098168a77f00ec04f53bda686203a9dcc52b00ca109c9dc53bb80ca4ee6254848aa76f22142b3535d80ca00fc105935d04f11f063e080caa76b019409d53a1819a4e829d9c3c303e94ec69a1888891f3)) (q (ReplayFast.packedGroup 6 0x4cd699a9128a86f082c01f93f4a86b07240c6803d273b100403a531b8e72416407788071d72063c98d83fd273a441a98dc2950596021c98d8007101550ce38182c2a8630114105942f81364d8c139539d839205240aa8f9b1e6a44ac07d818d273a50b698e90a8a73b03bc165829304160124139880f10221f1c98687f502264e7409d5427810e0a4c105880a8e731ce4a13542b86924bcc7cd54279d72039414a82cb284e3cd40c880432636026c3d7934328564f746ef542b9d723cd402180e50322026c3d7930d0f8e03e40a79107022250a67cd836d25e5509e75c80e5052a0b2c0a18ddf00764f74a12c7a71046508e179877f05e1207e139880b2666207c3bf82f2a83706cc0da8776a8330aec3bb4431886210bc3ae42bb80b20aec28d80b0a6ef0aec9bb541787e6080c178829101594c7e98f92f32712495413987a5000e4f72a09d3dd25b64bca417c1df04091ce64038ddf01d601e441793fb2152016439c8f35035e02bca09814727ba4f5c8958041097e446428991288e7342a488380eb007a4f74a09818b0e723e6aa0ac51b0eed504e3d3882300b2077c16580ad05220bc4a07c3f304091ce601e80eb27ba1e8496980f902221e9c411879f27f24c1403282cb010e074498a813b10e205ac1b685c30c0218fc17b912d24821ce4894482f900e377c075807927f6503c205836b03be0f047cd882f280f062c102482f807a03e40e893dd0f3e1e8498292d3262a04ec088830d0ec60cbc1ac882f10494fee07582cb007e0a4c10593f584e64fce9da880ea7d7166431153e785960a4c9e5c0492787082c1968273045e4efe3fd880ea777064499b53b5a6864f729cdc1451e714e562e18498a72705149aa5379901e4dd69a393c0a6bb062c056480390064f0299bc0f90fb94cbe9e0880524aa4bca992c81110960f323ddc06f0f751ede07987b688eb076423a52e781de4b9a3c7c1d50f1d002e044800aa647019499b480b8596202a98dc08326354bd604192f4849701a4125458981c64cba2c3c5870b11494e0389252a607021c9ae478780d61e1a931c1cb26051f7616987dc84e3021c138525b81da4f2a47ec52f272523ee167939491f30b549e148f78a664c8a47ac0f926f123ce041937491e31b4493148ef83964fca03fc07100fd23b603893e691d7072c9da48e983964e6a471c52d2775238604193be91b70b4499248d7897e496a03dc06500f501de032807682d302140b4425380d2094a04fc083013d028e04180a284ef021c13b4273810e09ca0b5c08502d505b6042816c891b01ac246448b80d6122a04dc0830135134604484d0891301ac244449180d61242247c06b091d095e034825684b701a412d425580d2095212cc06904b1050603381408277019c09d413d80ce04f209fc067027d133e04484ce813b020c04e40a18106028213cc08704f1134e04484d284eb021c13a48d191e623a2462c8f311a1227e479889e90d723cc435483191e620c2460c8f311891e36478878c914f23c445347fb91e21fea3e3c8f10f8d21c647a88f88f0b23d43c2485191ea21c2421c851108520b6428882c9037214440d47ed90a21fb2459c8c11165228e46088a2912f230444b487f918221fa437c8c110dd1fae46087ea8a6f238c29b48d591c6236a469c8e311a521f6471887c90db238c43648c791c6231a440c8fb1101233647d88d6917723ec466484f909e22ea455c84f11552236427888c90b7213c42d48b99172235241bc8b9106d1ff645c87fc91532384454483591c220d23fac8e10fe91e2647b878890ab23dc42a47f991ee1fe23c1c8fd0f051d56477875491cb23b43aa488391d61d52440c8e50ea914de44185368f2b220429b40198f2a00623c8c79100311e363c680188f131e2400c47858f0a006203ac0e900ca01d29e9c38b03a60b4c1e653c980ca0724075803d031a01d29e0c06927a54bce07d806725e54d3e0e4934ea743016c9d0535b80de4d6a954c3ad255149f6047927ca4ef023c93b5279811e49e2934c08f24d1488e038922289c3024427040b5811602d2058c08b01614856037921484bf01bc12f44e38122138a273c09109cd099e037826684c701bc131426180de0982132c06f04c90a3e047828e850f023c1434289811e0a22145c08f051548660479218851b023c146449580e21252057c08b015d02b604580ac8167022c0595213811a484a0c1c08d030506060468180830f02340c3449780e2125a24cc0710931124e0388492a49710cc925520f80de483a9cfc5170eed4dde15c87769017202c13952f1839210049785371848609045ac86810df501d69bb80748f47203c47887a3262d4d566b681911aa14d3e04280f9031a05a299bc663097e4f2299ac5130ae54bc6075818d26ee4bc2994c7010eed205e4718816a62f03ac97852f7876a0afa0dec70b0eed06ee0de877503754b3638782be901b01a440793f51019471e8e3818f031a398a8e3ce9f03223c8a409c2cf1025200e40188f10f7145c683a818d1e81204e07783f905e11f7604381d30716504c0b447d583ea021c3fa87f111c223dc40887dd2781059e98b880c80f301e40b3911322e2408c8a38fcb059a02140e8820f0faa41f407788071dca0a540c78273102622e43d9809b00863d1c0a4918f069e4b9a423d31d21951f5607d81d10fa9) (q (ReplayFast.packedGroup 6 0x398c73d8efb01f200f498b81d10f3e21c498292ef0f0a14a409d9331083e170c2e5947f8d5e50747775417841e0b2c46d82730d5e203c9a1947ea12f083c165944f28ee3d0414a9317277a09ca3d1c7a30032084c03c941728de4fec823805901d60b2c7c081d101f6053484b948305223e0405680b1031606dc0dc8069010e52049cf9094a90303ec0e884bf27ae1e7c98293f910e204eca40816aa907083c034808711b609cc357880f26664d0c986937b27ae04ec29484ad0b86126484654818c7e42629b3c16926ce09e2a36c38902d1516e3168776a82f1e8c00c93fb208e0164109820f00d20b2c0438f2301f24c5c01e879f0f424bbc9a4878525a6094c998827304f219d43b08291071a4d74a368580a1331de484c47a38032084c3d18078a81f4d0c03b531f8a9248b23d1c1df01d61e8c98381af0522503c98f47a3a9021e8c96787a7262e51423d1d4810f4601649fd81df01d6083c165825326620d243b09483289e52143cf87a72692208c13c941728b5521698b8f06a907083c03482cb010e3d0407c9317007a1e7c3d0878526924b4c33a827304f20a441c680ad031616060888581022552063d1805901d6083c165840b028a054ca408801259e4ccc3d38273262e4f5ca3c82911eba12fc05885131eb552060ef820f0596094c99883490d5e51fc3cf934928b609e2a3fc0eb262e4f5ca3c8f5d097e12b47ad922f1ea51e8e9fd87a328fb430ca278f8e8f474fec075820f00d20b2c043836b028a51543d18f2b1f1e062c14880f9262e00f40e880ad0f3e1e14438802300b64c14977852921a204ec998842128f7170c357941d21b151e6075931727ba01047a554678e161a8c28e5455841e01a416580870f460a4c79580f9262e00f43cf87a125de4d243c292d304a64cc413c86750222044c3b0838d0b034d4c2c0881f910220923d1c0eb041e0b2ca1b82730f463caa00cc2130032039440f8e9f1aa2053ca3b53eb8842122a40fc01901e602ec109881f1b6a4254a33820f0596021c1498273101e51bc9868069029205547918f81212e03e4024813b0f1a170c2e5841f2446423240fc0f30426207c71c945500b2517c9f58291015a02c40da939ea7d701e4109881f01e638e405d820f0596236c13986af101e4c349f59460a8b70e24a2553eb83be102c0a28d6d01f2054c6c48e3b0276170c2e485cb1c7a38bc29e9241040a507431593eaa8ab083c0348dcb0526236ca2a945b1ad951561658dcb052609cc407930d0d5e03cc71c80bb010e03e4024878d083e362409d85c3090a38bc29d941ca8a70e2406e83f0903f050c02780f304260b2c40f82910f3202c40c5814f28a203e40a8945327ce513ca2a8fe2903f084c98e881ea8eb145c05853e7a34e513c7f0481f841e0b2c139880f261a236c35780f3017601a40438151029e207c7a08fc3234e430c8d480f9009204ec2e485cb0f1a170c8d5919d083e14f4a0e481fa89e3e3c9f38f068033084c1078087103e0064160ce9f052a0b0200cc20f00d20b2c04394751aa20a5446d82730d5e203c9c4930d1b12074407d813b0f7e170c24385291c5e507420f842b0032011c7125475829e083ca3b829528ea4ceaa3bcedb289e39eaa3ac20f010e1dfc40554738086064404d547185d251ae2a480de8583202c3bf933a857b0b043b982bc903f084c40f946b1b6a0524a37d07528db513c7c0546b8286516e0a29460903f084c107881f1b6a516c99d829328cd4cee165933b04e551a6120821b0df5516ea2d9467a63a411aa32c5292899516e3bf9426901b083c165829311b62034139481f842601e440f945b28c33834a278d88a8bf016415c945d836602b2a2dcd6d01f201a416580870816516c14882931b96016405680b1036606d427581531b1238ec0e8945d28be5184a31c52f2891518643887bd110a49542b485670bde04eaa2ec2ef28b9517e9cf8e38a8bb4ca45ac545b81f2083c1658273101e4c340a98d891c760744a2cc13b0b9251263bc8e3c901b083c165880f268e094c3b087fb0f8e4e24034808700922034a24481f8426207c149814f28a6513ca2bd31d1f1d51561078069010e144c7e8804b0b46044c3e192ef0f0a4cc420f84210d5e489c7eb545385264c7486154519e823c1ca27c34f265d513617480dea8970ba41f8481f8426083c1658087103d51260248019045e08c4089867506561124348858125a1511e0db81b90eed5116351846c9147228c472531b81f607243d787ab0f624c349fc87f5262a05a40fa834907121ce61f983f084271ce482c80ef00f24c6c6ef82131d720a540c7803b2887026c99ad3b50f5d084e07781c90426441c1fe9427215201641ac8f35263e0a44a1a804122324d741fe806501de0b2c97481f50a521fcc3fb882305ee1cc499a9441a6864f5a99ac059287e4cd2a1ad35d00e94c7e165808705e2202c410800727690d660e4818d007a01d2109c0ef05960f041b594351e6a015c7cd814d2256084c148829321520cf41ac93dd27ae01042619119225e1e6e351824286b30a449ae80ca84270724a1b931f2152084c3cf93dd27ae010426184bf095a44648979129223e1a8c289842b08d5084e07d9305269223ac13a82730ec617141c6821306b21e6c3aa543f897e1304254912b225e447ca1ec5b528771a8ca1cc42b08d9) (ReplayFast.packedGroup 6 0x37420f85c3090a4e46357941ea6e3102c0ef9371031606cc0da936728a64e529b8d39102a6016c9b853958f3615da9c8c0af02a6144c9b8d185097245d28ffc1df05a2022c8ff807b0f3e4bbca42933101aa51c28ffc4bb095e45d48bd88318a261e8e29d85708f371d0c3bb46398816077c045918301da0b4403493dd0f3e521443880d528c90bbe403807905de43bc80a8df100d20b3404280eb0c723ce402b8fa503a203ec0a290610f3645641ad87a321620cf4418915f26ee090c05686a121c706dc3bb4831867a015c1ad8fa501d60b3403488310f3e1e84982887110aa04ec81a8207002e001c9bb80b1049213ac289868d229612ec22a50358b8614a4977806904aa1abc2439153283a48bc20f914b00821e12418c05727ae4e5c26184af2296456c9d591528f4701a410493a9007e498c3cf87a10f1214a498292ef083e04ec12a85c3090a1abca0e91528f373e9480a81d100ae02143ca887124c61e7c85893dd27ae010426084a9097e452c8af9153287a456a31cc0eb202a02141668069078203e401e879b20c207240c693170f3e1e843d293f910e24b4c3fa934f02d6044408981f7061e0e3c2bf8639108222cc302479ba02a03ac04282cd00d2022c0ef8fa503a24c5c3cf88710a520ba406f80710ef2454c29a915c8f2b14bc3bc915c8d6302c40db939e86b706e428a80ae85df1e6ca46880706d601e41e0883105de36741ad8f1500ae3db40e586b085df1e6c418948d0f460bbc02b81c90d63518c29bc0ef041e01a4165808704e6236c99d880f26661abc3989343261a4dec9ee93d70a520014020847d0ae6144c7e891cd272a23aa28bc04127b90bbe0f4836b28aa016429b86b1052202b405885150a2e06fc1db83bb26e251a412182ef0dc62eb2358c765282d14de1b5945500b20724077854d00d20b2c043949529020a4405680b10316144ca3c879f0f4a4c149fc92ef10e21fd499881f70d6652640e480fb11d64e2c0b58537116248322e2c069010e130c9eb879f260a4bbc43888eb266217242e585c50d6223443ca4fe5a90a1e7a7f1c42b08d11e6ea46820f00d2201c1b58079078220c4077879b1b3a40cc1ad8f1500ae05347b69035039612fc331949b27ae0a443d280ad0fea4e423cdc831291a0dac3d1879b00ae0164a2a479b8f36053499e8291015a02c40c58123037213ac8718fe328ce090a7f1c0ef292e3f847f28fe323fe1cdc33193d7276215b2a4bc0ef293a525c8ffc4c1097e47faa4ec0ef23f647dc065949389864f5a871d3fb01de3e3c87090e3019612fc9eb533d839203bc10780690596021c13988db2936203c99986af1fc24d0c986937b01f64f5c475852908fa170c24c91e48f37072407781e9041e01a41b59455267a526c14880ad0162062c31881bf0ee60eec28e879b267a524ca4cd2f11e0d524e97880ef29323d7a99ed2f11eb520c6a46820f0596201c1b58079078200646ce8ff727f605140a990031e2a3db4a0b8059007a4c5c07b82910f3e1e84056934925a6062ca49435b841e0b2c01e931727f61e7c3d0900325de4d24969805904a64cc413982790ec20a4499e8313015a0e440c5883d022220c407b835aa9370b2c04382732676203c999934326f6154c9eb5455a7f651540c68f2aa9331304a4bc0cb27ad52569788f5ea92709e499e8110a6d3196c2e481f726d204eaa48c13b291f4c143e1548d8426402aa32c52f28ca079c8c3548b8b9e0502a38c6b328e245eaa44c87125d54ede43893b6a90f210c3aa547b8b46044aa2cd26d04814d760c581348f4701e410980190f46015c07781c9041e01a41658149029a38ec9ae8e391b1203ec02b9463041e0b2c139880f261a51629aec08b010e47f433187bf10e24e243f7827303ee0a449ae5463852202b405881b703724e7a8fec5290a5e14b471e8e2f03ce01c4a2647a386d603bc0e4820f00d20b2c04387a31ada063407c9367101a0e346e5805923fa38e4a248273052202c42898e250096518c3df932d04964b3c3e3878d04a619d43b08580a8c70b2c1078d6d01f207240c693671c4a012c043806901de20341c6836b0ef238f46c4932f06ae4e2c0fb87f30f8e4d1c3c693310cea16029c5c63b0c7204ec9c5816aa8930724408933325fa1fd49bd816b03ee18e4a2451fd81de0b2c04391fd04e60a4405884eb0f6e51228fed33328c64dea3d1c0ef0392083c03482cb010e013c0aa91fd04e60a4414980ad0162062c98e8f2b1f1e438c07c87a321c2144c868804b0b46044c3e1930525de21c43c2813b266214a420f848328f51e8e14880b109d60a4c03482cb010e1edc3d151fd81de072403482cb010e203c4089333261a4d1c97e87f526f64cc429486af290e063407c81f702d6180431c880d23fa079c98e90e4a3fb1abca2b813b2912170c32a91fca91304ec2e185cb0caa12648f454879eba3c1c07d813b0b86172c24c8f52a12f0d249978d888e730d2439c47a38ef24392160c42b28390066109820f010e006407587a3212e0b02a42c20f25de4d24a41c25304f24fd61a4838907e1425e3d1801901d6084c10782cb212e0514a3b829500764fd2a40c0eb041e0b2c46d82732676203c36b9440a12f1e8c00c82132902425ca41829528ed520e10782cb04e6203c9a19484a90303ac10780690596021c0a99417052a)))) (q (q (ReplayFast.packedGroup 6 0x126e805911303a643bc1c58a67220e00640a18f9b27fe3cd407d931509361f4485492ed26be062c0b4449b84160b4c07c80490fba126c9e14a678032402c0a790590392299c20482db06020a444038eb9031e038c0a481551e6a44ac7cd80f900864da4a0f903583ce44b2533c0192016053c82c90ef22260b4c81a8eb9031e299c07185812151299e80590591d72063c87791130716006402981491e6a06ec9dd8a67040e0e941d48317055e090281ac38b05a6072402781491e6a03e40c6934f26ce1f7c103800704161f1c854901982220ac49d64fb38e060b1279dc06108d11f6e16888db26620a4496780ad0f4e00e403d421183ee02743d687f08033006489c90fb0422459c80c944f1f65084e02480a1865a044203cc43108d900661098211003244fc80a807920c202843ed8df09dff00ec0c780748fb70b3407787da8143418405090149da321f427a40a1a27e0b341fe80a110173e943fbc34f25e502860e480ef0fae4c1441187ef05e207d4148818b031e1e6476240798426084400c9015059a028407580791be1028600c8213059a4054108913f014237c43edd4051f49153e17492448a6f19f437d45178136044409cc7c70f5d032e96981128143084c1088019202a0b3403cc079014207447d240a182863ce407c80a10fb6094a050c80524aa4c547d24079a27e0d3c7d240198426083c1668079052a09cc40793470422006429b901c8033084c10782cd00f20a5413993890f6620443fa80e5010e01a410880190392063c0fb87bf03ea028429483fd09d6153c2b891a680f3084c10880cb203a3a3403c81390a2e073c3fb451781de0ff4a13900300b2083c043880b05223b446ce8eff0a2e3c5277fc03d28693b4610780ef010e0ff44058291059a1e640c583d525cd04e60658e8d1fee084c108807902723db4406c1d90fef1de481b47b7a5de14de9e083d5869e3db209cd01d1eda0b341a781388197084c10894770032084c1088079100e51840e480ef041e021c1ea80cb1f860ff440582910a2f0ff402b80ef059a01a405680b1031606dc0dc92e903ea01d429487f30fee01049a1934710464f5c99882f708fa1abc2a9939f23ae48b48f242c1a68a07da065d44f07aa015c0e480ef058246a43db8537052202b4058818b0a26032c28b91948f6f513c0e480ef010e0b3403491a7267a0a4405680b1031613ac06587b727ba4f5c8d58041095246548ce85c58856176c2a384928583513c07d83d500ae072407782c1052202b4058818b01964f749eb8041097e465428993e687ab0f541fe944f27923c1a1ead2f11e810b0610782cd04e6203c986813b0b921de48d5421180f20b0410890fb203244e4768808507aa41ac0e480e30b8a37fc01d93711f651e569fc816a8ceb038c31fd3910f4917160a48ed1203241ac0c780e31e7643ec16881c901f2021403493ab260a4fe4438816b0b8a04ec7d945c58c7e1de48c34581852e50c21ead13920323b440a78dff07aa051479d43d586d60e360c880f900760384107808505a201a49ee879f0f424bbc9a4878525a64f04998827304f21d8433a8297071a1602108c2c100f2084c166821101de171480a8e8d041e0a54139880f26861e5416690151d1a083c1ea80ef0326010c81a45c5901a1714762803b031e07249ce4ead861e0e3a2e2c2cd041e171401d91748b8b083c0e4808501de0b349788e631cf603ec9fd8ead067a50840208ee9029a171435182430522236c99d86af1df71cc437245c59df60b3407781c91cf603ec474835306ae3bfc2e2840126455086107806927ba1e7c98292ef10e21e1447593310a52107c2e1848728fd505e279809c901b2034762818f1be207a40a481bb282e1f3aa0fc18f01360ba498d541784520a6415e8a60a7370d241f853918fea4e428c1c78103e9203607781e9101a4e6c8c18d88a737203410782cd22ea39ea406c20f01de07a41668069101a4e6c8c1c149059a471c8c1941700864c7479554179cc6012c95d8ee8a73703ec04280ef1aa20a540c7944904e5460e14994310092398a406c0fb041e03bc0f482cd22ea35440a491c71cc6203498e8eaca2eb03bc0c79035852a50ba108c213059a0b0410890151d1a3fdc107829501ca09cc4079343029e1e566ce863980764f72108c213058201e400c8ec520c2053c6f880e5059a3e9401d93dd0f424b4c3cf9305010a01a41b581d101f6504c09d887106ae0d4c3ca9159206a0844104939b03220444089832f05df15f440f4213a016084c87742c180f2201c17790fb203244e46ff863920d60b048ba9182a7571fbc9c8d39903e945d607481c9010a45d47d9808526e303ec9b8517585a2083c0348039008245d428980b1052209cc46d880f26661abc9a1937b245e4f5c23e917aa6e30b44107806927ba1e7c98292ef10e21e1409d942126610b0607481c905823eca8c2c66303ed0b0607d808526e2010401e91751e760b043cf93d7097e05348c242c185a201a498292ef10e204ec99885290a5a170c35782c122f54dc6168820f00d24f743cf930525de21c43c2813b266214a4296841f0b864e4231cd019227205147d98f3b007a18e28ffc13b25be096a8c4c13b24aa1e4231cc08503a218e407d840b03be0b441078069265e0d248ff918926e201ec3cf930525de52143c2813b2662) (q (ReplayFast.packedGroup 6 0x101605082d1080a444c89786b11c3636d41c583fb0fa91ac61688581108e083c9dd938d0d6144be168820f031e447e83e838b04f2203c986807d1f01444e895911305a2160488f8846a25b0b7439f8302a23f083c9dd938d223d44ae168820f0322402c3ffc7ff05a2083c1c58279101e4c3403e911f82863c1a88cc2dd26c11ac67c08f070d6205247e151139c364e346c45059841e1f749c680f91e0d101605082d1041e101480543d187160f42805ce1b071609e4407930d00fa36227cdd3ff27813cd67e587f7231d3ae60e981d11f951ce616e8018880b0b4410788071dca0e2c13c91c51cf509de0c58799015a36d402b818d1ad909d676d838b03a60d2c99282788143006480584051bbe028475c827505b609dc39c90591f363cd287dc42b0d82125279ac1c901c200ec31f8f34a15313ac04e4f9b839209dc01d83f300e91ce600c840501423ae439c82748e8f1d1c3bb4f3580ee0c1c39f8741225e13048944739a016377c206827705b6038401d8739108b038431c47398f421eb49c7809a84ef062c0c791ab20b109d62028ddf01423ae4070803b21de402c00c911305a60e2c13a858104ee42a43d5879f0136027403b829109d6211479a8f9b22521ce482c87d507e60c0480cc0dd0ae11ce62028ddf21de444c16980a11d72038413a8581215200ec80582770f3e01dc3d5809d01360a444228f351f3644a427581d300ca021400c857101ba14a418087bd10961ce27cdc05d096a50fc88c484584ee1f0c07c93bb0222044c103832908960904030911884eb402c87784051bbe028475c80e1007600649ee818f20b2444c1c582d30f3e4d24422827505220b74180873987e6104c87d41638e9215da050c019080a377c80590ef014241640748163088a444c16d8739007e010401e90a922323cd49af8b7d8576511a39cc0e9039201d49ee83f30f3e1e9498293f90fea07dc7cd80fb11d64bcc0b4816b0c6e0d241c4912d0893079c1f8444584ee1e7c9ee8005000e1f7213bc38b05a64fe49a49323002609e20b1c0e900ca02140c5818d26be3cd48548057041600fc05680af27ba0a443cf87a126921fe413b823102ca058c3c282b7056a1ddc31686290a322df42249118814300642028ddf21de402c9738739220e111488982db081a077c53390a9007e028405e8205035e3cd49c793c294cf103416d935f28be016415881b501622c7c18240a1a7ba1e84969912b035e3cd407c80a0888b377c22281af1e6a03e401e87dd2646081c10587df21521f1c02c90188e734b9c04584051bbe43bc805801914ce06bc79a80f9007a4cf43cf87c327ba01ec08880ed065244a49b887dd22260b6c0ef88ed223e12b439c5371840e082c85480590562090299ed00b01f2104c877930527f24c8c88982db03be50ac7cd83f103a251b2991c38b03a605a2973c019080a43bc805818b088a444c8d5c40d105d44ae01f820b00ca4f748d58f35028e44ac9738f9aa3571e843fc92d30f3e021407c832d0f0a08bc1198115052211248d54a678032402c8778405088a444c0ef82db1bbe4d7c854803f0116054c7cd912b03a203ec97380ed2252299c476807b223e1e7c2e5930502754b9e07d81d127ba1e7c982813b0b921de489644459bbe4d7c854803f05a60e2c9e3880f26864f7403d80ed2252299c88384451e6a4c1c02b835b056a45d2222d3c7101e1fec01f820b01f20cb49e1930304660a4422291ab815a016c88c4a678826299c89791398e9248e2533c4c30e73054c89546b185a60e2c1fb87d489370ef438482c487b30f6406f421b85660abc37d8759043619f41a08246880b402c8778a67220e126c82c84051d7250b4071818f0392082c022829701361ebc3d8930d0ff61fd4117942903e9101600c900b21de299c24d90592272444c0e4910700da022c02792e92152082c39c80bd017e03c489492e7225a46ac202814b06b63e6c89580fb0b9204ec3e8933304e60a443588798880b4ba4854820b009e0b6c8058f3501f20124196821327861f2c14887fd0f3202c411986310a2606fc88c84050d1e0c143a4912ea357062c0c687991e6a0a440a58f9b235644aa973c2db2353079c9844739a5d242a404581c900da46a439c93231e6a052c7cd912b01f64da49735323841603e4024832d04261f0c3e593f90ffa4d3c135822ea5d3013c16d9035a6be0ac49b08303016210143dcc70724391ce68d4808b05b60724036820b0f723cd40a58f9b225603ec39c93690a5240d23dcc20b039203e410987c707fe1ee28d4c08b05b607240368085031606343cc935f1e6a0a44854814b04163e6c89580fb235203248d592e7a25a153e0f3854ea35703ec0e485c90cb604ec3e887d92666213c13b81650c8146a60338273101e4ccc986937b027614a42e49035a06a037a8c3c20b04e64efc1185175856e1dda39cc1c9010a019c07d878f10e21ef49b3912d0fde49541c481e703ea1ce497951678cc6159289cd10705a60e2c1fb91391d72063c07187d4a273441c1fb838b05a644e47cd93ff01f64dfa89cd10707ee0e2c169818b278e204442590fba7fe4f4a3eac1c90fa941ae21084888937299c00c849b081a054416d83070e7e1dba38bc71701bd2c7e38387768937299c877900b22260e2c24d8eb902863cd41b393ff03222c7c53283b10749) (ReplayFast.packedGroup 6 0xf2c80e87b70f3e4ea49ee9003008200f49af902916fa3c521e5c2db05a210249b0900327520f2c3cf81c729090f2e16d82d1010e01a4a1b93a905221e7c1828871290a120c0f3903686b30d640ea81c9213211141e58580888b0f2c1ac84450c724e42401ca6721c111160e382db05a24ea43cf9485081a4e421e5c35903a2071c16d82d1081252143cf93a927ba00ec73d840905b64d847c7435986b2200c1e582d1088a1e943fa94771fca3bfc0c7939890070d641e5858185b60b4420681df290a1e7c222d3dd007651da1e5c20f05a2111446d435987960b44401879f041e4d24139829104f20e243d287f525de4c149e083491e963f942c0835908e9160616d8057015a062c0fa83f3060a16041f84fe59f02501483a4f4b90061e7c75cc2d1041e4d2446dc27305220b6c20483008b03015c96281b9036e1602401d3a905b64f749eb8039000a200c81a947c90070b6c168820f010e01a4204936106020a4413988db1f1e203c99986af261a4dec09d852908fa170c24c90d887970b6c168840d03be3f949d483cb0c73299ca3e43cba752103416d93dd007a4d840a28f2a871b0fec0508019071a408c75c88030c720f2c3cf46398c723a32401c3fb071a200c0504eb9a046200c0e68ff707961e7c9d493dd200600f49af81af1e290f2e168820f25de4d249e083cb04f1203620787769007408c16893c51ed91f8601d84b509e601dc240d3730139112673d93bb1e0d0e361fd80a1071a0062222c2d1010e01a4407933326864d1c9bd93dd27ae4cc42948041007611f43578ee9245a3bba202c7010df50d661ac803d031a4f743d287f527310e36168820f071a3f2c1c5844504f2062c407934327524f747c7803b08910e3675c82d125ba0d541c6907d080a3b9401d818f0cea4f72202c2d11d724b741aa80fb0902432c2029118871b0b44a028eb925ba0d548c780fb0902432c20288031dca0e343f04803a8be4d7c1588059036a0c242c0cb1f0161120616892dd06aa083c0438069007e4ea43cf930525de21c43c2813b266214a420f85c30902121e357941d237510161f982d1041e10147e5838b088a4e9c13c818b27fa203c20993431f024ea477f8f8f08934d7c73d440587e60b44a0292dd06aa463c209840f20fa0d647a38eff1dca101414882b1286e432a202c057015a02c40c581b900ea1ddc020851b236d0fee050801907f611246ce84051ed9120e29787412065101640682db05a2083c20285811006120c7fb858100da0b6c168820f010e01a40a483011e2a0a4407b827311b6203c40893330d5e4c343fa937b027607dc29485c3090e18ec8179037283a079c01792e28907160403682db03be4dfc29480df0116120a2c0c3f3081a10247fb901d03ea0d3c9ba87f2880b16040c584051d1a0b6c168820f09063fdc0c98f150292200e80e834f0d634f04401880089073a340a7901d02860d3c2418f148b030fcc204901d069e4c92202c2db05a2083c0438069080a1e640f38291206e09cc4079333268e4dec9e0852f069e40cc80e874108120c1a224c4491b121604a278e0c8b0303ec16d82d1041e021c03484090d6235447a08db5031e16027a0d39326991ac620480fb05b60b44107808700d21ac46da8f410b0351242c04f4188121ac46da808b03a20b44107808700d209dc0c68291056e0ad46b6827300ae4ccc9bd91fd1dfb38e41ad87768d634d340c5882e8b031ac4180444988923bf4168820f27223d047a5858125ca079ca2b931d01f60b440439047218643943fb878f27164c1497552e59dfa083c1688f411e9601b497292f9803a48a2972d39105b60b44107808700d2037c294887126f61fbc999827904e60e2414892e506024be47c052fd8cfa1a927a5c093267a471a7a0c09305b610240a48301238e0a4413993890f66026c021804725763d2a77ec14f081a0b6c168820f02860c041488273101e4e2498687b328e611d678387f71e8111269b882d1041e01a49c888071cf651dc07d82db010e1024180829104e6203c98692f3069205248e3936708ea0e242248efca5cb0b44043806901be14a4996930d25e61fdc1a492e520e94b8e168808700d2037c29492e326fd4b9606f92e507e14b8e1f992e288eb204497e80fb08ea05aa9c8c1c903a23e029bfc2d1041e021c034932d0f7e4d1c9c49482a6e3077c20682db05a24dc40c5934d1cf606bc533814f1e0e3e3c7e180f9042652143e1534d83be103416d82d1041e074407d936707120fc41a4934d25e54dc60ef840d05b60b440a7814326e239ec7e18f0726be1e647c7829127954dc6168820f00d207442028edb0fee4d363e8880386024ccc358c29104e51016036808701161e6406f82910a524d321fdc0a1080a408c6ce8f6d10063a343588ff7039a01a41aa933d1e2a064c47793050fde0fec0fa533d80a248a2992d3c125cf201441a83709007200c7b65113909a0f4a401c6b11fee0d540e682d1041e211c78a8149203a0fdc401484780d223bc3eb92cf27811ac635888471eda053c80e834b035e3c540c581d701ee4c543e892d304264c7480146b18d62211e7468f6d06aa075c24187d582863c52241c2d1041e021c034804301ee4c543e887d724aa1e2496787bd083e096c29484830d5e125481746b185a2083c3cc814f05224074139834b26f1))) (q (ReplayFast.packedGroup 6 0xe240a98279260647dc407841f095a4c349a391e502764cc42e186af092d07be0ef82db1eb63cac476803f1ea601ec25681531eb9028e195804d01da03a4050820f016e02f403480a320fa3c8c84a838b01f200f413c880f26864d1c3c6841f00f64cc423c86af04ee4232051c32b009a03b405b80bd01420064051830903dd0d5e208877683df07bc07c803d06ae386a184c0bd01da028c05b81ef01f200f41ab8fcb0612432c1acd35f00b209d4a0d4309882602dc05d80bd06b2008c02d91b707aa47243a49139014a0c221eac20f00d212ec347807b230e1e7c148930525de1e14180813b2662108406e85c3090d0d6613a941b06b244e48e4438d83661dda1acc0bd015a02bc1488513230e1a3c8db4357841e01a41c58279101e4d0c98693470f1a01ec03e9331083e11e43578fd704ef14ec24a41ef9e8e0e3478340a3841e470c1c58279101e4c3403e8fe0809b0cac05d80a1009a36744038e8d01c63fdc0a7901d0faa0f549e0880524aa3db407b9314809b0cac050801903de028c02682771aa2038c6da94611e82362213bc1490286111a026c0a3100e518402b810d1b1205146da80f11c7203ec16d840926c2372c1b5820f016e02ec05e8069212e4cbc1ab8353009a4d9c1c483f101b6079c71e8359261a4d1c09d93310b86173c35784991c5d01360c58277015e0a4428982731c4a203c02687fb0f1a10943384275856e51d2051c2db041e02ec05e8275014635b49aa8d5101f2039c07193671c7236d41c4840d03be0fc41a4937506b1028e24180a3088f51dc071946e8147120c20682db041e02dc05e806906020a44139880f27121f1c98687b308ea03e43db819100864d34089878d0146111c95d8fd08f6f39ec3fb8eda89070b6c204814f060e471c0dd871514f109d64038d6d04ea3ae4a3080bd017602dc13a8db501e238e407c820f26ce0e2416d806908124d846c48dcb108e01241a483f101b6079c71e8359261a1e3409d841f0b86173c2498e2e86b302f4407827305221d04182427583be10346c49407269907be19580a106b207bc13a84831e961edc6a880e31b691ede0a487b689070d64050832b017a120c02b92288f6f083c05e838b271a09e4408884b1f024ffc7e183f727a509d61ac80a1065602f40a1848283df0d6408680a1041e0cac05e87b7225e1f4c6a88e9f1dca05240f782748fa70064050832b017a0d6408687b70fa6083c05e810d0f6e09dc1488273101e4c3479a820f04e6203c9a38f9a8fa709dc15a82b700ae05246da80f11df91ede3ff87b70fa50d66050820f065602f400c835910162df44038eff01f21f747a5cee501c641f277fcf2301c6398a5bec0a100320cac05e835916fa416470dd18f289e3f2a5bec0a1041e006419580bd06b2053c405ce1b266e35b23dbc14f0907083c805435983161edc241912b06b24d7ca3b4483841e202c1c58279101e4d1c9e0834b22e10d663db818b2256120c1ac47d3841e386c706838b06964de413c4483841e51f4241947700921e6414882732786203c8c787d31f851ede10787b7238e09dc1488273101e4c34405807d16f93ae66b6818d1b692df67c0818d1e0d202e7a3818d20f91ede0a784839c3636241c6c355265d0d663ff8d6c86570d6400c80a1071a120c80a832b1d8a00ec9ee880b0f421eb404d82910f6e41840e48eff07e6299e16d83008f6f0b6c20683008657299c79c832b227e40545be81b703721edc9d493dd21620104a0c914a90170cac89f901503162df4762803b10152df6195913f202a4d7c85887b72751299e80a832b227e00f4405d3dd0f6f1e7c33ad30510150cae20482db202a0cac79c8fa503a203ec5338ec500764f74a09879f06924fe43db8169071219d41f881df20c1299e79c8fa501f60744204836b05b60214034936100ae42c4104803f2752504c3cf87a10f4a0d241ab8353260a4fe43c287f90fea04ec2c2867102d205ac1c483f103ce077c8ae90610c6e07da338c18b015a0a441178231066219c440f432b88120b6c80a803d06563b140c88fa528260d4c5be432b807a4f743d092d3202a03e420482db26c242c4533811106563e945bec03d27ba1e943fa879f27f24c1407c83c103a2504c09d816902d60d241c4838f07e221040ef88b320c248340fb4a678812062c0c6882f20c1236e0c583290221120e1ac80a109060e323dbc18f028a4182241d015228e074c16a93c51f490f2e10493a925b2094a1c6c359014200641c682db1be20f2c24187b7060e1cfc3b447b7a02a0f2c762913f07e6103483081c9031e07d43f9930d10151ce618a833e87970b6c80a840902920c047d28f390522053c0e880fb20c206344038ec502aa456c9b4915d0086079ca0f438d86b2451c00c8df1202a02841e5913f0696120c762873907f642c41c683010f6e1606029814306ce086c599438d80320d640509015228e0f2c89f8ec506960fcc2c09061031e0e323dbd061031e0fdc1c645818406050c1b38f3903222992241c8071be1111607c821287f70d2c16a820904a6201492a83fa879740540a48f39100e3b14021819107960b74180829101361ebc98683fb80fa3e921e5d01502923ce44038ec503220fcc2099061071b1f8c7d24359814200641fd838d06b20f2c746803b27ba1e7c97793c11d720f5480e43cb86b2) (q (ReplayFast.packedGroup 6 0xfc2974c5931e954b963378694a5c7018403c49f5a36e037c04683a6938f4b8c4e3844f13e94b8e228844b13b54b7627784ed1cbd4b1644988d88f671ecc24452a380e2179221bc4370d8e12528fec03b09de02728fcc603099d47de107809b26c64db28f4c1d101f605a28f2c2db07e147263d087ad2151471e14a931726e6026a8e1d2550f4a4f72854c0e1007608142b8818b215146ee025947aa36f023c17080dea35718ac0e147c58972168c3e28076a31f03dc07d8e4e8f8b1f140895187a6ee09028bdc107031145e63c487a0a2e3019c985515fa77a4db28aec29522b7083c9b65159a8020f4a8a9c423084245ea0b3c2cb05e2059c9b6514ba6320bca8a3c5db0a8e1262823c541208d44e60e5930f027d44be18a83bb068144ae0f1839f05c20fc288fc39f24f1446616c8302a1cb0adc05850e38c6202ac0e250e18cda1a4a86cc57d0bd6169a865c8bb1185430e3369338a1630e1484dc123068142663718768a12f164c30f50838202060283ec37906c541d62c685b8a0c31bf43bb5059870e1daa823c433092940e634888c111b111c6382874a88cf119c0118470a06f016c2849035885a11a2814c82d065d408e3ac86aaa03b1b8c35250158c4e16342dd500b862e0e9a801c381068d3fde2c585bc9fcb224c2d24fd78eae1a9c3528061085e11a27e5c58b0b753f0e1d987769f770c541a14f9b919a20527c7c45f0d553e0695193569edb18a426d861c9ebb18ac7a54f5b8bf617827a5c1770c3d3d1e3408036825f04bc2df4f418d0219fc01b4f3985f6037a79ac3af0eed3cae38f80de9e47043c0cd481b90360a6a78ac3970eed3c1e17f84189dff05340df4efd85060e82772c30f07253ae604480831d713b1604480871d193ae62ae84f69d1b19bc3784e7b8afe182271ec06910ca4cac9678e1ba65a003c12a4b7d8116037a467c01f048121de0e480fb0c06002a423c7730eea1472408c6290c45202e21584928d6f233c35b480380b602ba19ec33d00ba091a3ffc427095e1eda3fdc1e126111f7698287aa8fb73eec2578fb08fab064c04d47d3808203ac25d80768f9f010425187b789161ece9ef80768d631ac48bf84b922e51ac625184ad22f119d602780ae8ce30b743a0853f0e5d18e630b92128b030d3498a4537820e0c5c0c0448783ae0d5498a448384860eec121824506320d0223ad1a7069e3f82224c6ff0a6d111e0c0818502121872222c29304164cea212c5c902810fee1fd852f0a6a47921fdd1f90a5a47a21aec741060d0d6e345875c86b318bc3bb432b856a1dda13ac437086a1d72109c08705a621da050c3bb067d013604382d307164d2a00cc01901420cac05e804d202a084c6f880e901da038483091591d8a0d6402b9307035e0d6c13a82b106ae081485881df06b90d6680a83fb06b242c21fdcf39007a022c104835d05b610340ef88ed22a60fec9d7915e87f712bc359807b25b209521aec209228e3e94184c35500fa4b7c1294213809a0cac109906101c6201c762421382860284195804d04263b1480a80bb017a006479c819106120b6c20681df029e44fc3e780f9041211143e193f925de05a49fa82528613013480a82131d8a3ce40c88043065602f405080191f4a451c07c835500fa1f443eb92d3259e04441298329040e0824858814f00a61604120421382860064050832b009a053c89f9015017a3ce410992e92162012419683090316111433a87c2861308243cc8fa505220c243fb4213829e44fc8a3834b1e72084c1ae818b223242c4104844504a64bbc3e1435d829e44fc9af87991f4a42c4148807d041201241968309845e1ff43eb4213829e44fc101935f07f642c2051c515036a02ba026c32b017602f40508019041e013407480ed01c2028c7fb90331d1a084c78a8057260e06bc13a835b05220d5c1398205101e077c0a293471f36408a109c08b007a084c16d840d03be23b4a42902f0f3e01ec25784a3207240a43a485130af1084e8118f6d03df0d5407b93c125be4c52051c32b009a038407480bb017a028400c80a31d3e07bc0a2947683df398c07c81ef1dca077c20682db041e46ac0c5936707120fc41a486b083df083c1c58279101e4c3403e844881470cac02680ed01d202dc05d80bd0142006405181ef04264254a37805704ea0d6c16d840926c23e0482380fb007e438c1844213881a077c0d7820483df028c195804d01d2028410780bd223e083c983829104e6203c9869347278205149ff8f3481470cac02680a10032028c07680e9016e02ec05e81ef1e464254a37803d01f20b6c1078409275e426c184818b26ce0e247c0932f06920fc406d82130f3e1f0c03d8113097612bc2cf9083211a016c2898fe28427083c034930525de1e1409d9331083e170c24286af04250c2616d8409275e426c1ae83091f010d7604584bb095e420c84693a111d90c26107806900f61f6c3cf86af260a1e14a42813b083e036c2e184850427507484641ef81da02ec05e81ef28a218e416d81df017a1034a4280f90f8646ac0c5934d04263f0a0f7c40d05b6077ca4287c30f3e022c9b081ef01f200f403d830906ba062c8d5435d85b6077c04588ed007a03e4206820f269a4d9c0898fd70712167c25183f11fa20d7402d851307ab10c4234430983be103416d820f10063f84997834907e2) (ReplayFast.packedGroup 6 0x10b42704fa581f206440b54f738c2e06227b3c0ad01623ba61d8921c9dbf180c0b64ec183a203ec0a047bf80ce07643df4ebd833e02b275ac43b0eb939fe02f846a9cdb075c0a04a5f834e420a525c75d1477151437a843b09c528be46a86ea945723544584a1f919a209250cc95f045a24c250ac06f04c200b406f48ad862605949494199915a0662509c73b0ecd282e1d58776940b162c3ae49ff8dca1d9a4f9c44f13df19bc34849eb86ee44ba4f3c3df0ef527462c9861d208e179a4c3c1df236d26063b98771038206fc02b80b092f721fc46449798d4e1a94030903492ef19bc81c86ea92eb0c6c08f8344929719bc49dc8c3127323343754921803224843be895c9253375c88184a3220924869fe897092271b943b449098d26227681488ca8f07022c047870d04760b122adc5ff0ed509b67d590f506aa458200cc019127509ae385846c812b0ecc19f4019870e4e241c38095003228941db877d125228ba00cc019012a0e1c3c1893904da4f2495c826b124109b604a838704da4e24490426d803202541c38783127209b49c4826b81a203340468a1f0caa09aa136c3870f06022c017801d1d0a25e4502876913a211d44f58099089611a413644758c52156a136ce771dae0d3c75a4019812a0344048808b005e0074046863500324f24742862104da25e45128921140a18a4234857113d6274404c844b0aae3baa00cc09512720e1c23a8913113a4e243c1876b0122023404780190c0617fc0458e6d0ed200bc00e8979124228ac04c844913d611b438089090a41244e44e8913271225e2489c783011e02341379389124205948029011069e3d9a44ed389143d11d61c3878312720344047889d0c62244c4a5857512ee11d44bd8a35147627bc137855d1f4e43c41a7914088eb03442ba809113ce26044c389750aba132c23a912893cf0244047826f13ce3e9489f834f21dd279e26589f30efa27fa4bbca4b0efa297a4a5c3b7070e24a63b4873f25f5244e44e8771012a024404786fb0e2a18d406889130eae10de21b85e6913b0edc1c387690122022c047808d03861ddc39d889d0892247639086e4922728943be8a2e913b1ddc1c380d1019e1dac39780d10122022c36f87110aee156c2da851e84db0244046862b0c41025e1688870812b02541db83870ed2080c896841c812b0e1c3b585ff070e1e0c2e180d1019a025c32a8939011a025448e8a0f141618dc135c16520423dcc1a7900e812b0e1c49c809704da1da43c1876b0bd2170c06880cd0caa0c4c1f98091011615f444e8095124e28d40b2826b0ef6156c1e089090ee20e44290883d087e3f9204ac637012a1df451d409592120244045802f003a1b8c39d846d0a420252484c0d111cf1cf42bb489d819e022c047808d113a2424473900f21e609bc14a892921fe1c541814909811e3ea414a912d1f71239e047834f22860a54896916a913b3b7c73f834f1d791e0e067802d04bd09b62e180d1019a1954189808d1302244c4bb897b02ca15fc31b90210c0e3dcc1a6929c812f24e41c38091011a4f2404b86210c4618d42bd892f0ed21dac2ad80d10122022c017801d011e15c4234826d123a283c4f389cd0132155c7638eeb04de113450a426d8ab60fcc04a826c8ab70344048808b005e00742ad846d0a3e14943a185768ab70344048808b0e161b8c9ce426d8bd21d8c1898091011e249c4ec826b04da2914959889d11ce19b43398a410892292a136c0d10122022c017801d0dc21b7c2bb846d0a3d09ae4ec890901a202440458081005e0074047808d13e615c4234809908963a247758ec11cee3ba40e8852b0ab6156413588710f05025e1c3876b0bd24f2449c87630626022c017801d011e1dc43148469012e27644c08927141e27cc22580990afa50649d38ec0812f18a49e4802f003a0e1c23480d10ae21da4045877d125e025448e89e71432273404c86e30aae284c2268eea812b252c2e180d101160204017801d011e0234249857108d22514225855720563f4c8a691cf1dd6074407d806704d609b423b847b012e02543c54e85870e4e22736ce871cda0d3c74254198122023c22486fb148219ac228940791ca501644b85a49e3b1c143bb4a15942a11245094f0f9e3a3c3c0c78e5aa8031a4c9ffc8c710514ff61da808b011e0bfc9de53fb861a0cc29facf1b031e394a51cc66f0d2524a651c8928a7cf19bc13786eca7930244046862727914f4e19893cb905a22629e4c58d0c454f1e1c08240a78718d43bd53bf8dc61d9a9dec709058520fe46a883ea777231c34847ff8a621ffa51cc16514714eb6048808d26fd4e9e1378a4aa743109c8bc539f841e1e129cec5770a454e4e1db93918406105a9c5c193031a3a3a751c1911d454e262fe876aa6ff164c3248624a6f30334102537585be087413053738d1e2d9a9b8c21526b60b641808241081a0c541b14b8185b24da25b7c05b01611d365c08b6f089a2d7a2e9c74d0ea2174a112c839071d088e11182250eb94da610a8260a6cf02c41de80aea6c701a41048784a6ab104c180534d81f645c29a5c4e309d218a484b533b811214cc43841db85aa076c996533981ca03bc6a053378cb6198c721532583c60e7c0c0531983be037a987c1e101bd4c2e2a48498a60f0b5c14f9303842e0a1a8f2c1df23c94bae0ef82db081a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3c92e519ba33612ec25191a4a337464c257919aa86f467ca07c4a3232d4dde014801b2889297e06980250036069c52f83ad02694d362d98776a5f71a8c1588244a51b00ec99a809c8273064c09c4ff5a51a3fd40c88e9ca51b064c0c68e8aa24b1ddc0c581b3013a3bca7f4c69f0eed376628c832a9b2b24044384d8386aa0b5489c4a5b8e1e02ac2934a598052006c383870508d5285e06b8029142d294621384ce948f07449a64a3d81a600940c18ee903110f162bf85a5111e4a5c41c8607031a4d3c0fa83c5071d28b65148d5f1a76063c6ae4a29945235040c88d929453064c0c68d3e944f08b434b4139813a04e40894a178e0e1bf42714a1180da020c04489051a9614247064907a2e217ec4834a0d859a1cfc6fb49f9931a382a4edc57d0cda228a4eac07100da382c2538e148f6f005c00387b6934f01c40368d91094e361a4cec07100da36f42538db286e70dcc95c499b8ce6228a1b9c387281e17fc1b9876892330d3c49b49158e0a1a921b9c3731285174e020807708aa21543d045a9a4ba0c0a1b9c5d30dc61b7c1b9810d281e3fa42fe89150b5228342af8a168b53503c2f48fe91232157c2d449159fd212d44d345d386e604347f4899b133a50dca0785fd06e604344cd899d0bd2174c4ed8a51144e245450845d392860dcca0785fd021a266c4ce8029003611b4368894d1fd2155ca0785e9089e16b444a888f118e226c2e989c78cda1a424d4c57d2565174e51489f9281e17a42be92b3089e3fa42a680d701a601b434889f30ba629642549275134b1954715499da81e17a44ea8a0d147a29342fe844f0dc216a65108a430afa4acc94685a89337503c1b9810d0da217a43be89d5141a28f42fe844f144215f42d48895111e231c44d89f32566291c3908a4286e70dcca0785e91fd200a400d894328ae11b436f86e30bfa25642af8a171233293452d8a2d122b15f4959928d21b10dce1f9940f1fd201b448a80ed007a17f40ab8203133626744d2807712321e9441a8372934b3fa406b80d300e201bc014801b095212d489291170caa11b423494530c521a8c7e190a7065a24c24cec03d01da01c4014801b27ba1e9441a837306e20d3ca2a846d123212a425a8fce9233272c0878918933724547f480710052006ca2a846d1286263625484b523252456a078fe901ae034c0368029003624544e585fd02ae080c48c810f131a4bec1d992a7068e1d6c29b899d28aa266c2368e131c12365c32a89c7032220443148d4b0a1a1dda4cec0d701a601bc036801b1bca365432a81911a8a02bc056862926ed266e4cd806d069e0d2c6c787791b052456a078fe900da00a400d85fd02ae269c10189151312382248ac9a71fd201b4014801b122a26246c24915934e26a47f480d701a601b4014801b22c2245432a8e2b13135154236491580de01b4014801b122a0d3c1a68ddb1bb211a4203929e922b24544cf89a5021e155c4c4899d28c718a47e149a99fd201bc0369453134e38246c28ddb069e4584a2a89a50aae157c4ce87071351269e7f4807100de01b424e8e0b1b0e37741a79161133e51544d3545780e2515ca30c4a9096a3d22a2bc07100da29566b5849d1ad126a60368a17135229542278e09069e3612a1bc6e1286d5156a1f8958a8a700a400d869f08d951461be8768a89312a42538e4aa88f1c343bb543f8dc650de4a1855f12d950d69d4879f04a221c2a07d40f0ed54bee1bc92faa85f0dfc3b547cf88421f3a900c07100de01b425284bf1bb93fa6a1b92b8939f3fa42f585f1139d3fa64ea85ed14412286900837f1fd22284a175431921a07cc848542f8ece01bca18942f0e7a44c2a17c767286224dc39e942f1fcd50c606b806f0aee3f9c8988937285f0d543bc91caa3e3035c37185769fd32284038943523e250bca188fe9252a250c23f8964a87b21542295437870e4802a1ad42f12b217bc4a1543180e201b47238d8f0b9638d2a17c8a100e217944a9520191421daa7f4c0710bca035c2bb92011fd247b425685cb139d50b606b8571253e50ae06b85770e0e15c2a14c01b004e1c2c3878248a1c70ef48715427875a1dda90ec3bb24390d7606a835ca8430f6c1d58418a83f18ac3bb5419a7964d5a811c70d0476408c19f52fb80de4a4e18a8364934f113c4d348a18bd217fc2fe940f0ed222843bd929325f5503e1c392b893771e044dd53cf8e1a1ab294ec07100de3f3633d86ce9143035c038802900361da44508fcd0aee467c94e846d222a254c23f8942a53b01b47078071233e4a748cb4fcd8ed21b843718029003611b40388953128625344b2895f08fe113c8c948a18ed21b4406b8fcd0aee1b8437188a0a74f006c013824707720912450c94312ca228423f89529143254c4a6895f0afa113c95984c510da228297dc93707be4ae2451c75f11464aca95cc9590f0224f294ec4a31285445636f89649f9b01bc3bc8367126e01bc7e6834d069e44527e6c06f1f3a0d2c7e6529380de45ac89991b1069e3fa28b5c0d711cd4586037914387be0d9a89fc0d7005213fc30984e0a1ff1e9443184a9279d43ce1668e3ca1e30b3412547878f0e0952877c7570eb6089a81cc28f05120c74814c3af07454086210849f09114046a078888a01f14ac27684cf08a6401642b88749fcb493c24a4fb98a9212527d4c5091f4f) (q (ReplayFast.packedGroup 6 0x14246b64a3180da358c6ad81d900c628c43e04f3f8cbe38ee0a98d5e881f08cc19e8071081e38ec7aa807100da35ac26087651eb13cce10482529e0b1cfc3a14e3b846635960a6833c94bf034c01281890762060a207c33d06e608cc03880d70ae2053427e8f530a6617fc036807101ae15c40a68d6b0a263984070803b010600a400d846d0eca4a7403680711ad601bc7998f0502a60dfc7908965126e0944a2a423386e601c4014801b081e08cca4f8e3b08d213f46b28f3f1e9e297c3bb4f4f80e2467431a901b0c42180c4ab4f03913220b419a4d65846638ec207806d06e63c0c6b2806d0052006c23484fd1c1a144c27580d70aee3d3c8b58e149e9f109c0368d8103b201bc6eb853501a6018c01286b311ee217c43984cf0c02180c6cb8a5f03061d1c0ce8df7267243ca781c3730a6a08cc014801b1c7611a427e80d700de018c2578f03235a3f1c887808903b2173c2bb87411eae45b2781c2330052006c71d91f108d938ee19e837300e216d479f8f030bf650c2119c33d00e201b411985b51c23359479f84a91e8508ce036833d06e601bc03182330a6a38447a18e0f1f8a442425781d90b9e46cc9bb8147218a41dc01f80e927ba1e7c42e9305027e23ac0068015286a1242708c3730466103c036833d095235940a38dad0cbe01b46c085cf03b214d4a40877714be365c07d813b1acf1f64518c84f0c8908ce19e837300e23cfc8cf814720e6197c03680711c1608cc839440f867a0dcc038802900361dc42d984690a1e18a42828a3d1ace103c79f919f233a406c30181471462197c8394d6780da1dc4014801b0b6611a43148a3d0a0a143c7078d651c1a365c30181471462197c6d6440f8ee200a400d833d0b6611a43148a3d0a0a18c4287877506e618d40388025095212bc7a18fc5234e407c8d981350b9e180c9bb833f14361d6c2f3433d81ae0cf42078d671c2238ec7a2c50f0ae138ee038806d1c76382c25c91929c7712b424f8e089c23359c207833d00e201b47a28e1123424d7425191989acf103c19e80d700da15c43188d6702b20e1c91e4d67867a103c06b85710c6218b4012801b070a04d22d4c0e91acd103e19e83730c6a4a8c03891af1ec2051420793370b5247ac84889cf8cbe25622d4c071139e12e425f91cf1fb216dc2e48a00881f18d40a292a300da103c4e784ad094a171c24f8a010b6e389a207c635254652d4a56433d86e6103c2d491af1ec20cf471d8f4f028a52b27a7ce3b0c6a4a8c03684a50b8e28840a294b89c7701c40368635254638c47198d870cae52a219ed1af0c6a4a8c0388f4f067a12fc71d8fd8867b01c49469201004e47ac8bf8fdb096a14bc16691d1067a4e0c0a290910cbe242c9314f4f8c6a4a8ca5b45a9881e0dcc2d4916b1e9d3d5e07582cd10e245c43cf800527b93d3e31a92a31e9e3d5c25794311fd93d5e31a92a31e9e035c2b8807100de018c8bf8fdb224647cc07581d9059a13f428991e71de64cec01d879f27b93d3e4a985ef12b138ee2e489528b530dcc31a92a300e201b42d48e0b1eae38422d4c5a9081e0dcc31a92a31c7605147a78f578b8e254a7a7c07100da526271dc0d70ae201c4037806d00c6380c7198d8d1bc614d40ec916b1c9212843598e2909fa144c71d8d5511ee03948794d71895612dc71145a986e618d4951807100da35aca188d5a881f0354038806d081e3d847a78d6b1ae212ac24f8d730b5235a27a7c40f1ec203547ab84a3095e12b47b28f4f0b531d249d7949f0b513d5e7b080d500e201b479f8f5709863d640ac8413275d3d8603894751ec23d5c25f8f549ec312b42548f60a8eb01c403694751ad5103e1b98635254601b4a4694b3235e05142079337295a171c2528a212973196c6db440f8c6a4a8c20794b7895a52d62548fe72863173c4a9440f881e0354038830112a624f44ac83bd0bde50c2a59c0d729631d042bb54999b0e36cc2e4865b1441523606b948d235e1d1c2bb51af80e25264a5884ad095246baa58d1a1097e467aa46d48d06e547ce8f991d1098647528f9c4b9097647caa57c4a3095e12b48f0548d80e21ddc0a2942b070e1d0c52c8745291a4a3499b548da91a529e25694a6a91b01c403688f1291a52b631a92a300da36e47208d8d2957197c2e78a20a66f18d4951807100da36cc71993371b0e52a62e48a20a94f12a42579202a94b083c12554a3a7fe1a5aa50c2d12661527e06b851114b215caa4ec0eb00e201bc8538eb7007e526e14c933511c15266038806d1c1638442528e0ea92f366ca4ac3af03015236038806d290b38dc24f8e2ca907127c6fe535d8052006c28785b708d11d0e06a83068a03035c3a185010ae508ce014801b08da1a34074807100de009425484c11f82469488281cb26ee430401f820927521e843d287f90fea08cc0fb832926b95206014801b08da1c2c234547fa0ee12a4839547da10212a4842547b9c2a12847045479877a25f2a3bc35523794806038806f224648048905383a1ba12fc86d528da51a12fc26091f2a51b47ac26191ee9acf063c9464d6380da01bc6b080d505aa0b346b393831ac551d66b884a51add51ce431932b24aa4cb4006813aa8e31284713546f8cf61a9aa36c6b312c951a63ab85e2a8cf02142c4546585aa4f1219ec6a30679515603181cb2601514e3168fcaa88b) (ReplayFast.packedGroup 6 0x68411980e9007a01c403784291d6e357e99a891a88530cf406b857109d6068411980e9007a01c49ee879f0f424fe43d6891b1abe3b9c27e84289abf01c46af83890732382e9a78e8a9abf03540698071004a009c14383bd030224ae7fa890c8b0b1dd403887910aa642e2214c0e9007a01c403193dd0f3e1e8498292ef0f5a246c73c8ef71dde3b0c07b88eb11de130c16889b126620d4c99d85850852228a19ec0d70aee50ac2b881a1046603a401e85130a060cf49ee87a50fea24ac0fa4a198afa228a495c3f3007a03a49ee879f0a26140c19e810d01aa01c4037801b004e357c480890d21c60eec1d881ab125609041438e0b143243b414990a6943301c450c92f12001286650c86e30d59382e038806f21f23ec48b990b901ee454c9b14d5f81aa0ad41804a1b834208cc074803d276a1fca3c8c01b004e0cec120455381aa2034180433d8316006c056818d01d200f4069807100de018c01282ab05720ebc0c0902f2002404c81390091ed6108c9d480f713621e820d0c06d00e2361c1198e0b067a06846d981cb01ee04ec98687f30fae208c92a87d10f2238c40788a0703ee062c0c985531a9d281e32f83728aa703c403680711b0e072c07b813b0fae208c92a806f1bba018c00d80ad0522286c6f78a070546157c2a98dfd12160b343de4a1b81e201b40388d87039603dc09d930d0fe61f44999806f1bba034c012808705a2083c8b8936d0aa20e240fb8181031a366a3c8c06d00e236cc06b8571285615dc39887911436010c0258d4f0a26388a50dc4eb0f5a01b40388d8701ee01bc6ee80631236353c2898e230a06281c7178def084626c2503c01b015a0a44037807100da37741518dfd059a03bc179491b8326246a500c01b055202b23c8c4eb25a61eb403680711b0e36cc07b806f1bba043406a80630036009c0c590e30c6226b46a785130a06388c717804b084604444d880890f220ca46f78209050e0a246e483b104921e6c97e49b1810e083c3c449ad8086246e071809c834301c403681a102a638ca0d0c0d30342246c1c38204923701b42f492b48343246c2cf8029003601c403685a31c4611a427594810be2361c07b810d01aa062c31889ad1a9e010c4d881a11b36070c0e883bd02761f443d6809d01ca3d4a4d8c06d00e2353c0868db3038a038c6af41a183421dda4d6c029003611a4318948100de01c40368ddd1b0e40dc28980ab1c5e38c4044852b065637f416680f322e2072c0e88db31d7a366a48dc06d00e217a408680d3004a28047ac8d4f1236366c0c1819f02b1246e0368071021a28047ac8d4f0bd2006c7af80af015a1c3c48d8f63135a286c0b28f35136126b63879453140e059479a89ac9ec701c403685150a3238c42588e229237247ca29891a9ebf01b40388d8701ee074409d87d125a63d646a785e9021a062c089804b0092388c6e48f5f02b13d863178fca9ebf0aeca0d4f5980da01c46c380f71eb2366c0e894911e7d3d66021806d00e2361c07b806f1bba03540698025030606240c581130f861f1c98287af090e04ec70c80bb03960e7c04d8db31bde0a4414a8f53a6aa37f2500c5e900e240545008f4f8bca3d2631a83729e7f010c0c881129e131f1c3ef4d6581a600940d083970301357e03680711b0e072c07b806f1bba035406980631abe07dc3f987f1261a4bb447784870692386420183f107120e5c9a78d9a9abf01c403681931a9e034c038806d004a006c0c5818d292e02b2108c1930421273e00d80270676461a3cbc04301c604e219ec06d00e208cc705879712b201c40368d87067a38cc1b985ff070e0dfc1c286350c6e253406a80d31262255c087877b285a3574486479780da01c47188e0b1b0e0cf471981531b66158e4e78372867b17241b9423380e201b419e82330ac6359479f8f0900da1e5c8b5806d0942357a79fcd650ac608cc038806d1c1635a68b5947a9acb158c119807100da35947058e09093a383a6b2c2330ac635946b44f3d9b6236dc24e8db29e6f01c40368f371c4638c42598e369e6f35b4716849d1c893c2e3a292349e1305346b54d63859a358a71dc06d1b0a35ce24e8d8a9adb129ca384d6980da515c6b74d6385a237a26afc14d1ae51e5e0a68d688ac7358c6af84bb0ac608cc19e80710f2e01c40a6916b1eb1358e6af84b50ac60cf4038919f029a3d52474c35511d10b0616093dc9ac30a6404f4d5f8ac608cc19e8071232605347a44d5d87620fc26adc67b0d4923de16685888ac712a411980710ac650dc3cbd16b2335158e19e8233094612a4257814d1e9a45ac7a8440f8c82213c3ec4233867a00a400d856308d216d4207823306e6035c03685fb02a615c43cb8d5b1abe52ac6b74797895250c4784456384660cf40a6856300da103c1b987970b9e356c78484af22d63c2a3cbc56306e6103c119833d0f2e12bc3b288f686570354406832b060128c6351824491ef1e5c29a80d700de018c7b18f371e1613f42bb81d91ebe02243a08f571e791e5e03684eb0a6a034c0378063004a35bc6ad8d610a1e13f42898d6d084e45ac6b986b311ee217c43984cf0c02180c6ae8a5f0306054c0e2456386e6103c29a8233067a01b425484a71ab635cc2e78f3f00da3d3c6b18d5b03b213ac03185630f2e03c471d47978f2e15a22b1c56314613d3e04180891a76))) (q (ReplayFast.packedGroup 6 0x28c6075803d00e2006c0138fdb097e130c7ec93dd1fbe1e843d387ad1046296473c8e0b09d6027c148829914623e32705c07100de3e6416680d70052006c2b9846b0e621a8c17982991f19296606b801b01464e542899366928f054c065490b8532026a214c0711f1a432407b84868583032c0d0823300e20b040a9842885830ceca1582c1081601c403781530d6203ac49584b91f9e445c48591b4925703ac038806f1fb6448c8df890b859a4f8a160c33b007a01c403781530d6203ac4859123262e1e843d6807101ae15c491e84eb05824492485c0eb007a01c406b806f0972445c98b87a10f5a15c491e84eb0582062c3bb809d03663b9a19dc33b082603540388f0b2856110c482c905096a12ec8f74905a39e13048ea444381aa00a400d8a59060a1c3c386846a867701c406b833b0886054c3c8c571251916161578790888703549c24429885212fc25c91ce8853474425a91ea8677104c06a80d305821ddc9aa83bd04090b060698631040907ee946851323e5032e0d0823300e2032c83981fb20d20cec160807101ae251c2b889590aae423a160c2c1056e01c419585150a32110a160c07101aa006c05680b10c620b04849832b0e8a0c0a19dc0711efe03dc0379057007a018c014801b1d3a020c070833b08521ebc04d809d052213ac2c29045275208243d0878925a6110408990810c77167c234458581aa006c0138eb6885301c474e80e10851110e84084b5211d0cee0388e9d01c23dfc0379057007a062c7fa833b20f610060eb9464867700940698181071203540388409264a417c9c7806f00e2415c10782d101c24fcc9b641fb846601c40658f7f01ee01bc82b81a101a6009498b82cd0f3e4d24982848720f607ec0c5833b1d3a3fd4992818120be0e248ae433b84660684065807103f6062c0379057262e1e9c41182cd01d6006c056829128450b0626084bb211e144c84041fb80e23dfc07b810d00de415c98b879f260a121c83d87a10ff24b4c3d680eb007a018c08981110b3e0ca40fd908f058242042258443013a26c474e905f26fa41149b18089120a140c84642c180e200a400d846909d6144c04e8e9c83f701bc038905701d60354014801b004e153425a84c128fa424c9bb846908da4114275868d041202741188e9d05220a4c28c80ad20be0a1c88f83b1037d032e11981a100e201bc074833b0b0a032c16081cb1f323f647d88a07262e1e943fa840103f50b060d0823300e201bc16091211fb245f498b82cd120218ea160c1a1046603a401e8a07058123fe2cf81128197158c06547e3940e242a03ac1cb00e9032e3f1858506760684119807100de467c8908fd901ee032c1f9840928ee4daa065c10d00e23f6407b80e9007a0354014801b06020c1c871873f23de12ec8e793dd08d21e842cf80ca8fc7161419d81a1046603a4086807100de01b447f8157125624348908fd920623af48f483891c160fcc20487e32379382e0388fd900de448401e80d501a6018c761879f0c764c1416a8e0b11dd3b0e0388fd900de448407480d501a64ea486d830105624c1c1488ef122aa026c9c6931b23793af60e580e927f24eaa495c1a10466243401280d303020e2447f807100de448449582d505a246f49929154925701c47ec806f224203a401e80d50036009c31d93a921b624ac75bd3c7060124ae14882b1053e3bc48fb91548c77072c07b80e900c61e7c3d2930510e21fd447581f70c760dca2c2c33b034208cc07480d300e201bc012801b0316064c0c6858522423f647789031039602b40c08291071224ac9af82a321b645549d4820905a2457a495c02501a606041c480711fb201bc890917d14364c5c9e2879f237a4d24992915b22a91616119818b034212d4260892b097e064c03885851db23bdc3b28ef29d1716cc2344d5f8c52148a2c2c585003602bc056870f01a6009494f8182943701c401282cd05aa0b448b79325226d24ae0c6818b01d201c4037806300363fd4804901b1ed6409c05781cb0a32142428d902f065602242959017262e0b3497f458586761614488490d940e24922c2c585034208cc2b180e9007a0354069807100de44847ec90310396063403a890d28260fcc1d8834906aa0fc48de458580e225f42c285631de12446119810d00da055a2c2c233032625f44958773034200f40698071004a286c5038d5f03020ebc1cc89110b0a45526afc06f00e2448406a802707620ef41db828722aa357c180917c9c174e6c8de4d5f832603a401e91c69437072c07482c0925708cc0388fc11fb239e4503892a92fb034c012801b03565254056492b8ee603540388027032624941d883bd050e25f47d18585852a0a5c2c2433b80e20cec0e581cd039e3f243bc8fdc867708cc06b80d300e200942b8942b06760cf43bb86310c52060c4954429807a4ed219ec0d7285615c428a87768677035c2b884eb0aee068411980e9007a0354069807100de018c00d8027067a286c21487491abe3e648828eb721f2064c48d949d03ea1ebc19d83f307f24c34120911111de0ebc9cd4d5f8e921cc4074803d01aa034c038806327ba1e7c3d087a7260a4fe43d68823123639e476788ef11f60b3417b83491dc60fcc1f883970712382a214c33d01ae15c427581a1046603a401e8071085212ec6af8ef688530cf406b857109d6) (q (ReplayFast.packedGroup 6 0x9c3518e0b08d609143e384eb05221ebc470498980de416c01e89892092382c15d87c906561e9498b906c931301bc82d803d00c60824214851b0a120cac84a906d0112109c8bc9316928f082404180e127521e7c98292ef26c604ec23c80c504a924ae11980cb03421d1425784a9094600f40a980f700e201bc031802900362444a3e905b213e16cc208937708d23a848248505010603849d4820927424252488c0cb046603dc48882c106e52446074803d2385240e2ce875c91ff064c0c68e909143173c6b382c08e8b032c0d0874506e618d42e792a3070e26ea3a2c3730c6a173c9518a2088bf01c47a741a1819608cc036801b004e06846c080f708be46bc707849d0a5a2754704837303b2173c4508df70e8a010c0248d4b25f637123a2c90309d623fc03681a10466360407b845f235e383c065852d093a38241b981d90b9e22846fb87450fa24b4c3d6891113aa01bc6eb80d500c624aca4093771b8a08243c484271c1a141428483571a96039c04f917105222834182492b80da360407b806f1bae034c2cf81130316081420685fb06ce381c1aa89a2920701b40d082331b0203dc22f91af1c1e032c296849d1c120dcc0ec85cf114237dc3a287d125a624444ea8029003611a4235859f0b661a7c35183571b8a0124089818b247923fe3a287d125a6068403680cb08be383c24e8e090466360407b8083000628446a584eb0f2122860368d8100de375c014801b059a03cc8b8890714221f2e27584688e8b068403680cb0466360407b806f1bae121c70382c10ef2384a22fc0cb00da117c0d08d6888bf08cc03681a11b0203dc0378dd70196035c031838d1a96010c22184eb09fa143c7068531084e15dc1268dad0e8a1f44243845f1c0e07446cb8d650f36385438d946c8e8b020c037806d1bae0354031802710e61eb43c489b109a208246f586e71b8a0a24148829f013e03946fb445f834201b41198d810196153407b813b0b96173c450424d8086020c07b81cb1236038c3d787ab261a1e34438824d2629110e06b8570871b035c22141a18196035c03884a9095e0684070838d233646cc77084438a2615c21c6c1a101d203ac07080cb0952128c1c6916922c63b3452c9064871b035c0b181a101d2038406584a900e2006c8d794371dba51fc208838d0e8a1ddc15a945c871b01c406584a9286e06840708edd01d20e34a3f44298052006c23580b10f221a3414887cb0ffa08c2208c02900361464745438d81aa006c18383030406104415b80af0a321dda0d0c233007a06849ee433ba93e035c06a8749275e15cc181850f24b9068606584af095208cc01e80d701aa01c40378063004e1e7c3d088510f5a06848cd910f1f8e46cc07b857109d613f428991ad1dc214c421384d1013e26c43738291051245120d0c7a1034224448b5838d0466032c2548fc501ee46bc96987ad007a034c0148025003610a4234846b0f22167c2d9869f1dba044c79f818b067510a6069802509d6141c28285091dba02740c58191067748f419d901e871b08cc06584a91f8a03dc0379109235e1e84969879f007a018c014801b234e02242139363136243148a093770d46167c2d9846b022604540c58329140250a429142c183b207ee2e7813a8343032c25184a922d6465a065c071034207ec065898d233645ac8cf40cb834208cc03881fb019600f406b80d3004a0b048d284c1233e527c2b884eb0a1e144c76c80e127ba1e843d6809d0316064491e901b0677282c0c042c1834207ec03882331f8245ac8cf80ed00de44140318f492346076429782c122ca0b3498b8d950f3d0b060fd81a1046601c47e080f701960b048b5919f01da3d248d181d90a5e0cec06a80d3081a110c102818b071a4c541a483f107624d34014801b13110e360d081fb00e208cc01e8fc122d6467c07680f70fa2495496987a502264ea42cf937721810cee0388fc100de44140318367231a0b541aa89030f250b0611981fb00da04340ae41fb8196068411980d700e20cec160894703f645fc25f84c322fa46042b8807114b23b3c07080d709d6143c1c687a1275239e485c438d81c201c47d880f700de43e401e80250f5a4b4c04e809f1c16062c0c890b9202e0a5c50d913707964c941aa916e83f7251c16080cb0466068401e80710052006c0758a3101ee10a40fd8a5924020b3498b879f0f421e9c97792d30ff2208c70593830412095435787910a32146c22f846d0d1a08c4148838d0159117e3c8801b0b3e117c089818b015a0a4477d82f28f2300a400d80af08d2062c47f41fb80e2035c0fd8790885328c407b80d701a601c40378429251a357449584c3224e4c5c3cf87a1260a1eb424391c1081642a2495c0d701a601c4037912312564c5c20591c89d6f13f49128e9da02a11a26aecef709863bca214ca3101ee03ac01e80711aba480498b879f0f424c143d692d30ff2382c9c184291de212fc7794429841200a400d8429053213ac118868d08d5357606b8d5d0ae139e635193a72729357628784fd09d603dc075803d00e2035406993dd0f3e1e8498287ad25a6382ca4e82cd090e10a47718eab1cf2102c1e5923b040a0d246ae879a885301c4013809d013e06446b08291052a10a4800911f215d39e603880631dea3bbc0ec933a9c17006c01393770d46091c2cf83290229) (ReplayFast.packedGroup 6 0x8cc07b80cb021a035c037806d0052006c12782a108d21384271859f0b6617ec23b8de11b6e072c2808e01072a0b340778d53016202bc1de81bf0c32390c29a85cf120d1406150801b001600a423580d709c61d1423485fb08ee1bfc2d9824f055e068403685010656354a23bc0cb08ee24444f445018036002c01482a101ae138c3a284690bf6167c270824f055e06840a980cb046601b41ca863f08ef155c2ac8a21149a11fc3898a42872b010c30080f71b6e072c0c981130f864c149fc82c102d6390c30c8d9e85431d14005824f055e06840a9823301ee032c037806d00c613ac28285070a120e5440682a10a0218fc6f08db70396064c07189ad049b1ebc3d6930d0f2204ec0648477049918fe1198043055e1d140d0815301ce1d944ce81cb140e0842280c2af019601b46a984a71e0a3562150c80d01aa01b404380831a8e1ddc1508300872b002c2848745049e0abc0d0815300da0e540418d530fc635021cac00b0a1214142758745049e0abc0d08153019608cc08680d300da00941ca8db71b563504296899d01e614040ec81d11b76364c30c8a5f038a060a280c04300da01bc6d382cd01ee018c3c892f525a60a647058da4872b002c28484eb0e8a093c15781a102a608cc07b80cb01a601bc0368063004a072c1ca8d531a8a352429680f1140e0b3449588e10b9e07dc6ab818b145210a630c8182872b072c157823301ee032c037806d00c6010c0c980e3135a08443d68a070f2237841668e00849f13f4221400b855e1d140d08153046603dc06580d700de01b4031863f08521404005824f039615c42758503072a376c6fd8d4d059a03bc0c989ad0f5a1e421cac0d70ae2140c2758f4900961084037806d00c60e542e7847b1aae09346f24395839603dc037806d02761f443d6891b1a8a35246ab82cd0a6a24aa127c06d1b621284036916b1b79002e0658745055e10a4280863f0342054c11980f700de01b4031800b072a14c4213824f1bb636c46fd8e17059a072c07793e0849f03dc037806d00c6012c1278da71b5636bc16681d7090e0d543c987d126724b4c3c489b1041236a443b8da4849f012c07b806f00da018c0e5824f1bf23754243835505aa1f443c992d30f1226c407182091bd235246e18877a6fa236c500424f8942012c037806d049e1d946f3424f81de072c07b80d700c60b3499687930f1a093c2bb871b12c90e560368e25094245ac71f400b81961d1415784290a0218fc0d08153046603dc06a806f00da018c013800b1b6a377c7128dff0396108402580ef059a1e4497687ad0f1226c41048df11b960e5488f82871b3a0e240c691e8872b0a4415487d51aa10cf61ca9268801706840658745055e10a4280863f02a608cc07b80d501a601b4031801b0a62109c19e87750806251c4be936709d6002c025887707e20d244e789890fa223bc9798d92931301bc036806310e61e2426886e71312268c107820b1b7d268e037806d1ba608246e0498981aa009c155828890ef1dcc00d83af1ecd002e29880f701ae034c037806d1bb636c46fd8d99039603bc166818d001645c443b86010b8626924a3c7750ee6035c29285709257072c0779170923f0904355433d819606843a282af0852054c11980d700da0cf42b8942b0a4a18c43148a3d145217f41b985cf123d24462e783728a031404488833c8a0324440428089010601b46a68d3f1aa2128489f8d590a021dda488c0850106021c06a80d300da009401389111a7e351c1cc8287077a0602488c085011201b400d897d26ce140c6ce47918fa21e449bd4429855e1d1421481a091c31fcc3f7930d10e21e4623d813a8c7f0abc0d08745296610a63b28f368677035c0b142af8e8a06840a980cb094612bc2148911055e0e348b5908a855f244421480cb095e128c119803d0e8a06840a980f700de0abc82e90551d2a238422180e1207613ac19d949b209d0abe4888429019612bc2518233007a1d140d0815301ee035c31f82af02c6422a157c4af02a60354031949f0886143c40693af1d4a03844a3904b0e861d1c15785528c7f244421487450342054c06582330c7e1e4407080eb1d2d1e4622184fd09d6054c06b892b0f221cc42bb492b895e00f407b80631d2e41bc4a388e1207d1e46257803d01ee4c5c166879f0f421e9c969882305e61e447528e9f1c16022421393631d251e4614880f7262e1e7c98284870f424b4c3d684af007a018c0128027128e027414a818b03221e447058ffd20fe447c8314791a08640f49928fee8c7f244406584a304661d140d0815301ee419c98b879f260a0b0424390890ef241e2214c0cb046600f43a281a102a624ac4c480e90c7e10a49ee84a9094601bc88d803d01ee035c069879f0f424c1442892d3058223ac3c891330b8611dc23d84eb0a1219548948601099d10a64d1876501d212bc25484a3007a03dc03191df21d24f74104879f0f4210a4982850911d647ec23b80890f11268e03189a3094612a4257876523be0aec8c582b10aa5268e0e580e901ee4c5c166879f26864c1497788eb08fe11ec70d463f895212bc31f87651e0118fe074803d27ba064c0e580e90c7d251e04189469313128c25484af007a03dc038806f00c651f482d909f13123a8404180e111c241244a3c209128e4ea423b917891c3038401e80290036)))) (q (q (ReplayFast.packedGroup 6 0x45342518df28537206c37e86ef0dfe295c4998815010602240438703130a08b414d890b1031241e1718288851b1394271803508723d2c146481b92661bbc4b7881b121a241c40d49498cc207da4a3c7730ee224b60bb861f0eb60e9a486c90d1029206e40a80890106021c40d492b810a021c772481b94ba206c3828a53045a0a6c40c887f09f211344ef49258a96244617180de920f1c14041808712c224b44838961045a24b2486c08901061c343848a571d8a2374485c87f09f211344f1481b94ba1c244c146ef92661bbc3be881a91ff08b414d481b902a0224041808714921c0c37f897f147e08b414d881910fe13e422689d68ddf0224043881b0ddd237e10a825e9037205446e887f1d72256a40ac8150e16252240ac81513ee1c1c52b877d147d20560418087102a23fc48587070e0229744c28ec5045a206c46f490b91fe020c04389fd12e61bf411689fb120f0a6c7cd8ec491ff1c2438789fc902b2054496870f129123de18e8360902b020c043822d053620544668ec50efa27c43808a4891e30b6413248618062007c123400390c2000c00887b291df0e8c1d483af24f9238610a82628f6f1edc12b48db8eb21b3a46bc67d0dfe1a9a43bc75b06c9204e210848c901b0a4c40947e38a8a0b8c37c872e8f0f1edc3c347db8b2619242ef47d58c92425a3c9c05d02691e4622892e48f1723fc7518ffa8e8b12a448245898b1223c2343c3a7053e49aa31fc5891c8a235c7244589a94e4a322b1c451089e2d72195c03b0655154e0848f728a0303240638253099f4b7c09f447984120b5412944778b1a187a22fc1e52105110e3ae843108231a1c01b43c58856488a1ccc42309da133a1c6c6c11f710cee10e927686570384a2142af8d860992119c3b9204506861c287688273298453a822d14c5032e10a826680c70b3c07987372465012602d80ac8017032c005804900c612b425484af1fce45ac7f6406380da363422f89530b8e0dca024c06d00160684065804900c604e40a98d768273035c014801b095212bc09c8571055e3fac234846b0b663fa209cc4a3095208cc09c81530a1e3df2119c4af01ae08cc2bb81530f363e12119c4a90273054c7c140638092002c0d080cb04660cac01e84a3095212bc1e2838d00c60e64a15877680c713ac03780630ee218a451e81390a1e13fc7cb8fd51cee3da47e8833b010614c447b8fae827318b4275806f055e3e747f58e7d1ede14149bb8083123603e47f081391f210e361e2838d08221454157438d894612bc06b84430aee0e343cd8fd48887505415743c5895e12a406b857107331d947f5432b83d2012400580cb0466043406b806d0052006c1958d3d03260e642b882af1b1611a448685b303890e66119800b00da0cac69e81930086020c0378d7b03d20124065810d01aa018c01384eb12361eac9fc8851072a24346c5942b0eee143c31484ff1b0a28f46c48421094235d429884d11b2203e40e4858902d21b9c19d8d6307120a3a1cac63103890cae036800b0092032c19585631b150cae03680d70aee15c41c685151b0a1e6c2508d908093002c065806d009210fc25184a11c7645ac6c840498342054c036800b019608cc06b80d500de018c01384431af635dc1cc8d850092362c2b8838d09d613f469e8d890086064c298842712361eac9fc8851099e134430086e714be35d407c81c90b1205a41688389051e35f2024c06d001601bc6bd81a1019608cc29689a7140e03c41ca8d79009208241958d7f059a11dc69e897d078a35d41de818d124911de503823303260a64a3c890c86571dd43b9806d0656154c69e83bd03262492221c1530eea1dcc01e84a9095e110c1578feb072a3e447c180e927521e7c3d087ad08ee3ed419585531cfa0a443ea4477a5de01bc7ce8209059a095423c84771cfa25f47b7808501f24d8a23bc1931215110e257803d01ae01bc2bb857102a61cc42758443071a11dc7bb8f851cde0cec1ca80e11ef23dd414c82cd2296358223bc38d01ae15c427584af007a01c403780e922d63a047cf891b0f5e4d0c9d493171f2616143ed4443a2d63f521e2c39900da018c00d897d016202b46ba8509036603e46c48d77084e07243c5439981aa01b40138087010602146be8d3d1aea0aac1cc8286872b1a8c9d342af9c76128c2548fd285431274721424f833e02ba126c57f0b490846021821082731eac2139362801709343a2800b0342054c15782330196093c09c87651339093611980cb03421d14157800b049e158c09cc15300de01b4031802900360a8409c8de11b6e093427585ff08d104e6150843f02a6110c27594b30086020c2f480f700de01b403183951b4e37546ef81cb0326038c48d8531084e04e43d787ab0f621f1c986878d27f2214443887f502220b0418884cf05960f121cac09300da018c1268dab1b6a4ce41668531084e0e540ec8372872b018c12680430126020c07b806d004a1e4c3c883550f5a26c46d7809d1b52062c9928a28849b010c04180f70396038c126891a8543054c07b80d701a601bc036806305420e342218d511a82351427580890a62109c0e594b31a9203bc166892b0f22170c2e788731aae133c30086548543054c07b806f00da38e46f08db70a62109c0e5891102761f6443384910d661d94722424f80160abc3a281a102a6) (q (ReplayFast.packedGroup 6 0x13245318aa10cde1bac46c8827118221e4540822d1ac24b9243cc781156a2a2c43c8a82954324b46b3871b15d62a843398761061a1bac46c877b0eee2edc4684ab5845a297e5428a9e866b0a746b48d670e360bec2648ab5021e0cd456d8a5f179e32fc615822d061a0ccc41488c721c21b5463c4a5f821e359c38d86290f021dec3bb83970c3e15ec52f822d189a2834414882b118e225c2d585a7089e17a43b386d121c233d256dccbb0f0234ca56cc5e90ecd297e5f28bbd0cda1d84186881f14190cd608786291ace1c6c3bd8777072e187c3ea857b14be2b6433786eb11b2209c44983350b5608b42278bc095b332e461486730ec20c344fec9fd0dd5297e0878d670f02297c33786eb11b2209c4498335141a16ac116844f1769297e087871b14be283441488d50dd619cc6984a5f988a314461986730bda297c3754ad78ce62b3e186876111012ad66b48aad96162aae3c08b1495271ab435384631e8d272e00589ca95230c341974a8f85ba1d2a543c75924d524ee2fe876692730dfc84c492d87621dda19ac33506660dac3a9876b0ed217a436885a71a221a4a43dc6e10ed121e636a89f28d2b1b8427bc37f0ed10a7617d84c90e36359c6b4887b10f21a5414e8a8715b62b6454d8aad15ae2a44116867312710a7617d8d6910f21a546b3871b099224b449d8bdb19fa34646208d17192e08b404c866d150a20a4463881710fa1a4c14e84f70da2363249dcd69169a359c264893b0f022f641168a2f105230fc542c30d06da0cba524c30d06da08b4197493b8f02343a496c2fb1ad221e434a8a4890f3247c6bb469585f621ec6b48d670e3621e4496893b159e2a345778aa515da2ae4228822d0cda0c341b6889d0d2924ee43d8d6909922a1455a8a81155619bc49d4a858992359c43d8781151e19bc5428a89127708b449d8790951f21ec5724a858cde2a1454c822d12730c341b68d89065d24b643d8d69151e1e04549487b8c5624b438e828c90f335a438d82fb099221e449c887b19122f3c65d8cbf08a208b404c866d177713e44bd869490f713246b3810f0f0234cc682845117c2026427c887b189a209c5064bb78af62eea49cc2fb10f2043c6b48d671aba132449c8bb7178611445178829112a16b42d585e90ea615f43ed8333045a2f1a5e1c66f18422f0c186822d1b120cca5dbcd671aba13246048451145e20a444a85ad0b5617a43a9857d0fb60cc4199836d045a2eda517c66f145d30263c0866f09922f5c116854509c610e421d875d0dd60c2c46c882706652eee1cb861e9273132417d8d671ad221e438d8bb3197219cc37588d911ba209c43f893897671e045ce4939821e24e45d9809909f2112c5dd8c7498070dac3b44bbb941a30ca5d9cbbb141a2f2a49ccc3b141a321243ccd690e36132443c8c091766306460d8451013219b427c887b11821a4436a8c0290f31324608866f1b4e11446d4809909f224e443c4da9975e1e045d84da797de1e046034c1197f21e04608492d8c560ec44964da58afa169a6cac4391d6935ee11684511af5364e3b486e119dd247e01a8023123d3636175854d0e9534e64168332923f10ec216891e8c1f016405742fb875e02444e78d390c1e0bec3bb8613074e1d641918d8d0e3a138c01480de9b1b036c2718023085a02bc162901d048d3626517882885f7037417d84e30586008c0574d81912e16b26bdc79112f613e2307c9cf075e183a6bbc54509c535b633d86dd0d4d35a61ed877a949714e4271460f8ef61ddc1cd860f1495359e1f3877a9acb11449384d5d886615042714d398c563cd24e7c9cf1a7235743bd4d61956a113c5544d5d87d602442a2944c9ab70ed47834d598c5a13f429c85b90b1e16342744d5789d214e42934d51885a3542097c62d08c204ba6a9c8d9118227ba6a8c5ff0b7135165b2878116912ff60878bfc9a830b5c1474d3f8046091a69cc0291a7107f60fe80de9a7b10fc36889ee9a73035c2744d11912e23225ffc54505c60a3c01a84e897fb483494c90d894bf4b142d34a5d8dbe356a52dcb5b06da2cd252cc201250918fe2cb875c8b13162431f4a578afe39ec94c85a494a71e046884a4997e21e046054a439a261e0464b4a3f842e1aaa51ec44f24e528c6518877f0f02305a518cbf714531df45ff4a21981a1e045f94a1b94361e043bf8d38943732d43be8cc294232ff43c08c14941b0db49fd4a0788c6280611e86aa93fb234446c49fb83ba037a4fbc067227127c6943833493d73c0c2d649e983e6065a4f1c5f10bd631ba4efc22313af0b8c14749d583ba08124e7c6291e6926ee01280de8427074c109404d83a60132108c0e3042126c607690fe88eb4f2423a49ad8846403a0edc06903b5269e07481f683df075c0f7430985aa0c224d2c2cd281523be3ac88ee8e8b15343a249a381f23cfa4cec4af1ad92626a5791f2930b075476f442583b210924c1c0e7282d25fe16d93188b03075c2c047e181ce1f82138c2d304e123f607888fc91f703bc47d48f3807623ca1ccc52b07310abe16c82ae88530794214497d8776426a48dc043123525ce3188a5a92df0b749c24961870e156a486c3bb2161242e31592e89037078410248198756499a2a9c1e50aa50cf6170833c8f070ee43c14815824627aa31cc1e50c711bde37b927c8dfb0b7c90c46efa2aa) (ReplayFast.packedGroup 6 0x20a4415887d112e13ec93985591a49308e639877f19d92fc63b38dbb0ed12f3e3399406950f0ec45438ab797fa05dc6614a87956e4aac55287810efa2bac2d783b117e2326463e8c97184636d438286e3061a323c3b38c6d0aae2a1c2fe8c8c950f132c2c18763241a2a1c458843f1da12ade1d88cc119163c7455b8bfd07b62ed46b4808d0c6a19441b98d88956f4aac64586e30ece1c146608aa50f022bac2d78b590bfa3f5c5e785e9156e1d643538c218d4a01841204ab78f021d74335867b19fa15fc5f78e1518fe31ac6108c870c6e2ada70ac7811b022d225f7cbed1b022fba67ecc2519562fd464d8cfd061a382e3af8d618afa501a645ccc115d60ec46458cc39d0a2ed2645c7810efa330c6458e0b195d33069558aa50f021df457585af076205dc3158db517fa1f546618c8b185a3294518830d0bd615f43b18c7b08963584a0384c90ce6188c660875b0dbe372a705cd8118f50a363158177051a1882703c0db0ae137e61c187689be316543ae497d870225f26f5c53909c93796969885e9bbf4a5c3034dd58bd617c47428cde9ba715742ab8cda8ea3132c90b87510dd5372e6518a3f24d6008401a84690d5136ee0a98efe954b0f9c5524bfd87b62ff26dac62b07623c726d7c54309c528461d383a305c228426d5c44b24e536a627186229b130ec46c44a87950e1a940b0866b2522485a6d3c67b0d5135461d88d509adb1c146b64d8d8e0a1ab26c4c16f1b1113e627c82970de136260d192829b0315fc2658d618be2112c2ab85a509ea355e43e88949aa3328c9358a3f0d5600843b88d269a6715fc3034d278162070a68cc57f242d284650882891a2f008401a846899fb31c42258c80921719244854cbf88b61aaa651c7590d0228fa64ac08b012203449ce4c89a406428432f9206988b30ac1d04c3b811a00b451f4bb59ad2152c32a80cd17691a7616b83028b5f28ec232845d076218bc78e87770d3e1a743b385af0eba16d45e783251836493c6228c3a98a30e8c1d2808f18553126046808f0749311606a929d0e5d31062a5923e98770ec4615803702e628fa615c323064a00da60dc08d0116070a113c681044d2ff61d2808f17f930661ed84169827355c2924bb583ca2ed2608c36d16a53026627877f184d2ff61ed928b05c60e925fdc54b0ca92f9e06e86548def0e8437b875c97cb044c96a81f697b710b42714bcf86461a043ae4a3b8c5e28ea5e1c6df0ed116be2d78766950f1a9454386ac977b162c2fc85b88d9f1b3c5dbc54909252ed606c81e725152bae3858ee895cb49341204aa5863a0ec41d0833b154928ee2ff8a3a95b70c741f383a295af0c741f383a0888700dc191844289cf10b42734ac1913e22ba55cd1dd23da128c7214a3b824a1702413c7091e690a7614e88271476230255bc30d114528ee316854509d210e46a84827853a1634313861f14761c1c4134aa586fe23da54fc22d15fd294e02b80ac94870cec1d04a3f874e0e8c170828891bb08b457e48b38c4e16342dc9015085a39fa413cf150ef5177e382867b0dba1a9214ec827053a35a4521429d9ad2209c14e871b0a8a13a493284c90bbe22cc5298c94916719cc37588dd11662dfc3c08c8f241a3232510c31d0eb9284651f8288904f209c6b4829d24ca132438e84e909ca177c3838ee91422288465a8cad19462ff455c4a218f022e8248fc91f13dd28362be89cf889e27cc48fd4051191209e14e8827123e273c54f491f8e0a247a460c71d09c9209e6b3871b053a49942648a9f0e0e273c6b4871d1dd213a421c843b0eba0c2c2ef8a21154a19bc37588d9104e23045068a5f065e1a4c55ac36b0da21da252fc22d15ed28363c08a0d0272297a506c10f141a2cb2552caa5155f1e045aa4aa5989234c46938d1f0ec619cc2bf89fc94431c6c51045df8872177a510c4c9155628845fb8bf917f62f9c5fa857d241a19bc3b0929095430fac06f49cf8e0e273a54fc29d152f15142724a95835a0b122efc5fd0bbd28fe3408a3e951b17c422785a4951704341994a1780c211b248fc91f0a8a13a24a3c5cf1cd10a363b889470a8a0a3214ec29d072e285c04885451e5528ee3bd871d09c628ec21c861f15070e743ae49cb84d23a324dcd3d30b59267e6c088c8918b0dac19846bb80424d6a1a9c6e105f70e1c3b4429d853a0e5c6b482fb0e3e135404883531372037a1a9c29d06a60bec1cb871f1ace135404886bb118924b63b089fc918b02444cf80de8d770db44e580de872f0fac3bd4353961e0bee14e8629125a0bec1a98b1b0d7629e21a9c6290eee21e44968d691ace1c6c2648353072e1aec5578ab715062a5a1cbc6290eee24b46b3871b118a1b8c3bd8767072e17a430f857b0eae1a9421f87810b4a2a7c5738ad7111d2a0e3398761061a15f44fe48c58c521aee08787770dc61dec3b48767072e0dac2f4861f0eae1a9c3528229087e27aa1a9c6290eee21e46b48d670e3613245418bfb17ce2fcc5f686730ec215f423f85ed0dd6236444f88c511a2175c1a986ba950718a43bb871b09921e04371877b0ece0e5c2f4861f0af61d5c352843f0b4a225446a86eb0ce6304a43cc7d5066b0e5c3bd42fb853a18a44968d691ace1c6c17d833510f22a545468aed15722bbc552822d0cda2a1441488c70d261b5456048798c5224b46b48d670e36))) (q (ReplayFast.packedGroup 6 0x1df465e87b9190a32ec64f81451952132c4e286730e3632e20a2c781025e0a3464f889d051a1e0409783b10efa32f43dc8c93028a272c6544145851a04bc3c08c9307621df465e87b9190a05dc3158145123e31d4049844b24e6355c27d44f99952272c64941c38b061752097c4f912164aac0978659051a2a9454b92a503862f8465a87111a25070e57f92a50f3a16bc40f822d08ce21fc45888cb105a20a40e148b18f22342243fc9c1188d207e952879d181e302c233881f10531144265824321a11e765eb8a4919f6301c11688290f3a231c97245af8cde2f246418bf71922309c653822d08a20c343c88909119217a444b824c89f304bc27c92ab0cb22a942d78be1196a341460a8c4d19d608b42268a851052231c51386d10de317fc3b345af825e2a9495586590cde21fc45885af17622f7c5ee8bb9061a132c3b1858313f916be32c812f25562a94337887f116213e431789bf188e2fa461884cb045a11349728bbb1186232c04988cd0b5e20b4378816104d22a2a4dfc659255626fc27c49c1981e305c1168a8527fe4b924dfc66f103e2c5418685ff121122c65eb8a4919fe30e46808bd9180d21fe44e84f8903f08b458a44f9a55604bc32c8aa509f22f8465a8d131a161c466828c15189a34ac228822d150a20a441588c7112e289c651824c89f30ec438892ab051a19640978aa5152e19bc61f824308ce2dcc57f879d0cde207c2f487670da227bc46188c9119a21fc45884cb09f24342458cd1b0bda338240fc79d0cde2e4c45884cb061643441168c0c8e2304bc14683b102ee18ac3bb8bf10e761c423cec4510f3917562ea86068f3b113c664412f8cb20ec43188b1f14362a9460492ab146227043bf8be3045a2a1441488c725ca04bc9528d15089e308a097c3b10c622c7c9558a310cb227043bf8be3045a293c5528c09143619bc4df8c8d103e1e740978d1493830ec43188b1f0cb22a9460492ab14620c3450d866f179208b448485fd076218c458f92ab146219645e4822d13822a9460489bf143632743ce8c91025e32da484c7670ed61b441b589088f3b0c34337857d0ec61d54441882d118e0cbc55a8a388cb30ec432c862f0eee0a343ce87110bfe284a4e2c7630b06322a4e1c53d0ca92276317858d18f91e7632c862f0f021df41d88b1f1386286c4e28aa50cde30b495592a5146232941868763025e32bc2c18883118e2932097c62f02ee163451f8623025e2baa32cd2ab17a22b0455b8781051a2a945f785fd0ece1dac368836b16b21e0444e857f0ea231ac22884cb09ea27bc32c879d118522766408c2517ea23743c8830d11392fbe54b878116b21e043378bf308ce2fbc1218a5f1696114426590d097e71e046408c2519362fd4228830d0bd61d8c6b04bd195822adc3c083b102ee18ac48592ab028a2fc404986d116b21e044f18bd10af615f43118bf318fe2f1c2648d7a97a31e043a884f518d52b063c08b4c956f1e043be83b10c622c7c5e88c9914362a9461692ab146208b41868ab7194a17f43b5836b0ece0cbc3688ac0956f1df41d88631163e1e045528c2d14620c3455b8caf0afe286c33785eb0ec6501c2278c7a9a1732d45f08c15045a2a946268a851056225c682890b1a46344c228927319d53426972844d19a529266038c83149230e20e1c1c31815290e18e8a4311ed305e680844d19c1207e6278d2d182e3494116830d0b061d8c40f8a84996f19bc6138ca7193a32dc5fb8c730b061d8c116830d0db2341e44088c3147133f63bd8aa10ca930fe6858c0b1a1230fc0e18bd98b061d8c186881e83872f646488a49187d05160e181c1028a33060a3876a981b303c5f48c0d181630042c187630bda113ca034ca38da22b62437c86f1191325e2fc8fca99174a449064c8786f221ea545c3b1074e070c1858a8a98fb04942ff85ba987719bc3764aeb89ae30aa55bc631076205dc26a8a3f0eb62adc4088f5d074a024431a864f07d20dcc06f4ac1a7fe28e255bc323120d2a862a5877a947f18c426a83b1187628fc1d383a3004e0b8455044d58c9a135431045d595821752548c5430ca928ae51586ea950f01c4a354a57806a1672526c5ff147634f43b34a11845a2a424e5cc8518ea360465d491f990a155c63a48b1899611441268a57112a058446a89cb074d1d462f889ce8d2f09d4a0e45afa52e23343a845a59a221a5a27ac451123d0a362d78a8716fe0ec455b8a8715d616bc14692ab09ea1b8c3b385e9149a05845b98b9316ca112c52b84cb174113d61468a8715d6286c63e8c871846112c26585a502c2346427a88b08b4b2a1c955828d18fa2bac6438c231436132c225857f0af22a5c2d783b11946293436f8c8b24e616ac2d2810d0bd23234508875b06460c9464b87710bc63304661c02307193306a2c8fe508561aaa64bc7771a4e070c34f804f23ae12fc7124a118762284434f8d50991b32743bf8d249917225427ac87d09ea15645d14a4d8762328c3b387691b962fc40a9814d06461dc40dd86a700b209024dfca4d0efe26fa643cd070efe320a63ecca706631dfc696428d954a2a1c57583b102ee18ac3ea87771e3a0a34604864d255628c41868bf10d3e308c63e8b73190e1dac0a38c110661321e1b58145066131f631581770762349c6a880230eb636a2198c44b037e070408680930662) (q (ReplayFast.packedGroup 6 0x401422a4f73809e02c27adc58b1eb53dc6938857d251d3dbe1bf815c9ed31c0c14183a507421d6408384290df53a1e7b48e8703223fc23f1c73f0fc516fe31785be9ed7023c17193509ed3064c7434f6785aa09627b2c259264e204a7b1c0e100ed3d7e550872e9ebb14ec24c4f599a121dea7abc62d0b813a6e22686909d133a240c8818d1d353a2674481931fe53a6674c8e609ea7488c793c02324513c667338f19031e3c9a789cf11031e3c7a74ccf21031e3c4a743ce99031a3a1a7a7c05315c93d2e01f80769e9308841304d7f9f6e35fc2568fb09e8f00ec04d4f3f81f604ea79bc3df00313cd62a186191f4d111e0f1839f088d3c562a18fa69e17087436182609e0f088c93c42f1a74a0bc26bacd751ee212b47b54bdb8a722f6a781c01f1e050e4618983909e0b07940c0416784160a4c0b34f03806611aa780c03500660c9c2184eff83964f6498a4efd810e0b2c14992ca808b063c022809c9df73bec882835523193bee1a7834d22213bde42d87b49deb1c343524ef181e24612777c67b0dbe1a9a776c21d05be097a771c54108665072770c24327da0c541ba83b300ba0d0271ece3d0916004400b824a9dbf12948b34ed3885a36ba768c70925ed3b3e17382649d93043c9fd4ec58a56159a761c5f90ecd0dde1bb831507be0d8a75fc7570c3e188c21d8dae9d7b150c2704eb98eb617821eec20107ba106a752c3b31d493ad62cb85e29d5f0dd49584ea586ea1ce2751c06118513a7e94d86069d2f077404693109d2307740c04e8d80ca4b1a745c08f01160af44974c9d807a03e40c680e902d6327403b4e8183b217246134e798a6a408273bc52d0b964082737c06d2351269e29884270911257e07c81c902d5253632d81cf134d1f1601e87c49287074409d493d880e1dda49bc1d9291524c6210849f0b46114a448c5390a0602bc01184e088ef189c23b463d92a624c41b9863506d61dac2ff8769129a39bc4a1877b06e625648b588910c7a24dc1b6893c912301c4037943f222a24dc23f8fd9069e448231ec029003611b431e844f12bd18f631e807100de01b452488910b9e197c88b8e232102269420691729cdf0dac8b092b8912301c40368a490b9e473a434c89110d138fe9ab93cb21b138ee1e093c29c7303ac03b49e990561fac4f44e1b82ca4dba70ac0e903ea4d1403b4e018946477a2f3c5930c92179a6efd1050b9e44326e5c30f110136ee1d78efc9b6b1b345e84dad848e09146d4c3b91b130c541bb8340936314b44d849a5869e26921fdc63507f504161dd810489ab18a426a4c7d8c5e31f2503c70f140d2ffe37c8bfe9b0b1c2c7c741758c5605d2646c70d191930b61d68c2c9b07189c83a4d8180d250d26bdc0691b05086e14f821a8f1f02143c7452180ce51ca28fc5210ee2147a6b0c1cb184d355e25a804100ed354e40287a527ba001c12a47b3936212a492a88eb002a00143d94d5180a64ab269ec2f901bd34b6174877a9a4f043c9ab4d2587721dda68cc05f08d1242e171890b074a041c0c14d139a121dec20b8d11882a342e16e930e9a130f8c1f080de98330eac60c4d07858e0b1417c828e9a0b016c02f81ba9a033684812900d28ca3dc267fc08b012214925f9c9891c522fcc7244cb99816178265bc5330c062942654c67f08ba1a9264fc75906c5327697687a0992714e42b84c8d8d0208d43534c8b83be06ea11fc03702e6314208ec23f02393216351843c943f287c37643a7811a023c1d34c81a26a42b414c8ebe9853024461443a383ce0e8a63fcc7f22763b4c14b90ba98ff31fc14982991d9131fe7578295216505d60ba8a96850f0b5c1434c4d84de0e3a61fc0610d4930e606c83009307011c4c14c218eb208646104c2d862e0d020c4c1e30311233e01888ce985310b401b4c2781ee04ea611c2ff058d0fee29983fa983f0b841474c178872138251fc75b0eb228fa50cc673143104761dd811c982b0d94607c363181b0b941304c0b8a8e1252604c5cf148d301e7009177094645f25fad47f1b592fce2508e3297e336bc311417182e2187a08ed22117be04741a04bef88563f925f4c42b17bd2f8e8fa944924092f861879406835706ac3bb4bdf86320c6c01b4bdd863e0c8401b4bd98a7a15c25ebcbc90e95002e005894297a30b9c1304bc98a7e15c25ddc0691ead2ee64c3836692eb25d41a28319006d2ed609883469763052c0dd410582460d1a001c06b0005040e08181050eb92bae3818776956f0c3c1868c1e956b07845be4aa58eca465a54bc59b0c3d2a2e16e8306949f2e4c3be8b9a87b34d243f743d787ae0f62526d4a3065d29267e98d8509523f3a521c299065528fe21e8c2a946310ac24b46eb8cde1baa50dcdc51f16429485b90bf11d241024fec57d1711272e77690d4938b1d8c4df49c18706105a4dfc66f045a0c34683491f9f7e1d947ea490b87d20b8c1d0468585fa1072208c75d0d0a1042458c035048922761f38a4290ff1c1c29348298e3a3caa40fd2971a651e7642887aa8e23354c61d4659861a17563b194068b5f1c7432a41458e0e3ba2097c12f1d0a051227cd3cb0b550a366ef882482ef1d8c18688e4828b04bc1d88bfd02ee2ed2097c12f028a0a345ce4145851a04bc1d8877d0f0232f43dc814512164a9427c4145851a04bc552878118524aac5fc830d0762) (ReplayFast.packedGroup 6 0x39a41aa918f084a1f5c42692cf1e66394c0a78e5b21fe44cc72c50ff853e08041804425884a43fa8b2c1d700ce0d54007932d267e4d1c009825a801f003400791fea2c71b3473048018b9e44e2117c06d1002201499987f924aa04fc09d834f06aa001407d918f1cba023498e81e3236e394c06f8e5705b608bc72c5161802a005c09d92df04a92196431886524aa4b3c09d801304a9457e03680dea2bb4fc447e515b839a0b3c4385155895e122c9ef93d6a2a7021c169932ca29b0b341688e5927a2395a8a5d24b1cc5451613a9222a27f4b649eb5137a25244da89dc1cb1c9944e63bc8e68a26f153426492bb0a3e4b745ae4f0b85920b2c1668e571e163952894c49d215944460aa8e5b07fa07e2866c1d91c993b062e78e4c9cdf0a4c72b49478a9e251a280c5011caa39bc86680bd018a032409f92550f4a4ea48888d3a9cdf218c43392550f523b0484d813d027e393c72880050176075c0ec808d27ba39747348d3b05ca44a47378e6b222a3992866c5011caa433469d80eb095a4ea43cf9305027a04fc00a80c70911433688880c70a6a04fc73487d705ce43344268e5d22670fd41e95111a04242b2280c2cd069e08247998501100a2024977925510ce1e7c760909b027a04fc7278e51002a001405d81d703b2023424493dd1cba39a48888d3b05d239bc7324485a25239540a892bb1cce397c24282cd226644d698e8e52a2670d3c1048f330a0220244339020a2530bac036847305ce1b0c9ba826104ca4da40a88e57005a0c7c72982bd1cce053c1498e4d0b962bec2f2854f06c5449672685cb21fd447e0768076a22b018c87f4485829e396a031cdc1222201b4296806b224a00442138e63222a151488f86b3090a395417380df038e07840ef8e691cba195c0318e59225217de3ec88ab0bed447e888852d223e123a892d1110a5a4454244911f8b96393288acdc1222201b4296886310ca4cac92a92cf111244948948e59222a447a894c06d029e0b74685897f1cb6037c7348e5d03ba39348c7834d126d449643188a92222152c73485c70cae17da88fc0f30e6e15aa88ac6571cd2078406f82c905c60b9c72b8e55041e1acc12a51118952129469d90ff82a2399a35dc6bb245143ce9798e4e867b0e6c19e87270d0d434604394a497b713f45ed50cd8a6214b47318e65012239ba864c61924c942ee9eb8d3aa1674f1472650b19dda395a856d2bb1cbd42ae3bc8e5ca1533c9c913422f84160a4c117936d1f033e0493049818e0e2602787cf0f1c5212a48ed4f0f893a128c7204e879d0e3c3a82ec5d90eb93e2613893591d8139d61d7905c9ce339c414b82931ce939c673882951f1105c63158170a14f0e2c13c50a18a9236d436680352839426e0e5908d8b9604fa844c52d0cc612942b5507f835e41e283dc433244541e602b8134a0eb5104444507380be04d2762c4ed1d8941be04590270589404607684bf202215aa2b3d3650acd419e2e18bb6a0cb45c42909063802a122282ed25f03c60e8282ac1e50c1a0612610cc210485413e28a8bd8a097041c0c04a5f9616297c5aa504986fe0d9a0b4c0fb0f5e1eac3d8930d27f21fd497993b302d14116254849d1c59410e282860b1e2940fe72184af23d9306e0988c1a97fb0eac5fe4c1b877618bc60d503d811602348d5426b811a024431486212792022c017801d2476357c135851e9e330244047808d074a0ea43ba875b0c451e2e3c58f188937022c047849aa04f007401682469457022c04794328c0b132c51586049feb026427d4fef8116023c9de49058da212bc4824f1b8116023c7fa82c29e1b4fd47864e939d263fbc0c88f1a9feb022c00e808f005a1c3412382bc9b8337044aec9410f02257274cc0d1019a4f242fc86549b831b44a288e991241351e6e0808b003a023c01682bd1a8e091a74cc3db2019370e3bc8620992b1c2c64a4d499fea3a626a3c08b011e1c348134d439a8e370c6a182931a91370e14a82971b85409e1d782c2a04b033c066801907e11a3e729868f1cbd408e3b381550ed1405e0c781f6a02716d4236500f9fd64036047808d2011402e047808d282140261d583a49bd320e49304dc1811e02341d6900a9a8f351c6e082991bd12a4e3858a9284ef411c13b8522a00b00d40198326a0031c2c3524ffd8e121dda7fdc0330b322044782861c84ff0ebc7fd827f18893fee01b817f18a13fce04780910891280638684651401361634082351b093fc640381569fdb197c0e781f89fd74ff400c4fe981ee076409d4fe7842a36d27f0c619247d3f761048256953f2a7c5ce4fdb81d201da7ebc85d11493f560308247006a11b27e8d3df134d3f3e28185390ae53f1e96886909f83334c0878abe9f7f21744294fb78a26200a7d8c1d7184d355e0768d569263012c4984393861e09bc1c94faf86f242627d3c1e11ad134461ed8aa10ef60eac6888c189f470ef41ac4f9f8bb6492a21cc4390c2a13a27cec3db08293e6e6e684ad21b53e5e18c833e9a17152c6854f938ca61dea1d1c1e507453e46262886904993e3ea0d851b0e1a2dba7c5c0651f153e3607580ef01e636da7c5c06700d6361a7c2c0ed01d241b20e0c7710ee60702178c2f127513dfe82590ab1f26374447490cc9efb0f744144f798c4e1dda5f2c0f703962f927bbc7710eea0b0a7bac42309a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cd60018e5500d2071c98080851c9e078c39a417d8866000c72a86db01b60364823924b0d5e1edc72f8041097601dc3cf92ef2942395c37c92652696164c0be822384460a3a35dc0bf0db639a42998e630d7612ec72f87b789fa381a35dc0bf0db639a429a8e610d764f5236dc0031caa071c0f386da8e6b42cc72e473386aa397235dd2ef260a03240018e550d761abc12a8259002639341aa8e5d03be079c7288e6911d614cc2e1914a8d774c1405f80031caa071c35d86db9cba519472646bb83be078c0f38e511c9a463c73488eb0a66170c7718e628d5303bc07584ab9ca2018c69d41fb838e078c0f38e4d231e07ec734443981d64ea21b7d3dd00f603b425d84af1cca397c9178e60843f077410f435f83c6087e8798e4c80070dbc0109229043e000c726421f86de39440ef8e5d03ba393c10f821d1cae0ea41c5820116821e0459b40039a7603a41b78215043a394c72b803f27ba1e7c3d3930510460d7c72e8003101a10e21afc1c703c60d7c8c7813a891b07943bd436f81b209843618db51cc212ac73580d904be0d24726848d0b9e39a40f381e503c239747278e5125e6000c3eb836f10461aa472c448d81b2097c7268e6b0692098435781c7027e1f6492a88670f4a1aec69d84af00f6002424646bb81b2097c735806306de05547288e5907ba396c1fe92bb1692128472f44ab81b209843618e6b1b6a398412f83490d5e071c73384ab1c9a172c09f87d924aa219c3d2848d1026002472f807b257634ea21cce6b08723962354c73511f5123e2e7848e8873036c06c873f0d8644b4183872f26ea0ed47d942f1810a4c82001c2f11a7603a472e81c701b60364032800306924b04729803f1d9e097c77693dd0d5e1b341038e570f3e4d0c1108e6105a6454c9a487ff0a6a398c734843903ca1b9c8538e4e800734ec07481c70006394c01f941327ba393c3cf81e5260a39a409f85c30b9e428473040039a7603a472e8fe71cc212bc00193d71cd21e7c0f2930521e50bc669d8e5d038e036472c82cf05e20d2435442f19a7639741fc82cf01d2237c729803f05e20a441498e57043a485490782891cc21abc37c87ff1cc51aa607483f9281a0f4a001c0e9038e036425785cf0a6a000c3d982cf05a6399472c8e570e820a7c181465d8692097a280c0ed1d190d7e016802706be1b344a38e6086bf170c01a84971002398209bc34900e601ac29680ed0cba1e7c9a1885d25de04dc72686a91caa0d7c9ba8e5d0a02395a354c4af0d661eda32ec4a901da4f5a09bc52d1a7603b435784a900d6238c24780110012005403b879f260a1aa472685cf0cba39a409b88710ef2397424382d321623952354c3491c9a19762e593151cce072c0a98e508a03075c8a9436f85b209849148e6b00a601546d3836e879f1c6c183436f80aa397c029868f16ce12848b142df8a5a00fc260911f0f522234076854b1cd21ccc32e42af81da3fb20fac0631ca203c403681f50d5e1acc73591371cc6151404882e90a9e037c73481e30b9e393c042932f148e395c16687e31cb107d610480631ca2072c0368257100a495409f93150b9e463c734808d0a9d066e1578e6500d6018c72881cb0a5a03c42428e55069a0fdc1e0850110c61aa43eb930d109a20dc3f9915306de07d472b821d05be066c0b080850f7a0b3c72c935b17a240e435786c30df239ac73184a7084e122a0cdc19b0fce20e477283ce8d53018c72881cb00d604fc98a85cf001a463c73487bd011a079416793ef1cb114060318e5101e2072c3fa866703f112161a6820905aa094c402934724aa4cb41e6c00d26290abe1a680631ca20fdc0e582af1caa082416a915904a50abe856834d00c639441fb83c104520dac21f82af1f76327c1e684851cb2106c28086ab0e1a1bfc57b833b1cdd14061148a5f057a1b0c9ba448585b24ebc3a49119076a105a1e6c43f045239ac35484a126e50abe1b580630d76106c5904063829e0abc73584851cc2054473384ab06e243fc72e8e5b00c639341a68b2280c70abc73581511cce396c2428e6100c6399495d8e5f06e243fc72e8dc100da0d241e68e531c9a075c2e5908d0a021f6472c886705b239e43fd8e68879b0d242428e61055e39ac0a88e672576397c1b890ff1cba014c10a8dad1c9a1a340eb908d0fae22e41e686af17a112161b893e91b690f3625b86da86e339542428e5912de39842a48f331cae083c16682af1cd63704036814f1c9a396c1a783cd04a6037c40282e9106a39741fa837092df0abc73581511cce0b3435984ab2576397c0a78e4d1cb6172c1a78f64890b054472a8e6700da0abc7358dc11a1639a416e8e4d0b92121418383010e820a4473291151cc21524799897f22be395c72e81dd041e0d547c48e4e890b104c3b742af998639848998e5d090a39644b782dd0e7e396c0a883071cce0fcc1578e5505aa0d2c72681d7211a444c3eb42afa55e0aba661ccc3245112168928484a26744948998e59090b1214726513385d210349c050ffa4520084172826121fe1b0c73550ff85ca008413080551cbe014c36890ff0d1e369c73084a116cd43fe03681df1b820b94a35442584ea12521e6c2cb038e07840ef81dd1cd239747278e4d07ea0e2c1a6918f079a212498684249e671524036808f130e0b8c72e80df05aa071c0f081dd1c9a) (q (ReplayFast.packedGroup 6 0x2140078e4f1caa041c19d46418d524f5a2fbc03105b217da09ece4d01ea170c09e45f78d9a09822b6c0310cb9094e3ef9347041e0d5412945518986399a267c5491cc112ae27484e30c52187a242c02b004a11e600184358a52037a1e9c6f50eb90f36012802b000607ec06f853f1cc90cee365875c83eb0f340a040c181820b2407a803103ea14fc2a4854b0a8a39947308e691cc60cec133834906e239342e78937079b495c4d34371895244a469d433b8e5607d616480250056000c06f40c58d921d72061d02906760ea2060c00300560b244dd8e550a8a398c2a48e61084e152c734802506e239941688e57059a396416a8e5d0192031406180c1059203d4018872705120a3c14f8389073e394c72782090c0626143ef87e50f1a213c01f86431a76197c0fa4371800614fc8a6436f85ba20a406f830706bf152c4f3430983ae393203fc54900060b748af801d00fd0bc616e9350855f202497788670f3e122c004807a84af0fcc0fd840d1ca2073c97082ae809b000c357804d1caa0b642a58a14809b1abc29681fb00d6000c2a582dd0e5e1de43738e5d045e4f4406f8e57011a083c0268e4e845f0b5472681d706aa1d0c1f983d31092212c98683cd0f79066e16e915e82fb05f439f8e5882fb018c728913b226a018c72891371cc601b42a180910a5a07ec035800301be153c1718e5d1cae0fe477e41638a421222009cf271816004c01cc6cd1ca9004e0318e510a8e124c72681cb0b86302c35790ab06aa133c7b34003838e000c72a80391cca058c73081fb02fa066c69d80631ca2004c73481e703ca393472e8e4f231e0b541aa8085264215442958eff1cc60bc4219904724961c4c32592488027393401c8e650a5e066c69d80631ca207ec0b18e610006395406d822f03c6397416a835500261abc24c90470b86398c04489f6845f066c69d817d007239941178e5b02aa399c95d84b11cbd08be0018e55033634ec98e8e530412393c01c8e6500c6394432f852f02c639840e380db069e1fdc3eb87d9259e213c12b86af0932411c2e18e630c0619020cdc17d007239940b18e6101b612d42608e5f21f639aa0bec0391cca05f42958e630a5e39a40b18e6103363e7c733419b8006395401c8e6502fa14bc73481e71cba39341aa81e11ca207948c781631cc214ac731843303f6198c2438eff0fb20bc444687310ada13ac6ae92310e26192c24b417d807239940e3819b1ca20c2472e81e303ce39348c78e690cbe05f473385c90bee04ea0bec0391cca07ec0be822f1a760c2472e8e4d03c6393c0018e5502aa396c1a787f70fae4b3c98e8fdd1ca50c2601c8e6503f605f40098e4c85e303641f983f9060e3962009c0031caa01a401c8e6503f60bc40e382d5265a4d1c1aa825b00264c82178c0391cca07ec0b18e610006395406d8089010a03047318e4f0866078c7268e5d22ca09462e18492845f066c72880391cca07ec0e386db1cd2197c9eb87a50f521fd4446915c843f1dfc47e419b807239940fd80031caa071c0ee81df033639320fdc0ed01e212aa0fac0631ca105f6357817d1a76018c72881631cc200e473280031caa036c24a8499208e10ac21a85c31cc6147c04492dd1c9a35ec72e81e303ce393c3128e690c06331a0bec6af02c6398406d817d092a10ac0fa8e5e82fb000c72a82d504a239740be835e83eb010439a416382c639320edc49d20d5058e01c8e650a5a000c72a81c703b6394407881630b9e39a40f381e503373974727918f05aa0d5417841638336397401c8e6503b6394429680f10f6634ec0b18e670006395498e81551ca6396c1a781f4833700e473281db1ca214b407887b31a76058c733931d1ca6066c0aa8e5a83b700e4732852d000639541b881dd03c2077c69d8e4f1cd2397407685cf11f1058e01c8e650a5a000c72a85cb02c639441b881dd03be34ec7278e5d01da23e20b1c0391cca071c078866302c61f64986888d0fe64fc48444039807239643a081da82c7000c72a909b03f61cca01cc0031caa0b340b18e6b007234ec0e380db257648a498e8e5f0d1e008c729820903b636345b384a11cc2488c91385c31c9a1abc117825483b7036c2bb4163807234ec0318e51000639540b18e59059a03bc0ed416381b6058a0edc0031caa11e473481db043e02140068e4f03c6393472e830906aa0dba23cce4d03ca393c0f38e5d000639541aa807d06df4b7c1b741db8a6a076c730436f9cba000c72a80391a764c7423c8e52843f000c72a8069038e1ef492a8e4d043e39a40f381e51cba01f4727421f807234ec98e8e5300c639440018e5500d2071c184918f03c63974242821f1af50c2601c8d3b000639540e3931502760d3c10fc5c91cb6055473341db8a66398c219838c807300e473580db11cd00e60018e55007203a472881dd03be39347278e5d06aa087c18487d724aa001c96787a506de1abc7b340398d76000c72a81c70072398435984af1c7a0b5472e81fb02fb4b6c9eb403982fa398c04480031caa1b6c73486bb038e036c06980cd03b6399c3db939727524f7472f8e530072001c405842b245e176435786c70eba092c8788c2b05a239649838e568f6f000c72a8069038e036c3cf933b059a52c472c41db8006395436d8e6909864f5c3cf9343260a076c72e81e31c9a393c2e4918f1285) (ReplayFast.packedGroup 6 0x39a40be808504a6393a0bec19b1cb23c2c726806700c639440e583cb1cca07ec296932d261a00342e78e690b860abc73391371cc6151400181551cb6195430c8779231e160472e400d80c6394472683cb1cca07ec0cd8e591e1614b40e5800d22524192006c19b1cb23c2c72683cb1cca14b40318e51039607ec29082af1cce44dc7318545010e00340088e570276124417186f9261a1abc39787f302fa39a432f9110855f14b40e584a50b960abc0089064855f12941b8419ba5f20f2c732800300fe066c1578e60833715140cd43cb8da203221b8c1cb0b96058a19ec52d093a4faa157d1371cc5096e7308e55059a01ac0fd85290a8a152c7318e690112109c1b8825a843b1514731854b1cd20dc4213808900d607ec294821d1cae0b2c12dd0cd265a4cac760848884b315240018a1484a3000c9e6416d9c9a075c8594141a45e397a09ec67d0d5503d6215838c819339ac062c73d018314fc2bb40139b8207ec7328003018223b473084af01d2394405f80bd1c9a004c2e585cf1cce39a40a993091cb601bc72a86b3069e0abc12c40139c9a37040fd8e65000603044768e61095e02fc05d80bd002639a4984806f1caa1acc8b088650915004e7268dc103f6399400180c111da398425780bf018a004c247806f0d663952062c4af10c6219c92a87a90582001403d4013800607ec7328dc10d520bc472c400f9ca234ec00780131cb21d0485580711cc214c473180bf0192031c0378e552806396c06a852906aa0f2c72983030b0a0acc3bb84ff0ae9003e0038003001e0b749844007800e00b400e802f012237047318e6b0a6239843608fe4802701bc0098e54801f394469d8e59001e11e2009c8e92155003e17382e91caa23a472e40078066001c730800f1c9e041c08480130a5214d42988e691cc618641e984e881831aa40604013827a39a400986a904a2030616e8e588027393409e8e6904b6004c72e813d2271004e72680c51caa030407a8355002605b499040138026021c1718e568027004c72640c585ce04f4734800f1c9e04240838e4d018203d40188251028203140b6826706924cfc12dc1d72155050609e8e6904a2003c7278109020e393406080f50062096c69d80631ca2072c062816d0282099a12dce4d0b8604f47348251001e393c06080f50062096c3dd81cb1ca20cec731800f1c9e042408380310eba09840038e61084e04f473482510d5e1afc8aa8e6a8677150c7f0425b827a39a40078e4f00060224731854304a7186432a4251804a00ac00181fb01be14f4732424b85ce097a09ec13d1cb239340ec80071cc2173c06080f505ba0f348b8816d801e393c0198031010e022472b816d1cc504f6354800f1c9e00cc018813d010e022472b8e6305c605b62a286f9051e05fc274413d9c9a03040ec80071cc2173c07a9170807314d4604400f801e0094015800305ba0f3406f8e4d03a202140038e6100ce030429485450a9614fc3e08e631cd239944338038801f39340e88085000e398403380c11cb21aa409e87c110ce003c2a2854b0a7e398c7348e650073109c2e783710911003e72c86a91c9a0744060808500ce04f43e0884f26f64ccc0078e5500720d3c72d83551cba0d240b687791cd2092c72b800f1caa083c0038e611c9a173c0e880c10066000c32386450c02180c73184e909c21b9c379827907120fc420584031ca21ddc32f84ff1cc9092e0038e611c9a396401c800f1caa0d5472e87791cd2173c35481d101820214033813d0f82213c01986470c02180c73186f909d104f6726800f1caa00e41aa813c807339640b686a9090a00e20b6c6a9001e395472681d1000e398406080f50066037417482e31cba395c1aa838b04a600e40b685310c02398c39484e882830d2499040399c9a02140e8801381ea0304990400f804a00ac00182e7086a001c17383cd1c9a07440428e6100ce030407a80250056000c3de92550ada24dc9228e68800f050469d800f0d5e001c1a48e4d018200cc1288e5506aa0d3c72e8e5b002602ec0ec81cb03a239a47288e4f0a8e102c08381092256395c107825525de1e7c9eb849324a6176c2a88e6a8027094472a80330056009400f8e4d000e0d5472e80c1001e1abc01c825b0692000c1a78e5b0026396420483f1185623b473281fb21a2395c8958e4f021602142cb824b0412394c19e8492802739340a08d3b001e1abc06080f500661aa42a48d5324aa004a12dc2db05c2396472b86a921a10946366800e8283007c9144039807204f609e8e5c8073003c0038e4d06aa00e209ec529004a00ac001944c8027094409d400f8066125472680c101ea14a42a385410a7639a47318e6503b202240fd91710066170c24b4007800e151c7348e4d0a52076429d8e6503f603d406085411cc602249904007803e001c9148d3a800f001c72c80330926170c24a8e4d01ea003c2ed8e6903b2050492a86a90d5e03046a98038801f001c72c86a90066125435784930182399c09e92550f4a354c72a86c5292639aa003c0071cca0094015800305e1001e01984950d5e124c06081fb001e39a42ed8e67002634ec19d813d097e39643eb92550bee4b3c3d28e5500ee001c12d433b8066124c0078e690bb6399c09e9255097e1e94320400f83f600cc24a86af0926165c2e18e4d018203d40ec852f267e))) (q (ReplayFast.packedGroup 6 0x139c2a88b748b03024c7388f8705323e822b6c093052a32022b1c031006a345c549846c8aa31d34273844b16cd148602f807889cf158c3a644cf821e27aa247c5270c5213a428f40958702025205fc5f3114a229c42e87f30912031c05f81f6890b14d432d85c709123f5c2f94479a8961dea1c5d03b1d2a0a5c826416781de0fe41c58166886b12e44a693451fb5106607c87c4881314cc8fc420f841e471413844058dda20fc1c74403877208ec4ba43d3a12a40cc0c78ef8879f04040ee818280af015c05743cd84ea125a1e5c59b0b3248821c9c3930da61b5c5b3439396d21b645d243758d1205021b8c70913010dbe3168b1e86c32a948ed435d8e120bfc3a543598e321c5a184c3b917be0d1217cc3b320050bc61de81be85bf1c3c15e82c70eea0ebc5ff852285a30ecc18a8ea506ea3abc20a841706c201749b842678a4e148c12dc42d09d1096629c850309c9095e0488543261d009e0138ed51d620a4c765425583ca2a42129c75b06c5087623f86b883f73c3c25a8e3283eb0c3c116839304de23fc0c883328337043ca0c85ac82fb18a4692416d8f8e044a0acc70305061bea0a0c4db080904de1d8835881ab1d641b040c985d24c62037c05901624d7c318927b26c1018e28484e6809b0edc20c4027804e44f414b90bc804f0a6414a90b48027078c645400f8a0602c40118a4a801b0b64960821517020c041818ee10bbe0184120800787663aba002c76502b1000e0028e61000639340eb8e5d03a2393c046807103b2153c7344003800e395c04780051cc201c40018911000a133a003c00f1cca001c0028e610026009c72a82cd001a34ec3548065010e434499686af2686355c98f8e5e801f001c0028e6100e2004c0138e55059a003469d86a900ca000c29d80c91b82037c1718e57010e003c99690d126861abc3e98140801f001473080710a76000c0648dc101be0ba41848e5c800f003c7348013004e395416686a9001a34ec0b68e5d000a398403880070a9d003e00980271caa0b34354800d1a7605b472e80051cc201c4001852f0a66399473182e92625001600780c70009003e0138e55009a3994007800d1a76004c16686a902fa0322007c6b3019100160268e650026009c72a82cd001a34ec3548e4d134a396c03186af019212bc0be85351cd2003c03790ab06aa3d9c40292ef24aa1e7c73680051c7101be2e581531ccd018e0268e650026009c72a800d1a761aa400180c90d6612bc0318e57227e5282031c9dd1ed501362398013004e3954166800d1a761aa4001825b095214b40268e57011e0b8c06f8e4d00de2404031406f83ae035472e404d809a39740378e4d01ab076489c406f804e3954043852d001a34ec2548013059a1aa4031c065274501360138e55010e14b40068d3b0952004c16686a900ca0c249d1402785ce009c732806f0192000c6e09350804f01bc009800d1a76000c0138e6b1b82130406f804d0a92398410e854b0a8a099c7348e630692433472685cf03ea269c00288670f520352026ce6b22c61abc0068d3b0982004c3548062804f1b0c09b8e610026000c130821d1429004e72c80131cd6009c0268e5505b204de3628258809b396401380710006066c09b8e6503f639640138071009a004c73580031cae021c16894a1259e0b7412980df0a52151c73487bf1c99094e3608968833715249e84137826e3962013c013004e39ac3a4819b0aed009e730804d1cca009c731800d1a764ee443387a9095207ec9eb40279cc23994296800d1a7612a40fd819b009a000c04893cd1caa094c013822f04aa395a117c2d7060d009e0cd800301224f3472a8e610a5a07ec026800d1a76019416e80df004e095c72b86f9051e0f6c1178e5c84af14b40068d3b095207ec12ac2d10f0d094e009873f1cd5094677692c10589066e0268e61001a34ec09b8e6503f612a4031c54500c504de00980c881ab12a488f404d802639ac026807f8e7e2a2a026c0131cd61cfc0098e6b225a004c03f8e5505f2032473282910d5e39ac0068d3b00ca1b9434680d51cc212a4296804d1cd204dc729829f1cae021c16882570ef504de104803f223e08c43fe87a681ab1abc001854900e2037c017849480ff1abc00182d9142a0344478806f06dd004e0068d3b0006370400986af00fe395403782511702394c06a8e6105e2066a06ac2d904b101fe0098dc100061acc73082dd150d004e03f896500fe01c403786d111b6004c06a8365081201c403786d111b60d94730800d1a7604dc1ae8e6481ab01fc0378e551c9a035448c8e5a81ab01fc00980d508120f3a009c00d1a7601bc72a80131cba0b540b6419b85be39920bec4af0f0d01fe6e0800d1a76000c17882dd1cca01fc06f40639cc64ee443387a900c501fe2a28e630a9239849dc88670f5213040fd8063a176003603f86af00c63984006817d1cd501fe0318e61001a39ac03f8e550d6605f203fd3e917a1018e03f8e590a9200347358dc100c63944036800301be0b2417382e305d2395472b8e5d041e066c3578255268e208440691348337018c72882e91cba0b8c72b807f1cb2003473582e71caa42a4732873711f620849a393c106aa39320bed2bb1cbe128495d800d1cd64c743478b671b4e2da2006c00d19863982006c3cb1cca44dc73185451c9a000c00685c30b9e) (q (ReplayFast.packedGroup 6 0xc6c616806f088306ec0e2862b031101be89783bb068e4b0c8848f431c1e00f40c5832900de45a498b87a125a6044407b8fc480e31104038406f80b20ac416d848301621c2c0374129a09604a4069862909ae2f7a220c3bb01374c741a3407da4ae2022038cf431c1e00f41dd8347225e062c61683291f8a03dc03882030222407c3e187c9260a4fe43d2809b221201f498b919123ca45a204dd2c31dda4644991914080e33d0c194803d031603dc08887c90f4a1f1c3d787c300ca0eec1a0875b068e44bc616808d033e3b7404180e11172026c04e8291098a01c48b49197260e4b042209141273e4422038c21900c201c4122919f0d4612bc8d944c581ee039402181110f861f1c98287af01360a548a086fd1e0e442424391908093148c024851c886f17b49398869098907b636a866d1d3507ae2f785830c6e228a0cbc47f0ebe230c45d87b6813f17a40ad40478dae1e0421b83bd075e0ee40f686d70cca0a445c987750d7a2d045398b7f02ca170c2bf810f12ca065c69381eb104a20ac94b87eb112e39ec3038f230b5614cc2788047013e191445b87aa8daf19940f68437077a0ee41d783b50eea1dcc36b8c59194e2acc0b286bd19221fb44b28d268fdb043c2bf882510564a5c3f588971cf63c8c2d584c9012610fc292895e8daf10dc1da8b510dae0ed43ba83af077207b435e8b4c8daf19941de83b9075e0ed440f8a690eea043c950888f11324a5c3f686d702ca4adc3308d32903f19941de83af076a17a42f8876b06d6251c6298165032e349c32d881f10491b5e35485fd126e2a9c50289bb27964a8235ec5fd0d52162c5de85e31eb63c0460543318bf24efc198466587720ed455643318b1617e45de85e30dae116465c42678eea1dcc13341f183ca06120f6ca15076a1dd41988a29149607b42f492950ed60dac0f88665021a043c64b86bd0efe345235ec775076a28541988a29149607b43c081f08ccb05944b489e926ad07c62f4876b06d64a540f8935710561fac95b866516a507c6086810f192e1b1464841ed949628a450a8331086e0ef41d783b50eea29440f6810d021e325c648893b0dc21b120f6cb5302ca24ec2fe86e10ed60dac4ba9357104a20ac41c87eb24c24adc1e081ed03e21af4362c77d19311af62fe876b1276162c64b85e30d7a052436281291a0129461988a15149628a4528878112d324ec0b286e10d5217f43b5836b26ae209441c89690efe313a528ca1514521dd4086810f192e29363c08b7e94970ebc1da8a4b0f021dfc38d8c68949731643be871b18b928a61da83b915562fdc38d8a28948f1e046704331886e0ed41988ca712761b843be8cae866310dc49d86e10f020cc250ac3b5077a2854523893b0dc21dfc5744a47876a0ef43c08a15956624ec370877d157528160868aa717d6043c64b8c5493f3151427049f79f6e1d324f5c033004604d24eecc0b28d1065e0b28d27250e065a4e0c1650afe3a7c1c849bb983a3b245f542e584a60b9443b498580c250ea4c0d26f20e51af62c58a050d7a178a4bad419254125be44783c11bd110de1d783bd086d027e071809e92d30f0c1c8496586d64e224afcc83089631ca4a3caa90be22aca4a1c7590e2d1f568259289030118763ba87730d5604f475f44378b261dd432487d50c3a151421b493786d61daa16ac2d505a643aa48cd3cb06651f562c986490faa1dec3ae81e3209524463ad82228aa31d6c4ef41878aa2188a094c107030d046e08d8129006d242e624928a901b072440647db8d9a1f6a480c1c9193910d60208434855f03c415748ff81e2422247ec4a72089135e26b8ffa91f30ebc7b4404581c60112478c5fd1edd23b62988a5083b714b40ed417d8e1e05f246fc0eb1f09236e17f8ed0917300ec7b148a78b8e39e2437c18d12bd0f761bd83dc906b1c2441a4865835e015a1e7c19d079d213e37f92fc90970fa4485484980da354241fc153177108fe1d8823e906f0ed46834835876a308a1cbc64f072d103e2078c26848f090c12382171eed20867d28f091345095630c825490270174956480d81c6405a405c509206e4a9433a480983a23cfa402c2010835200614a8f468fff016c216850908d51ff630c924883f707ec78784ad094a127c71341fb83f61ff425c84b11c611ff68e784bf1c4507ee0fd91d08ff727e48cf47f78eb20f323f3c86f24111f962fc86d68fc71c247d147db8fb604ba3efc023091d1f6e3878ee88fa71cfc7be47c59f9a51bc3e0c2e711bd1efe1de8ffc8f7728f49dd88948f6f19b436a86b483f707ec8f547b3821e16b20cbc10f032d1c6634993ff0e311e1e39380de8e9b0b1c15e83af13ad1d0e31685b88e6f017c80945818b0239c47394735a00a09d2399c7db01ea360a389c6e30e251c6618783328e2f0d8c1b282e51e911c4e38286a68deb0e0c3b546f38efa2f4a36dcbc10f022f4a168c3df05a116162c2877a8daf162c7e585b900be11ac21585e28d9b1c0477446cb87b616146b4413d8dfe04f2364c3ab1f391b1e324862913a11afe32486bb8b263db235cd2b10e72049c9f646b3808e114c77b809c8d530dfc9c4468f8bd6359232ec52d0f65192e0e581f68c8f0c3c52646419a123e4c41445f7876627022cbc6c31d9d161620b8d0b0829096e2a1825a80e301c45f445518302061c0f2861c89cf) (ReplayFast.packedGroup 6 0x487c5618ced1d0a0e1c66f85850c6e0f041ef89c1186d1906265824b0e9e190446889130de62942489ce8507be33f41eec0d906060f72379d0590bd2255c379897d0626244c496810f0efa4a845e989cd11311bce2bf83870ed21b4474283b70c624e4c99483df122625f4379877d19ba271467549cd845a34e2489c77d18012346005824b09961d3c320838307660b4400c858507c6255c4b78a5100163a142c283c10afe25f4468872112252346189877d157e33744688cea92df0ecc4b748d18ec6059433788d1107a0e424bec77d186125be318820312fa048c8bd81be8e9f132c12586410e9e294490f83b520b20e1c2f4892d02ca1df40058c011f822764950896f0b0924b63be8abe8e9f132c1c187690dca1df44ec800b076a16143958d088c831df4630460599f21c8467b44cb899631ec3c08cec89971df452b424b96ba092c4e687151516334462f8cd519b219bc26589e70c6a18143a78640899730bc26585831d0a333a265c4cb125a2a1a545c24b139a1c545458b63049a2daa545cce318c633c42bf84cb151618d454886730c092a461c38d9295171c6c4f38cef186624b6339892c939b27346358781199127364e68a80950f1c6c66b492d862624b2540cc6d0f02334a4e6c24b0dd61c544e68a47948e31c24e6c24d18f21e0467548d98cda0c4c3b0940719463f1a375cc750f02339a320c00b19b219bc26589cd0e3a1bac46c8a810b0619046674a8195021812125c24b14fd29f60058d12849729f44ac824b049a292a540c8d10c6a0c4c4f38c2e945f374c669424d8996114454086d10ece17a41268a2f1129092e1258cf90efa33aa540c4cb08a225da52bc77f18e525b60188a5684971c841258ccd0dca1da43bf838718d5092e5af895908a225b4672824b19ed25b6528895908a225b238cc22d021e1c62125c9ff0bd2093444a88c70496271a53fcccd0efa332253ecce514a31df46704a4b99b61df4669496d93fe17a41268895118e1a443be8ce892b333cc4abc77d19cd244e1c3891292a70e0c4894447a3c64764301902c872718a426d8141088e1882125c39316d905ce0b9824a8c7b11643a143738946446a06bc03f00e9034e210845280db1d6c2f14029a082431c32f90c4804b4184097400b92b21df44b6800b0c7a4ae41d9895906e618d41b580d701a600a40128e8500da1dac3b48d690e2a1cfc0c0841d028e0d043ad84ab0c4a254c31b895693f7128c847463da5723a1431e406da57201b410189fa8f77113c33687ba85970c5c1654a298e1a3e8a50ac3bd057d02ae1de80ab0e1e0b1a502c0bb00ed27ee091815693d3073c0fb45bf82620eec2df875b068127761a790f6937737eca418e0292233bec7e4834b1f311a4633686d30d211b2e1d583db18921b2a3a2c7451c8a38048f7440da63a10340ab48fda63a0572170c2e112211d163a288fd1c6d25a69ba88f692cb0fbc7c9495f8e2a04ba4a3ca9f1629228e4518f0c926f24dc0c8818f1e4924de001818d1d412496845902d031a3d4245dc08d13f5228e7498193031a3a0a434cc3d06da323a40fd0a30cc648123d9c2931d4d058e3d9810f12310046832801102c51fb630a8543182d00e604280388daf0c5483e46bd8d7a0fdc1fc8faa8d7b3ef41fe8fac8ccb166c2cc803680370394021801a86634a5419846458f2641cc35545ab86fe156a29bc5191005145e2a28158898b01dc45c803d0005121e04789248873078c1ce904a880330c4625847f18850e863ba940901921072165c3db07560e82143c9dd248509c6138909f0cae3222138c65b1911092e08b81ba841f015423740718b261782037c04301ca0a5400dc0f90322145a006c06f185a3d0c7e2800d0116006c8b4807125620d1c1a080590b56183c10c8291055204a48a0901f100e383c138820f04964422138c0eb059646449619109284a4c5a038c01b22d200340388fc500de30b41dc83b328be51743cc90c5003e383c748901f04e220bc8c8427188721e7c9a480eb0802442437e914104160a4c138401b801a022c038806f185a4d7c1a38fbb07720ecca2e801b23ca0946685877a801b01c40378c2d1e863b7400690c5068e0d0c7dd83b907660c6c18c8e91203e06441289169050e450414b8a7d14fe2a041e191e5232109467a18edd00e201bc616800d06860c6c748901f03221d6c1a383b91f8a0ca4262400d9e863b7402180711f8a03dc0378c2d0652003414883b906820c6c748901f032209448b480e50a2d0946038806f185a00341dc834106363a4480f92b105223f14159829f04a24504884840d041e4642006cf431dba010c0388fc501ee01bc61683290c8a45a40069109081a464424387d125a604440c8901f03ba14dc1a083b305ba0c02206c1df081a0b6c94983f08c8b30b432282e32605191676e8f4300e201bc6168329228219140c8901f1d22041c1a083b313a9191614a80e51e86010c7e280f70a2d16ae037851d80b202b2038cf431f8a41dc19480711fe23b72038c1cb01ee010c0c980e302224b5c3e387f3273101be61683291e86062c1dd912f00e20d1c1a0907706363f140378edd0882010c071851d232101be40383bb068e01c483b912f03160ca47a18e0f007a03a403791911f8a14760e680f702224b5c3e183f9260a45a424392c1221101be03883bb0682)))) (q (q (ReplayFast.packedGroup 6 0xe6c170484b80ca4c020b4c1d302d11f1606c884a8adb1b7c3e242eb85d615b22b1c0210ac52c8e077915a907f14b476f427fa01609fa096cc49107d047608e812c95d3478c8fa84a31c952b3e8e08e21094646e2561c72b14f92aee3ae84310b62346255ac3bb176918161f583e90c092ace16d8302955f0ac405842ef9d9219cc1774aad861a26e2554caaf1739042e3ab875902152a9e0a38c2c8c1f0ed4384860f11b505e61d78033003e20fc35f827b02f2037a552c29d0c412a7e1f58f92952710e40f19083068104b61dd80a1068e04b43754a9183ce1792026c2ff00992a2e30782be9373043c4dc4187830e40524cec70f28b50c960f28324920b24144ce8e23096638c2543c11b192d2a06187891894ff051c0a6841694d7116c800436387de0d8a52bc4490e4e138216cd37505b127de33d8fcd08561b3a201c0d906050b6613082d9057d047e08f840291af323435688d713ed292e2bf8d1a947f36bc14e460f8c1e0b0a517c9f50e950a1e33f828693eb15bc06f49e581b608124f1c35d076a143c78e49e1a4fe040a4eccdc10da21c242a7874a8c471e045ab425384a63d220c3c58d0c4e061c080862291bb237458945b98b1a1d72230c15306c904ce1f680de823f04cc08f445988562eda168c62d05a216ec2dc845902350b46316858f05a2046c23085c08883007c052844093a3079c06f428d851a4d5a08fc11f006d273619083649393152c06f49c78e5a1cac06f437b87be0dea4e2c22926a524662be810f1232169a208c595082127065178cc4937f1c1c90e47258e461c9406f41c3838625846a24369863a07940618368930f09d492944878bfe121a1a6c3c3069925fe327877b03c611da4bec65508f100963f1862f004906660cc860892eb19243bd402587620092146c16505190dee1bd858492df230c4668c3a92b32f9c1f8495793ae0b0a328c65101bd19063208b6c925b24b44ab84ef09da3b5a4abd19509e63b6a496cedd234e13c48cb491387be40943e946f798821dea009c47900261dea364c307057d070e0e18d4505af0f6c80681ff870e2362026c3db201a01340ff879085970f6c806831705960e0404a86c918320a7c10b82d704021e1c14443258c72060c19286f6890f0e143b5400b8016121a45dc00b1175199600586648d97002c36543a180160e82409c00b1025094600582508237002c08d478780161e1a46cc00b1a21161600585848807002c201430980160c221e5c00b0795095e00582568ac7002c2b14411801610421acc00b06b12356005931291a3002c75140c98016032213fc00b04fd22b60058f409107002c7ac483f80163112414c00b1a791f4e0058d088f73002c74b4791801620a23a7c00b1a1508fe005823e83fb002c0fe4719801620fa379c00b147d1bb60058c28823b002c08e43d780160f5a375c00b17bd1b6e0058bdc8d8f002c79546bf80163142221c00b08851a460058a928d1f002c4c34685801646da302c00b13e91756005897e8a9f002c79c44f580162df2265c00b0a9d0bf600582fc88a3002c92343138016488206fc00b01bd00de005803685a3002c908424b862e0f9c83e41c39a8a3a145af8b6116ce070c16886290496351438a83530afa0c4a168cb670496351426581c306a60b443838fc316ca13d45b0845116d113d6005945106fa11d43e944518cda15f45358b23161a2b3c087888f21b10b461258d4506a62d842be82d1049635145b3831396722d942f584f50c0a33d46658c350cde114418985d489eb002ca28837d0da21cfc7be89c909ea2782302cb670afa2ce427388d91645132e12581c30e3a18ac3df84cb0c0a2a02265c24b038618ac3df871d099618161c393931e6e002c1db838704064e4c1f186848997092c0e1862b0f7e2ce43758b6505a2132c383921d0c0a1c6c36346058db61e046378c7917da1c6c2be866f04de0c3c63b875f1106235437644cb96ca18ac3df84cb0c921c6c4e844cb8db61e046358c6f18f2278c2be868f09ea225436888c70ed21e44116838517d90b4638a824b9496070c12586291672132ca2286050c8233cc6768ac317aa375435f8cf90cde0e1c3b486d105a21c6460242d1801618a4a228bd519f209bc4f283b305a2161461b83c106263a141c7869119bd1afe35f87010e4e1c8466f94630de633dc2be8c05087e19b43af8be08de715dc93a46058016070c12584cb0c52511459c83b711a219044f28cf317aa33e41c387690b0a1b441ef8e85186e337c189857d0ec618144df8c048d2315f43b194868c831df45b246058cde15f43b18881020a230c1148a38869b09bc202424b9496132c7428959099641641c385e90ed21b4453f834d0496337a1a6c4510afa359427a8895118e0d34348877d19d21c84675434d89ea271c302424b8efa33720e1cb5f1672092c0e18d450c820d345b3464180161c54a28837d07be279c550871f0e7a1cfc20a841b156a099a1a6cb630c822c8c2bf8b6514d61c6c5b4866d0ec23a141a688ac8c830edc3dc434d8c6e2d820e1ca4b0996092c3208ce518ca33cc2bf86f317aa41647428387122617a466f876919da30dc31b87630da21d3c60289bf19f2234456181651382043c0e1834d12e923461db863126511d3e0058c6513ca33941d9858507820f8c4e0896f15851bce00589e5076a) (q (ReplayFast.packedGroup 6 0x2bd60ae85e300aa2fba56ec3b7283d16161ef858495a72cfc5a08b3b167248245a14811877a2d8a27cc10f09f23b2226dc20114fd050626d8141050200dc3328811020e1d72568c1e501bd2b3e14c8ef28d934dd412e86c885b70b6c183440f83b2103a557c3e10e7a07ea110c96d0441009e0478dc10116009a54bc78115fd2a4e3148b1e804f009c7454a7f9fe61ca2099c3ef026525be4b78a388f0f39d40c1435ba49a0d6a394c7290f0d295602c8aae823b1f8c08e4a498f022e8a515ca2b15a2160c56943cb8eae0f2c3554a418cde19cc5d249fd8afe27f2470c26311c23e5a515c57f0afa2b72506caff15fa2bec70d8af493f70e8435a83fd0a6d24163be8ca48743301c1d0890493e7164c3ae417b8c9e05ec54b49dd804202b24c6cd2d0e5d18fe23f863e931326243bf87811a6910f621e8036931332c43be8cbc92f31bec394930280073a24789800291670614246c1e3091920de32781708ff710c44814723803a1bd221ec66508791c063cc85228deb00bc2368cfe8d7b1c04a2d41879166061a35acf3d28fa12d44fd4697959e1a5c70b84af23691a5e25d84a11c31194e232865284eb09d492786968d271af41fe89dc8d073dec1a790528c7f19b435a90cb0d2517de3ad883689bf40fc26094491c69049e29b812706e510f626f843c895718942a284aa8b13472c70f84a9237d156624b8c0b1d7112f698f85888967343c2258d0286c3446c7e9834f06c1104e226844f19f5001e74280068823128c86d4359a13e12a4849430386b20c0c26184b7097a389a1f0cbf3131235c43fd43818d060f820c7cd49145a128c74480030702063c78843e18c7e104401b43b3a8c23d342518f54874312d42549172870729546b743819e3e128c790435986060d6425c84b11c890d6671684bf23bd0c6625a8b3685f300cc23641238246155c2af8b7882472e8c2ac8b72800f001c1c082f90766026a003c123000d0c0e5db8303096612d472443039c8212ec90142f9800e080c0918a40800f258400342cb86de11aa150c30307c2105a119c2a11bad049e1a78095949226346b98d86803318b42924007834208cc00c8381012a0804660800725523fac1ac40958e7e27ca00cc01905f2049c04a831906361d6c1c092511d4a08cc1d987690dea29fc54982cb0dca248437f813d006e1ddc376845b0c661de431242cb8e4208ca150d1050952442200cc2cb003108e671582a11c69006600c8df8843725e4224401987061dac1d985f704360e0c20a823300323fcc11b823b0d361a8493c893d0df615141d04019843608cc372868307660e0c20a8147000e4a9c50680190d1e1c0c11c8a8b14561bec26c86ea843708cc20982010436051c37a421ba25a08ec11c821b0dca0244391882893e70ecc1c1841c8bef0ecc1c0841d046617dc39089f2976f47848ed84c11c512e066e790e7095243725bec05f08d92b0e23381fa85ef0b3417b4a418702055a119c38104661da2458c4a3224d08ce1c083b3158608ca3a4d0c109524312122c6a3116108ce1c08233076609141a386f5028e1cfc20e440da14a3acc14b90ea848b08cc1d98381048a10746608d8925523fac5db424584661b841c083b3170209149548d89081a3fac5be424584660bfc37186e100ba09144588035092e070c17f8749076607ec5208a7e97832f046f084a51bb92f0625684bf22412ee66f19123095244c25dbc2010f210bde07582f7274a4f725bec2510bed290638e891286e70dcc52048b1916211b2119c23316f92b0e98e8ac2976b1d140e14ac3a67a0d1a468c8d1085a08dc2364ab39b92373424e8dc6948329046f0494b929628e2520cddb093a3772506c0d11585006600c8ac293e71b9411d8ab286e70dcc25a84a9222d0dce1b99120933f00f401d8002920b37ec24e8dfc8e8b24143a2498d896a128c7ec495380be01841a347fb9312521229bc7fb0a6e503c70748378eb210f21bbc44f133e27ca119c3810ed60ddc1194537931a12747044233941a0e043b4853705960e043b48a0d076608ca1a0cb730ab22d92119d14712a624842c283e1068208cc20e434187020ecc1a045379a5a1cbc06888370dc90d060a38341068e095c29b423384660c0a41bc3b3070216141f0876926161cbc2a28233225a10740a38341068e14de3ad875906363214189423385960e041d98233288e1c3411d83091a2e14dc41b4a0d976a0e043b486df03861b442f483b3158629045078a0d14492ed61c087690dbe070c36885e90efa2e1c5d38a0d1721169622785a514792df65d68b758efa2e8259bc4a320611e0e2ac843788960ee623f843686130ee41848783047608cc19f8127166d2dae047808b019e0c1c1614345808e1c1c1a2808f01160b121a2c71d153e1b1a184c23b0e1e0d141848759197d0c2611d8783068a0c243ac8a0696d31c245b3c08f20dd2d8e386941e8937126c06f4b3788b61baa098ca6b06261a4208ec11d026116fe0238776823b16fc60d845d02392ad61628d41058d194e22e86ea8907492414e4131956a04c42df806109051946329865087cb03c45f2411f8f061c346548c8d0d5a119408f4179805605e2143c67b050d0da61f2836892270f6c489480181c220022b1c02d0ac520fe078883e8cbb03a432e469194d61a4226bc62909ad29ae33f8a6a85c3) (ReplayFast.packedGroup 6 0xb6c05542a98efa2db2055c3bd01560b1c15f8d17014a118c2178a21183e2bac12ec1b902ad08be38683bd1f1e0b1411782c6844f0d7c497822706d60d9c49a8bd0844f24bc3dd835f01aa1a8c1b590990e1a0ef416c8366828324d426c40d586d6035484c892e81ab03541af892f0f760dac0a08047063e323411a870d0dbe0b641b2414186be24bc06a82350e1a3bbc1af892f01aa24d40a085ab1a2d05061af892f01aa00d449a831f0d0200c4386836b1b0a25a41b1875d0ff6060431484d502821ddc4c68615044e15dc6af4227863e08d415580df04ba089a130c75f1ee1035649786fd06be24bc386836b0b56035460a89430642191460a831d06421d6c02388f10bfa201c57a88fd09b103561b5835f04c225a43b58bd117a627340c080d5100e05440a582a8860f000c6a4849d04710aa62bc86d90472048c5b28b5d054f15745b64239926e0ee47fc40d586be24bc3dd836b0b5609841c78bd1139a25a45e981810ed617a4985834901aa1e4c11c82290af21b641538b3916c22d7c5408b0c854f0dac0c7812305520ac44a889fb25cd08e6497836b0ed21a6c1af823d139a2f4c0c0876b0bd21eec3868349247248dc4f2846109ea0c2c3c982290af21b6411c8b6108b62d7a11cc09507420dcc0918319047210f44eb86ef265e0c1a11cc633247e1ddc11c82a703b21bbc4d2932f1b3d0c667a68eeb032240aa183c3191b3d03561af892f0f760dac2d58261071e2f443b5930b0af21c34355875901aa11841f683070db50e3e1b58bd10ed21c3435192bb071d0ee649b938b1e2d0e3e4c0843f06d627344b48bd303021da4368876b0bd20d9443b836702ae0c2c1e083ed03d248e440188f9057a1dd4134838f1076187c31a8d45024619a45bf8b9f07722e2a41dcd45024625743c08b7f173e2e4c5c5847f1f210e3e45e88bf107621ac1c78ad292bb2d5c5a683b9169d2516001878b093e352247cd23911f11366386813d1569116e48c8b0c84c30dac1af892f0f7616ac386845b1286281c355846313d6098498e815684c348dc4f2826106ca136439746db8db61df45b289fb16a51b6e1b58b5b13f62db235cca690f0229ca26cd30b09b217da11cc2391571118e36d894488b7116c35c8463128925566468037047a1a424a8c6ef27820dca4a2c037181e273211cc239095212d48e949358e1a1a0411a86aa925f0ddc3dd8aa8918f18a4a2241418cfa281c0a0483386ee26223ddc36b0b0a0d7a26fc4df17c50d7e1bb836b10661eec1af88330f020ddc1b58b5521322d6a419c35f0fef1df460e47bb973a42645d146fd8dbe13da1eec7f714621a921afc36b06be21ec1ee89c68db329ec3be8a72837b18c40de46d78dca51421afc36b10660d7a362c26112da3d221afc3df06be1b1439782e720911b161ee87288d73116c23186da86ef1ae41bb800712b91ae61bb895d0b560ddc7428dc10d1a24d44a88955128a273c2278a3d12d622544638a27125e0ed43818b668d2b0c545ef86d686ef0dac2d586b90d2a1da435486d106ee2dfc5cf8b8b0f762d921bbc68d03860ddc2d586b90d2a1aa41b5876b0bd21b14560878116ae1edc5a746b98d5216ac35c86d918461a341b58ac10ed2070c368877d1722273c3908bac8db30ddc362c36b0b091ae634686e5180516963c08b0a8b0b0ed42c24377980a0ddc2d286951845169634684f70dca1aa436885ab0e2a301a1bbc6a909ee16ac60283770da21a340e1878118550dde2d2836b0d1a1dac35c83ad062a1aa427b85ab102a30141148fbb021a051c1b286c306d60d9437e876b0bd21a340e186d10dca0f3438a86c50db20ddc482c78116b11b665c18a6f169a2dec59e8b8503e611fc137905e8d8b1e0436c46b9862a1ae41b245a5980a2f842d585a50d521a5436246d9978a2f343db8bc68d8b1a340e1836b0ed21b443b585e918561e045bf8b8b0f6e2e7a2d2c36b0ed21aa436886d90f021a340e186c50b4a2412615cb4d0b4a2d3a36ccb6516fe2e2c5d186d90b492d265a6844f169130a6583822d1639308e5d18c1d8efe2d4a60dc7810efa2d6a5f0cc0517c1028618a80a097c31a345f08c178f02251a602d45106d6301460b4c19957e33746008c611502334a60bc3df181344b420d4c0586d620cc6024c0796fe2e845c589cf16c930161bd868d28a21b9420386c320910ece58d822d1609094e129836687070ecc1c14bff8ee610725f3c35f17cd2fde116863e97e71b544e7463f8daa18fa3dbc44f0f6d1f9e22687e703d92fbe2f68e0a939f15f42f689ce8f6f11fc3af9271112a234c3db4beda19e434c2548ab297d317fc9574be78caa279a419c3df0e361c7c4194be18d1a297a5efd2bf06c92f76430879297ab0234047808b03820b125e9c3ef06cd23de1f388f6976f01542364b6382a605348714b439026236e01a8d3e906b1a340e1427b91b609ec41a4b3b808e0efa47cc2c713ca13d2419c36710660982094c3170251047e11d811e8c7b163c31e48d78e1a235a198c5f90661183e17f860e88830ef42204129811a04a2138c63504e11b261f18790844b09bc112451791f21dea13dc3db04f6356c7d3871d09e912ce0ac851709c110569ff8a268827104c25943d7a00a365217ec3ab05fa0f5c20a42d98d920b624b4c3af07ce25a456b49438eae250a59bc1030c89))) (q (ReplayFast.packedGroup 6 0x4fc26880fd01fe1d8433986b68263375c070803b10ce1ea49ee40d38b86040488280d30f824142069c1470013170c0818101220a01f488585011bae12b40af84eb026249540a191090a5a0024076905101a64cac43388890f52159445c86571d6644340d7907f03c2001c10240d382060404882805f00fa269c2449107083e141c3768b7d0d02034c28d40098a5a12b441f888926564d0c00484888287144c27e8eb30286441a0afc101220a12b403e8d19085a441c0a189a71d66218c4328803034a1fd4828818b200e25340e4910d1de22f6488441318f4a12b44d888b92212144c759410380fa0b6408186990ed1040602f807d28720404098931f0cf6040a098c15f00be50e421584690e1641cc09886eb06260c2419f8a530eea1b7c13b415f80be10aca1c802d005637047f286df221d040603e805f085611a4a1c8631020200b40158dc1192a3f9436e910e8203045c03e805f287210ac01b88ad02be04044c2876c82bf01f402f94390202261410c905d13ee28c2080c0f50ac5034e080819d13aa001c322407d821a167c03e910901a6442c23991051f2a21e499e8dd701da0f3c2158375025604940af8c01157e07a422185f3114a22a498287a5101222e47a589f10329110e2e185c90926151c886437588e644141e7842b0b6e16c403e9109267a375c07680d322163e5443c86630cae414488685471816124c2e18443200e202492a87a511723d2c75990a501160dd4543444380be02340ce81010886117a1e7d33d1bae01f488480d3221611cc8828f9510f2167c8818d831aae1e7c98287bb0cc621dc82885c3079d1eee6ab87a9111a1e9445485f3012e170c3dd4879896212fc8818dd70a03017c91444738a02162c06984730bc50f3e40483cf200d1406069910b00fa4424252850090ef198c32b9051221a151c91f451ba00e20247ca40d381a613ac2fd851a81a701f488485b5220618f42cf85fb0296375c0208d570f4221540698453220a108c3dd463d896a052c6eb451b8b6a440c03e91090b3e18f4882814b2496375c88384b50082355c27684230a3518f62da910300fa44242cf849d084204940a580571bae3acc0208d5709e6146ea1e87a085773f5c2fa407d97920aec03e91050a76146c91792950aed146e3a1875b0b16451203ec2bb0c7a442c03e91030e86162c28d4143895a0d8a03ec07d05764aec0af407d8576442c03e851309fa3acc88381431bae3e5425685cb06c73f4445c407da216440c3a18d830b1649041e7910d200e3e542e4807d114d0aee27585b52206052c6eb859f028e17ec82882bb097624a41b1910e8a37488c882849f0a032d842e58f94857703a402080770f3e1e84982885501a6114c882841f002a14ec24985c311d63e52156c3f31bae03b404282ad127a0d5c88090f5059e1402156c05b0576146c8528b6f21ca0ab487a8efd21d521ae8138b428acf039c2b3809c8d6713cc3594643916e190a41dc601073120ce41a84548ff7401c79a91068f8319747ca45d98bb2261a36cc6d910e900260048fda8f77492c883479d81ea443a39cd37b0e33072c7ca47178ef2440237ec76522fd1b36366812e8ddf2cec32488788db717b44d44665a1de1992342c57f0ea10cb61968b088b131a8c23344bd9586070a181c4bd06050c662c4868506311b669a188b88d9f186475e46ab81c62522204c03b01c210243ce809c8d3714f44e844a78e1228521acc4a706b11a5634a869b1b6e12946dc469b895212b484e4695a11e36cc25f9090894f1a5425784a71b6d1a5684784c11b651a1625f84ad237919a65e08bb8837b0edc0de461583ce1a122aec62f0fc9148e33d86df0f821b3a26ec37d0d95136637182fa89ab09bc50f935688c712a42624461887a116e60b8a5e887b2e047cd84bf094a372221dcda1094a366a13fc23d04fd08d611e8235006d0d661ac8dbc87530efc61083a8885f1c546bb842d08761c1480e43ed80d60224298932c87972e8c1dcc78116b50e8638f872d0dc90de61bc8fba871f022c048852286ef383470986031b2d0b9617284a1097636ca1bac5dd24990d8e360930a812f14ac276925a810f021c04b435fa60a21742e7853520c60b02190c96d24990c7e0ef81e10ef50c6670c84a51c390be66fa91570946453a172d081095e36c216dc6d514ed0b6600f82f885872d245aa424b945a08e42548d48846f365c80f84a9203508be76c8d4b09523b72113c3212511058e018801f049104668828535221902ae055837706d6046484c8962823302ac1bb836b12c62f0c05581191fe60344067872e823302ac1bb896281ab265c5078163124d02ae35480ab0232321c06a811906d62f0a08cc0ab102a0dac055892f062a3ebc2d5822702320d8c125869512860d9438b82e503021ce49ba8bd112da1dcc1e58abb06ea13543974227862a0d0c11b8c1481ab1eec41940ab8d5224bc37e84f706d61dac497836b2132089c3dd82db125e0dac1af80ab044e0b6498e836b06be24bc49a80d505b208f423187bb045e0b0c1de825d288d0b0e1b58935181a1c341de82c311ee307c98588770e2e17dc26e83ef0d090b861de81bc85b31c344a186aa845f24d460690990e1a0ef4230941b045e0b6c161422f8e321c9c17040ab925e0d7c06a85ff06d6426411387bb0e1a1a6435192bb045e) (q (ReplayFast.packedGroup 6 0x10248828375220605440089051220e3e542778d610fba02721bac52d06e9102607380091e62010c2ed910d1f2a0cfc07b87d10f5a4b4c4c1809d0226440c275859f00aa3f8a1b8c3490e62442407380091e62010c1b891052496441c277852b013a1ed4446856922120f3c886865f07e3054482843cf8e36451a1b8c7312212002479880430a5a0dc4881837589e612742b34371a5760d2688480091e62010c6eb87e122060d2445c80ff0f3e13ac27793f9220e0244008924b220a0d8c88682551e2a401c300886f020641421b1c35f1f290d268848dd70fc2440c0738233098201142e2910f220e44348fe87af261a0cfc3708a30867f002479885c31fd23e52189cdd7214a290c87a40fb8626002407d43138bf640da008c42d0b8600247988011008a3e7c8868f9503b2309c3e892550f5a1e9445c8dd700aa054482885fb0f96246a008c0112212075627e8c92802307546eb85fb0021075607381d5220a14b40048f310086170c03b879f10ba122400a8f951362495404880091e623ec416081d7a202132c88640fb8a12200c7b09036802340dc75980e703aa10b4882852d0b86015423484eb01f6170c882809100123e542f2815b0a86095c164801103ae032488040fb80123cc40a890511f2a246c0e580fb0f550756216854d0b8644140048f31094a08cc8858055101605442fd84691d664144275891b1f2a1ebc9868d60808b01140ea8130808b443418992bb00890c4e2a0924b062648c4300833f0ae2442219fc5c300123cc42978f95081e158432f855706124144759819f10050c4e92585c30a8213ac27e850922123acc073852f1f2a0c2604180091e6203dc0ec9171184e0b243e888bb0f5a246c82840459bae075492585c300123cc401e9007061213ac27e850922123acc0738f950322011404e4309a08e10b4925923108ee425c23484670ee2018477741d59f3e442c25f910909fa2f62081c0091e62064407c879f0f424fe43d6810302d5074e0048f31200e06446eb91030fc2324c884410380123cc40c881d503a6443488085430d1e1754081430580123cc40c980e31f2a072c18284eb123608443d887f523050c167ca82ed0f462f646ef42ed8396002479881931ac21f4498687ad0fe6246c2758bd90d56443216ec0091e62140c16e8eb30f5e1ec498687f50612401c176830520f50c2607180091e62064c0e4918310190bb60048f3105da079430c89c3060b170c6b08f9485db44140048f31221a073c0ca82e9984e3e5216ec0091e6213ac281827792363aca106c2dd05d243d40dc9100838310b402a8eb6813f07a4004809e837303bc9f241af81ee22820d3c8a71bca46ea0d2cf9501ee0b020cec6031f4906562e78f9482bf13ac277846900b63aca0a1c1511bad025e6ab93b1012d04fe2a18ebd1f5213ac75980e70ac904c695d8dd681a7038445c80d30f4a44343fa89e8820743ac40090f48203074498293f910e24bcc8f482c907920d241c483f1220103fe45c80e1090101ee03d8dd681f721749828489002a04ea069c0f1007622e43d087a50f5a1fd404e91fd101a13ac3fd407d81e241d2022c7dd101101062a3825503ca441c41d865480131dac07f876b0296375c0049103008201f406984bb0c7a24a4022910f22121b842fe8f5c80fb002488184eb00ae3acc279807d2211034e3b585fd0296375c07480092206070c3468bc30ba64c2c210910481832f64275883280831dac0a58dd70012440c0c580c1221201043f08eb2808318f40c581e9036e06940dc9007020202140e48b6d029603c46eb80650082355c70a879f0f4a0fcc3fa81f70aaa21c416482ed21ea45d418240c183d21dac0a58dd701d2034c80380fb036e06e4060879f10a2040491d85790aee3f3c886853b220e44142758cb682030dc43bb40c18012440c3b5814b1bae01049cb80c100ed03ee069800922061dac0a58dd70082062c75981c100fa02743d79343272e22e48878929008a1b843d190470c621492069c00922061dac0a58dd70082062c0d481a7034a3acc03e809d0f5e4d0c9cb88b90183443c3cd804480fb13ac2788e072032235488340458ed60024881863d125248ac88440098ed6011403e8009213248ea004c07d008a00247ca814b1bae0404882910d0b9e2d84257910f0dc6030203ec101220a034c02284fd220e109c2898eb30a22143c275807d0296375c081805f16fa03ec886877708620cdc09a818b034e102480340fb808a48ec39e8768808b034c275807d0012051c8288f950396052c6eb8101220a4424119865d0b9e44340e19105221214b407490990ed21a8c36f90a51e961e7c3d0934310a21eb407d9107206e09547598045200d03ee21383ed09a20b2437387791ebd034e0a58dd700fa00240a3905101d23e542f48101220a01ac02f843f021a3464233841f085a441c044853101a64424119865d0b9e17442e69099138216b444792970ed2162485283d5007e3d2c185879f0f42501c42e8851041a238c3c4867301f6181c26940d38af22f64371910d221e173c2578b608013040488285c30012052c6eb80d3028e41447ca865d1792442207ec71d0ae1034e00485c3020244146eb80d322123e5407e80ff828e414207ecdd70a263acc27e910706c612bc298842709d604c4248884503961e7c982885111d6) (ReplayFast.packedGroup 6 0x150c00b900701f202140388eb322160a4402a8023009e01642708daf1bae429430086e700ca12e4480905104ae0b2413e90eb041609cc40793430f1a355c210910902d2441202ac0b72206150c0048f31002e401c07c80711d66442c057818b23761f0c9fc809f20a206d402a84e50c0205ac0e88f94816f01c47598b6f20863b4c4018055877a2baa00bc0711d66024402a910d0c32079400b818b0852061400f8033020e02b43fe84cb1b75005e05f9109221601c47598055221a150c30c8fa9220612c40048f310b46012c0f2809101be3e5407b91bb0f861f349a4885d10b639dc8829231219213ac2298017016e07c40cf90510cc60f9205bc6e705920e24142827921d5015605f910900e23acc88580091e62195c05b80b9033e41440e780f103ee01543f940b9816e01c475984c9017e4424084910b0cae002479886750a12440c7ab85a315a902de0388eb3099202fc88481092216195c29780091e62062c33a84eb0a12440c25880b70aca222402ad30d00a902de05f9109221601c4759818b0992042433a8509220612c40048f31009613ac3cc86570a5e058405c80b701e203cc87a82a326be3e5487590a50b92082c2078587033104266eb80ed022102fe0388eb3099214e42818109221a056c30980bf031619d405780b31bae044401180eb01d2138c87a90510e060d5c4ea40bf82b6186c0388eb302124434281910b017e05c40ee86751f6e41446eb8435220502fe0ad861300e23acc281853911aa02fc05780b3003e008c0c084e3075e2baa05fc15b00e23acc084910d0a0614e488580910992067c0ba9051039e02fc271816d1bae03a4088416d8dce0b240278f73006e0a4413e820721d609cc1ec820c817f196c0048f31083e10b42199103220a168c24f85c7017d056e0388eb30212443428185392216002479888911f5248c4270819f2206441420f90510b46127c2424109812218640f2872904b101c60389051013f027c885407180e200240ae4071a2160024798816d08664aec88185a300e2488c913815b0b863e5408490071346523c4044109a4ca02440ee872480e305b40048f31002a062c0c8900703ba492c084842900e2060a084d04724960244018801f0212041c2f08381219105b6004820f220607040b6420fa20a442c7ca849f041d084639e910e841f44140048f310b46172c1079021018e309c3ec88ab0be9083e2d182ba835f3a0492b88a682db441488580091e62442400a818b0322401c7ca81af221a195c0b641af8c32150c31c925882db14b40ec81ae82b70024798910b02b613f488185a3249601c430080091e6218647ca900703a220820b4c50302b715042b840e381d2038c6eb813f900e3aca098c0e102850446883910b026244246eb84bf00123cc401e81108263442c6eb85390ae20024798803d09fa440c25c811180ee1e7c081d30500ab3a047ca404189d62f2200ac0091e62083c00a815b2212002479880430082442c02a842d008a040c6eb80ff117223cc27587a125a6044c2cf8f3b0522024c189869d0819040e95d801481a710b474e9230808b1294022910480ab010400a80091e62010c884910b220e13bc09884bf01fd010600a910900123cc402180411bae015488384ef01fe08cc260879c80ab01046eb801502b6442407380091e62010c049801124964414119846301fe1e7c982805520a20a9c069910d05823e52069c00901ce024c008924b220a118c3d4888d0a5a10b4048813f04aa040a02ad109002a199c06940418bd2005421f910901ce0024798805502a241447ca8041220a14b40889107085a05b4008816882db072c021821117ca13ac31d41698122056c88480e70cbe44342a18255200e05a42ab82a682d3019c0048f3100860274a3381690592274488041118a5a019c0738043010613bc213809d0f2e1ebc3d587c7261a1e3442881111ac20c4426885cd0ba219e4a034041802a05448288f95039644240048f310b8a1024886924b0cbe441c2778210802b442407391030fc2260c6eb87b10fea0054258910b02a241447ca86670c950056884910313061eac42887af0f8e1f846eb84f300123cc4021809302da442c00a85a10692044419e91050812492c5b091070a3e05441cc8cc9157a18dc0dd804122190cf64c187af10ae4cac3d584f3010601ac1ba842103b60cf422a87850ebe08ac369831121850d260048f31041f03dc7ca401593061ebc3e380e700861acc00a811282db260c3d787c701ce168c8dd80150d65056e88480e700123cc402183492216056c88184b10b46260c35987af002a05b20adc34922161cc488480091e62010c0ad910709de14ac2b384bf0261056e107842b0692442c398910900123cc4021804502b6443432b852f0ace40442758dd72462015474e415b869200240ad820f008a10ac098809100123cc402188b901fe13ac91886cf020718040819006841f0d2488587312212039c0048f310086024c88284a50a5a159c27584ef220e0244216837120a2110c82186cf0fda3c5480385bb0c02083c6eb810308c5083e216842f041d110e88491050a5a442c2528731221a195c2b5836386c622121b8c52d00123cc402184a50ace13bc88384eb01ce198c47f888b0fea07dc40681cf200e1b3c88643498e62442407380091e62010c1a483710b86))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc032910300e2013c884865f01e2004488385330ad22224986807d9ac20b042e184592209019603880151d66013c884865f0022441c04b806480e301c404f80091e6201f4881804b0022441c0278533039e02246eb80e9109501c64038070813f027c2e180ad1bae02dc7a99104816f065402740ad80e600240f48156813f3e540048f311ac2027c6eb82ed027d027e92a87a5017a0024798807d2206012c0398077272e24a488780938a76239a03ec1e900124aec0ab4055a576440a027c09f221a013c02a807d002a04fc119409191f62c8c40e407d80aa443402791050a7a15dc03e91030942084203ed10d0a7a15c4289807080ab44340048f3100aa01f46eb803d01d201dc3d087ad012214f42b884eb0a2609da048c0091e62443403e8dd7007a03a403b879f27f24c140089107009e4414298806b011200547598f9501ee072c98a8871012207940f3900722020f249a7409181160044883853100d6022443882c9139101f695d8054802b0024798819300290156071805480cb201c6eb405580ca14f40089107009e44142988427220601543f887d100123cc403580890e324dec1648f9501ee4c5403e808b01be1a6c0f29101200e0f1c9a0407d80ca01c61828eb280cb0044883804f220a14c4213910300aa221c032848b00d6022488480f109da3b1439c87310d5e0024798804b0022441c164854b0e5e1b9c0e1868d1ee901960089107009e4414213885f00ab21540048f310096004488380550182442202ac85509da20ca027c5db0a8e124c0119147002e44242e29103178648a46eb84b50385005e2a383cf0aed00460088eb3009e41440048f310326005416e8c928023013c8288017221a073c03285032212005c286850b0022440c048818b00aa01c43cf8d571bae16fc3cc405580fa015200bc07d220a3e7c00b4091809e4144078910d016e197c0fb407d809e41440328503221213ac0048f310022440c0569007010a07240c680b90176024c03e80910592037c0f3910105aa0b3c87a86f90546277414440bb80123cc40279051015a401c0c681c9010a024c03e80650a06442428584eb0022440c0488973037e0ec405c82c901be079c88082d50df2486a05cc49d0a5a01ac07893b70efa5222056c0650a1a142c0d5807d0122024c0f280df0c3210a40f8801f015a0fa40bc409380ca140c884801122061274296804f20a203c4275910d0cbe1594444932b012501f6032850322120044881849d0a5a013c82880f109d6150c886865f06c61592032c04f20a2004488180091e62324c88480f100ca036c2948543221a02dc0e7865f03ee062c0c68675015e401c6eb801f1aae060c3cf86010c8501966499109009e41440089103002e0024798807d00ca170c2ed91051f2a14b424e906b24ae3582032c05500ca375c7b986750316324c884852d00d601f4027905101e200247988255200e0bc407c862b0caa13940f3910104261be4875406599264424296801122061084035806500fa18d4027905101e20024798804b0992355c3e7879f10ba4fe40ed875f04aa401c04280f90392063447a816b269e1e149058583061e19dc948407d809e4144649910901e20044881910d039e197c05b81f703f2062c33a8dd7096a01f410f40b78fde01c402a801122061fcc995910d012706540ed40658022440c24e8054809f013c75980650a72140c2b84065a212024c02a8f950a5a024c1a48011220602dc6eb8d570f3e4c149a180ed00ca0b04886825504ae401c164808503a24cb205bc151002d024e0089103002e01c43cf8d57028501c62e180112206005c42e930503b644142ed833f2219013e00b8151009e024c0089103002e375c07080710866176c886833f24aa1e949cb838d221d01c66eb85c30022440c0048f31220a24a4262879f10ba4c1483580c705d1013e008801702a2013c9258928809f002400b80111e62013c803819102a2375c881804b01fe13ac0e9404f8106005c0048f311f2a03dc19d910d03b2013c3dc82c92496441408c85cf026245c2027cf95067644340048f3101ee00448819109009e01569259104809f127429680458582173c3ec886720d5004600b80091e6201147598011249644140ea9109002a039c0c9819120a2401c0a88dd7046613143cf8f9506be0cec886404580b614240578b6f085a11a451487fe802f00240388eb3016e013c02280172206142406940178172062c00b900700aa44340048f3101f2442c8dd81030f8502e60388eb3016e013c02a910d2216002479880af0a06142488491030962195c2d180b90be617247ca40b980123cc408188a4808b01c475980b7009e0154886910b00123cc488285c7008a02bc27585030a12442488181db1f7e24c2022c055221a442c88285c7016e00247988017200e03e40388eb30316069c88180fb038244240228b60816f015488680711d66442c2648dd70222042407580e9221243d482885390a0605a488284ad016e06d40d987470ae902de2e380091e623edc88185a30576229a02ac05500e23acc28491030a064424275910b00123cc405b91051262214c42e8e771f2902de219838d0edd01562a180091e62005c80380f900e23acc88580b72206015405980b11ee6062c0118dd72376106427087c3017618043ca405580123cc405b91030096) (q (ReplayFast.packedGroup 6 0xf0c659410996a626a41e18c42820710fc1e080a3162a1b8c49d870d0de21c543b3877b16fe17a431a810318963484659830d0ec649c42be8899280e20b43358a8504521c4a081cb5301c61d8418683c313722d041d781011a462b7c339941f1496501a080cf7108fe33ac3398e0a81c7310c200826081471b8c9fe83b50e1a0d7464680e314d625544f194470202213c00f853f05fe0ed46ad81790146255a080c35d0a7e4ff43e940ff8b66119a07dc6e11ada29ac29140f98e92371207bc0ab165a304458a40dd8cfa1bfc01184651402295c09e930312f2037427040f58e3a2762079c36b122103c638682c481db37dc3b28e048067162c01982870eba156475a40eb864e04ac32985bc81cf16ac5bf40e58a4651ba071c2ff17ad03866cc84a11b35034e849908b094636f2063c071090503067808e7e817f1c743c8864f110502f62ab84fb12f607b205dd3e7163502e625784bb239902de61f86a6816308bc11b81911c2102b60a6853713f6025404ec0ab27ed01f63c582390962000a038c0710e0e18a4a13807d04863c7438a809d066a2a9204fd181224e3f7c84991c111d238da04ec07d00e218a438394270d9a027c04e8061048200b41cb8790813f18a403e80710e0e509c36682431e3a282c38a92bd0ffa1b8c04f87790751027e10b8906813b1474292407d8e2a01f404e817f011a1b8c348409d8c521c1c03e9427154a1c4c3bc88ee812f2c24579822d165d01f61cb807d0f21024e002815680fb1c1c314807680f7188c5cf4077803a4f2437a40718c520ebc58f406b8c56209a033c2e706cd019601a8023049101561658a16809f1c34025ca5d1dde15b40308fe2808b0df42c240438e363b3a020c78114bd00f658a877d1639005e3b982a117fd0056138881f191100460f28450801303340f2810b006d000600a8dd70002005c8818009097612d48878093221100260048f31002a375c01e807b0022441c02080172206108c0048f31002a375c01e87a110aa20ca020c0410022441c00b9103084600546eb80ed096a13b441a85d2802f00042159067000203d400a8dd70002004488380091e62443c02191090a760f147ca88311d66038402284c32216005c3d1910d09d614cc0ec833f06121f4480392ed033901160048f3101ee443c6e080151bae22e43cf930502763ec40ec81d680873e5400a8dd7221e13040048f31007a03b403b879f260a000461381d9221a17140ae4015a576002479891030022441c021910909da005488585a30962011466288070a3d01168818011220e010c8848015221612c40048f310096168c4d6860109da00047fb8f5710ee332200ac01507e1010e00a905102a24aec7ca910b2206010c98e90a5027e002479880f700ce004488384230096022402787890fa20112027c011220e108c27880091e62168c025805508ae03dc1158115009e1f0a02ac0091e62214c027d305008b3a04886873d2475010e02180091e62442c88185a30022441c211804b000214ec00a9051221e370425b88071d6613c4229885310b24c143e48e811346443480381e110362f6491d870705fa4154292404380123cc488591030b46004488384230096000429d801520a2062c7ca87a3245603dc27586310e0e044c29287cd03664e5442d910f096e114a000d105002a41447ca80450002172c0a8910a800301147ca91050002443400a905100123cc40a8910b035e0152000d1050022441c7ca8001009e1f4443988ed0c021f5c42687ad25da005482881e1001643ac02180650ef244040359007030607c400f8033075604b2035c2d307e607441e840438316010c03590068087062c00a905100123cc4046819f0e9e3acc87a804301ca0272035c01520a2078400590eb00123cc407b93230e2d019600a881b20a1013e8828f9500123cc407b82c110123ec488690072202023426540459f2a4414008910700123cc46eb803d008a019402789a680cb375c0359104808b01146eb80011f2a44142e185cf221a0194035c233095e03148874065802a41440f080091e6200f40089107220a019488480ed00ee1e7c428806b11d90196882801520a20044883924117b2180428988ed0db23aca022c0091e62375c01e80011f2a03dc0089107220a109c298801520a2440c494804500ca44342e180712212490430088ed10ea215c4194071802a41440f08011220e355c3cf8851073201ae3008bfa80cb012c835804f90c6219c92a87a9140a309a000cf95000201060209108800313ac0048f3101ee00448839105084e01ac00a9051011213bc2768eb32206016c4018b6f049e062c0da900703a2013c07680f31bae43d40a882a30562442c87590a50b9600041059188809f07440048f3101ee441400a90510022441c02787d1261a4bb41f6816b0592180c88681e10a9613d2027c1d10a9a002479880f70022441c882853100d600548288089184e0b042e5910d221607840a88dd7046600f403b82ad02021e7a00ac0091e62013c0e7807122120054078865f1d660194881807d09d6200c0c581f70fe64c3404b81a52209025e0389109002a3acc032910300fa13ac401805b01620ef400891070856057c235862f288d01f67ca8071009e442432f80f1039e025c03e930d0fe64fc203ec0091e6203dc032910300fa013a04bc0091e62) (ReplayFast.packedGroup 6 0x52c0a380ad06e5050e2ec930a8253121c0038479063e1dac2fe887b26161da439f873b0e2a1c7402f86e30da2028c003817102ea27ec27388070fbe48a202ac3ad062e49444a9843100a9017e43d812901563b3c3b4805f0e7e1dec37186d10ed6028c00385ff0bfa119c4df92bb028620bc0ab4143815610fc0a3895d028605741a7817682bb416c1fe90fc82873e0c1fe8fb482531da402f873f10f64c7c371876b233e00348d891691f8a14d42da87370296173c0ec8521085a383c18a8337234e050c0448bba80bf1da4371876b02ba00342da814b00be119c2908e0f09d61c1c4df83370252051c3bb901f20ee14642d48edc82bb1dac3b486e30bfe17f423389bf10f610fc36880a3000e25743b4873f10f602ac0bb8ecf000e1de408a815d0d060fd483641778f022cb20bad19701561da43b580070ef61cfc8bb83fd210a077c553847882e30b0c4ae416d877a1dc454a416b8d6226ea0b4ca6b11b500c6018802b05a20b620b2c2b9036e294a0afc02d003a09020adc71d12ca1b1a0a1c8e1000104fe2278646825b09ec02741038bda1eda069c0e5169a2d543db8b568097013c37184f7009e17fc26c86e30e0a170c02580d301ca0f7408186a50eb224342d286e30e0a1a943b481550eb2243433585c3009617a40a1812d061a1b8c3a287050d4a19ac3ab878112822d345ab844b03d61c7c5a5813f16a1050e3c08b20827f20dc4fa412d8f022c2c5a68b210afa1962081c43f0b86012c2f49099070a1c543c08b0b169a2d5c5908b590afa49c4339889702ed034e02785ff09b2170c02786e30e0a0f740728ecf0bd21da438a81a106d6054c0aa814d01a604043af8123025a298c5378a79061a15f43398bef0eaa10fc41686ad0452040a096c75f03e62c2c5a68b59061a0bba091cb2103e62992081ca63150a29a2080cb5703e629da069c07306b21da41b5804f087e3edc069847f163229dc5988aad1705034e82b8db3133e1d04834878105ed01ce17280d2809f2e8c09f8b1d009e04340808a7b0796040c0918b35061a0e1c7428b910ec601cc5c389eb02b643642f5857d1232223c44c8c29113620b45d393fb17862eac5b684970db611fc32f85d7069e050c76785792241048e1e584dd168e02ac027810d027e2c745d18e8517d2057a081c3cb0206040453d8ba3025a07a41e583b5027e2c74027810d12e2170c1bd8b35061a1d8c1c388d912c2105c20e8b47170e0f041f190d90afa420c4148b6d028615e402b888f1102151409188390e4e0f4c75686e9175904b61e5812d06d625840adcb8707963a14080804f027e1dac0a38b6d0286048c5bc85791302112c842412d879604fc58e8ba3009e04344b88045166a4fec415889700e62e1c86c810282030f2c0808b4712e207fa080cba3077204fc58e830f02022de40c5804f021a2e8c0928b871d0a0e1c5c885eb21b2225444c876910da21f441686d106662db422581232412131c5d586df174e08b419584fa820304fc58e87db168e0c3c318804f021a2e8c0928b8702b604b41db932902023a145d683c117224364447921f10723134583415b974604fc58e804f021a1f6c0928b87168e38fc0ad8b9082bf2e1c71f8b9082bb0c7c102404f809e01ce5d1878112c22d6a027cb87027e2c745d18b6d02ba2e445248b5b00e629ec08790d9112a2264436887d105a05a45a38d2706d602ac3b481430da22de4091857908963fd47a69209160e119c0278baa828704fc58e8a7b170e043c5c88ba321b222644168169168e223c94b815f17362db44638b0702ca050c5d64169827e2c744b888d909ba0dac9fd8b3482cb2e8c09f8b1d021e436444c882d111e20e444a88d3102e07d41378d27174e3ab41b580ab0ed22f0c59a86d117561d8c1a5821c82bf04fc58e8ba312e24dbc70d8161168e206446c830b1189050e5c88b87174604fc58e8a7b021e4364447889b0afa2db42f8872117561edc9598ba70c6a18dc33e877b07262e6a039ca4916b60edc0ae8b91170e2e8c5b685f104060e1c3b481430da22de4091844b1b56225443684c700e6055a0aecba302b73a141dc41439fe20e5209fcba3000e0ee209dc0ab10d1031e0638a3e826f07340dc408780d2021a098c6d50fcd04b60558a5a82570ef45ea4119864a07c208ac3f70d25044e030824482230184468410b821e15fc0b2828d1c763e02084c2251049040e7428b9082030e1c9c840fb8c5e2ef409b8ec30d3e1572072cb6501ca028c15440e5870e3512051d0990385012e36f870501f6177c072845d0095002637180a30e1a03dc00485df1ada15b449d842b0a450026371876912764c2c0048b6502021bc462586e3127634843b180a3148a2dfc2f6857d0ece1dec23c814d03c6040c9e78915047a042c456410396fe312c58a8ab70e1a10fc780940709f219ac57380b705c211a2080c6e3162a24ec0718b7f02021d7c3b08c4282032d045b2893b156e1c540808673174104065c5857d17de372c21f8825138a4f3a071c6e30de100265b286e3162a1da43bc8ab700121bc45bf8b9f0c6a24ec3b385e902aa1a5c080843f0ec2038a080c7150c6a1a5c21f8101171500260518b150dc61da449d8c8d0782040c9e78915045208f433f87670bd217fc0a68b7f0ef618d40048cfd102209fc5a08c1926a6209444d81091896))) (q (ReplayFast.packedGroup 6 0x293c0ce871b17122e4c5b88131172d014e4038052833b293c006868d008e2da438d85fd0d521e4401ac71d001a3e4c54f803515210666111896d051d065623f919283271c1c51741859a521e0465541818dfa46020aec77d17250446528811116d9051e7d39420822304445234115937a1e0451a4111870e028a076c0ed1c05034664082eb052e42da067c8050f21025e055836b0ed21dec04b871b01461b8c39f87150e3e017c807815d0835017e1b5876b0bd21da4368800d0ab617f402f4097830a2a843bd836b0ed6025c2fe8655100a044452c409786d625d404b80cf11b2033c0c0820112ea025c4e38c03022a02ac06886410dca41643bd8a7f0bd218d403fc04f0efa2e2c5cf807f17422dfc55b8a1881a3033c0c0820112ea025c3c840cf92ea300c368811506d600343b585e90325025e6018115030202ac1b5800d011a00b400e802b005e022c06780d11e32097c1939229092606543b5937908ea051c062862b07aa40f40c283bd01461b8c8138096832b007491480cf015600b412f80d1005e00ac08a818106d60034101900f026a15dc320826b08d2049c1c189171316043c4d0418186d6003408a81810ed61da44ba85e90da2064e0c280a30e2a1b8c38d805f8326017c58d8b11161e273c58b405f86da017a0c9c36b0ed21b44055818d96522c9c59789cf166506160068c1b01ed06061b5876906d6105c1da8c08812f1dcc055836b024e149c0bb861d012d05f60bb8127012d04561b5855a820b2e0c5988b1914ee27f427c40fb8e12507c54540f187ce359c38a836919f903ae5268c8e81bb14f45684089876a03c2042c60b0539020e56d860d1acd0206040893f0f02256a040c0dd01d6001c82c8081010a020c74283870bfe02244ca8a1d13a628242be88d9136a24ac41e884111261fac5468dab1e4628dc4f681bd1245022682c85ff070e3a140408089116a210c07d892b11b2041207dc089115e227c4498993131e26442c18637151a1b6c07d8998820b0224457889f112626bc4d989ab0afe18dc54686db136e03ee5e18966811302140448e7b241a280a075c0dd14663a1451185830102021404480070c122c5445a8843125607fc5a040dd81ba003449940dd81ba243c042808305ae258407d892b135e043c79187e901d503ee042808310821fac791894e81d73a141c386cb135626bc08289b281bb00341db829b283d01fe0068b148017002c30740358e6a1252019c07f0e063d6c7d180330ef2145a019c04700fe1af43818f79006a1aa42fc90590e421c545b580fb01ba00cc07540fb8bf227fa03fc0470b1617e482c899d02fa1dc407d862f008e277c3b3807f151503ee2fc87670e66011c4ce80fb0f8a0604624811483031de47ad417d808e2674a2387e481d717ec2c5803701d622b46f84175a70e0b1a01ac0350e061a24140817482ef2fb455984b5082105d64fc86fa82e32c549a98b4082bb07844e441438432085c3c3926c82531d7c3b18b3082471054508411da1ba435424e90e6822b19443bd4053858e014c12341139e523cbc2588f2c82230ed4201403180623c0a082c5ed1b4903ce2ea825081a714dc0e140ad9b3a40cc254902e81430ebc56d8ad71ace0794005409b96b229e40f98ba080df048c596400d800e1fdc006804e80371524212400d870a006c98e876b003621ec0a8800d014649442fe810502964c2c1a1831b00de4aec1a38775100e153443f830700a901be78284390ef50156536855714e5006e43d801b00aa2f4476782150141015600d88150ed617f400d811d137e1da43718467001a153443d80a3261602b402a401b890e006c0038ac116fd0156006854d014621ec29b80ab1d9e1dac2ff8127164d006e3b5887b003617f4985401b8b3e1da4371887b01a6015439f8ecf0035015618a852125c60de200dc59f000e1da437180d300aa119c383938901e600342a6887b01461c5438e83a1022a006c6d4811306f1006e2cf9389022a0b64233809b1c220ca40ab831f105e3a4427a826d19fa08dc1178d5f02fa006c03781110516320208ac59f08ce1dac2f4852106720cdc2a880f90eee4b3428c8143045e0a5c64040f38b3e1da437180d308ce1c1c02a800d10f61dac05180070e7e1c5438e83a10bfa02ac2cf84670ed617a43b4809b00be04a408a817d09ae0a2c23680f300b612a40a181131a85050e57d8b030f6e2c0208ac77b247e0454341878107862d02094c76b0bd2167c02f80ab0136119c21f882f02ae043429087370b5a0c2c19c83370aa2135c44788970eee4b344fe92970a3204a40a18d43071612a41fe90f882872834530412986a20d3c472858114822c12069c00d0a9a1da4371887b0ed6028c29b80ab1d9e17f4056c12701372cbc59881031651017e0698b4e801b1da439e887b01461dac02f80ad228e00340558ecf000e026c055812702ee2c8204dc76b015a05440a58807185a050c18d809b02523c141dd81c481371dac0a58775013504a63b5814b0ed2054440381bb0472028c02f887b015a451c00680ab0bfe17f476786e30da217a443f812882874c741a141298252139c1b04129953a2a6454d843715450036094800c815b017c43d87690ed6028c38e80ad01560c5400681430253052c29b40ad8ed21cfc38e805f10f61dac05180071d9e04a418b8c2d0286) (q (ReplayFast.packedGroup 6 0x52c0a888071d0d02de34680b7170a070c062836b17421df4742804f171e21ec0818ba8818b02dc5c2868d03862dd482c85e9089e03145788e85070e2b8443d810315dd03160068b1b0336133c5a28229025a0eca05bc905174101fe110826280cf1d6c825900517e1002e16b80d3070e002c1ef806704a5002e4b083872712002c0049059018a18d406985e9016e01fc07240d5833e1d12005c1c3018a2f6482c80d3228e0c7c0068203070e25840a8876908ce1b9429b800b0156090c767817c818b034c062877b08161da44f38921063e1e4437240c581a602dc004898d0a921dec20580d50ed241640a88d2d13ce0994062804f01ca1df40938b2c81ab1dec205876920b2034c368840701aa002434f87770b66013c07293890efa2dcc5c58b9f0f062dfa06ac6e508ce16cc94040d3863e1cb406989e70ef61cac20392eb01a9034e396831f01a603d412f802d138d03d6361945081a7034c1be914281a70c7c07a871b012e2a842b989c720b20034016801d00563a641c383270ed22f0c1ea86c102a2034a07ac72d063e101c975854b01ab003406f8f1b122502de39080b681a3320406887b31d9902de16b84db0e2a1b5c18f89210e5101762a2802e8097251c0b8402f801a0f5c274401996d21e42004c05d00321b8c0048767127600ba004c00d0dc61da402580b706fe002205bc6e3104e02dc33e8769070a005205bc6e30e1a1a9c77a823b002a04a4282815880971b8c386811f1952012c1d780151ef20dbc33e84b280971b8c08f8939001100be398878100962d3a00ac3af02ea00543ac867f0e3a00bc302877a805f0ebc1d388270e1a1b8c38f8c8d07461de42a7865508e2064c019904f0c660b1c11e823e802b0054371893a802b05d40b483eb0b5e05a41f5871b002a19c46a38790802b1b8c77a870d00321a9c0b4871d18060fac21f8229016e0ebc3a580f50a9e1814185802f05c20dbc1028ad901aa067400a402f805e1bc423441698e3e1dec1d78c490e1a1b8c05b86a700221afc1d28169053e2f5a008c0dd002105d6413808502fe05d40d3417f904e1d640bf90290c1a1dea0bfc6e3075e1d641d3871d0cfe1d5c40883eb0ef2153c255847102fe08d446b41a78dc63bd421f870d0d4e08a440883af1ef21d9c601819d8bd206740d384cf035e29c20d3c731034e2c520bac97513e60e749bf41378c9e1dea057ca8b13ae0084057817482531c3433e82830435038e1bf89cc80bb1b8c02cc93b15b204dc38a893900b210fc38d80e30e6200343b38c03033a017402581290afa2c5409784f9035d04de17d871b171604dc3c08ca0826f0bec49c800d0e2a1d9c2f48c0300b210fc0718b2916222dec5c78afb169e0c3433989b9069a29c40978b3e82531cc402581290afa2c5455b8ba1179e2e7a02ec7311652012c59640599276039438286a50d5a00340af88cf115a016495e871b092e1d5c02e81ab07c21da41c381530f2201cc24681bb031e04dc0d7c731009629ca09bca71169e07cc5c54111839a0b3c09b87f5022106ae38292bb001a1ab435287571e9d069e0258b10834b07ec07241a1860603920cecb7f0e62012c5bd4091895e1284715405d80ba02420cbd11d1162379a048c00d15c902060408090827702046c0411181021ef2078c0812591017e04082f48007003458981a10cda017c001800d11ba03c408885fd12120c34623878118490446078800d000623740d081110daa069487088cb105a04ec1b58a11165504ee088819d2616003400188dd0d1a090c0d0805f1712156c23f90c1020604ea078d42f00061a340068a4f032e090c05588dd022206740d086d521c2232c416832f0616006c9a98765218211fc9c480f118cd06960018afc832f003400188dd0ed20dac08881a10daa06745278715032e232c416868d04860cbc185801b21be11fc49d8b8883432e5c0cec71b149d06163af8bf6822b08b4a008a8480bf000c0888a4f001a1a3482c824311ba04540d2805f019a036c18f83e31106451c0c2841b0eca0df40aa8ecf1efe42f20c2c73f0e821da486f90e902aa12a46e8405f949e000c02f871d0309065e51c8b98830b244c8078790822b0d4c527405f9d0a2f9a001ca4f000600669fe871d0e3e037c18f83e31ab5000e5278715033a487c0cb819d0006293c90f811503420c7c384871b02221a3400c931f1f6e37643a5805f257603ac0c28b9281d72fd43b2869480330444527871b003200cc9858003100e17fc55740198006293c0ce921f0e360034346801913c241e200cca4f022a0684246831f0e360444346805f01d606945c98111089e17c400c41a58daa2e5a00cc925003206160f98b50803341c43b290868007293c0ce921f022a0684246831f01b61c24088868d030a00640cb81a50006113c07541a5801a1c2490f801913d6304c24787750e822f74163401986de006413385ff1ab10616527819d243e04540d0848d063e036c38d8111001a1a3498f81851ffa0dbc7a282d920e64aec1258196830b293c0ce921f022a06841d788b3008e0c7c38d8185032f2b8c3c08ab0830b04440d281970daa06120d2c111263e32b46978d2b1a3a040c23f81f30bde34346a485b52121065e21f811113de069465581971935069621f89ef02221e0469481971a3506863c88a4e833f1d9429b419d8222) (ReplayFast.packedGroup 6 0x12400c8715243616542bd824312761cfc368802100fa11b402d808b048631fc6a184ad08b6070a031c71b0bfa00d402a8009001a11e4024801912761cfc36893890e3a00840a4806d0bc61c544f080e5001a090c90d8063024201e403ec57b0bba05ac0be808a80c7090c072907913d641cc24a85e302ea15ec045402180aa1c6c00680210bf2162c01a84790bc6012639a8c0a8043015400780210dee0c7c4ac8478804300842ad403191b621841ad924d064d00862ff800f0e2a018c67e848d038e033402e871b2616015400180090ece284c2cb873d0e7e00c451d807d0e860082018c6d101ca003421f92bb1e0200c418c80050cd21a542db80c1024a05fc08d804913be204c1038291087a01bc04d8355010e35d46bf81671af9018e2ff876700aa165c007800900c616442c7818900fa4aec0bf800480fb163c3b3871b261600240068a3b00421c1c1b7862d19fe3d5c60983bf05a2059415590ee80430394006873d034a19d40a4931d24520c1c2e0811d00421dc43ba8ab50271018e2ff87670e364c2c03185bd0e7a05240d24063801e015400685ff18fa22cc4ef87670b2e1b441b583c10e364c2c072800300121cc421f92bb0062001408680c110d60dbc1df82910e7e0af428980630cd210f434a8779025a026c037807d0126082404340939f16358c04983fb0c0637fc7c680f08127391c7218e35055e363a043c8df007e4ea43cf87a10ff208c44bb8711099a021a03ec695015a05640a184cd11be04ec0804057895e024202ac71d1fd60bec82c87650e7e1f4c06740519e0211b2015c243100e119c072814b060e04e4273805521a5003e38a800f014e015c004871b001a039405f930b0126090c015831f12fe12343278e0708ce12f4310811d100e48a4028862b00f900ae049800f001202bc0158c7d030d02be2c6802b80561e4203ec07d0271024e2ff871f01261c7401580de813b06ec0c78a6114ea29dc531818514e1024e38d8715001e029c05f930b01ca015c057871d00120034066831f12fe12343278e071106119c312877b0c42024c533862b0b2e1d9412180b30cca0254028830714e229b449680f714ea04c453b4095812a03541b989fb013902fe00681a6814f00341eb8d7681271da43b38009001e119c38d80779276019e985813480570024007846700ae1c6c006802d003a00ac81293ad064e09d407e801381ca48a404b80d50349003e00487070c5201dc0338a930c52015c38a800d017e0efc39e87910ece1da418f848d0c9e18840a6800f0025022e57c8b0515fe1d4458040678c521c1c1c780bf00ae0024006870704861c6c7678629071e2a4c05783bf00ce0c7c24688370cca3414053887e80cf1c1c38f8629071e1c7406f405780ae18a490f84d70e1202bc38e871b00ce0e3c767871f01261d2c06f8629243e0c7c4bf848d0c9e05ec30f80fb263a022a07dc2bd01521992049c6290e120e3c0728a93288a003490f86ef0e36125c38e80f30a9e1cfc15a848d0c9e1d9c3b48155029a0d6426f824b0cc229ca033c74100ae2a4c3149445001a487c377871b09ae125c05787150e7a019a045c00d0f26024a033c71b01ca18a490f87090e3a002438f87670ed21bc40aa814d02a61c8c06f848d0c9e18842648bdb0a06063c15e822914ea02dc16d894a80af03f4033871b001a067c02b40678e2a002438d800d0fc61634313897f0faa3afc30f80670b71015e004846701ca02bc38a800d00ae409c46d808b1aee4c7407d848d0f2103ee0048bb501921cfc04b8f771b85022e0578a55057203ea02bc00908ce02bc0b8808b100e2ed40d287650f220c7c0ab873f094e015a0b8c009057a1cfc3b38769026b05545da40af8e3a023c057877b0c9e05c2064c0d5155d02be38a89df0b1a486c4eb80210e36164c2a883cd0b32166c047871d00120034364912b019202bc90f8629152604d415580e508da21fc39e87670ed205540c78a7114de29e453a8bf314ed02be38a89df0b26486c4eb808f0d921de489580210e3615441e687090b1a16640048d7708de18843ba862b015e1cfc3a09229176907263248002838742bc75582952171050e58a8f811681031e23f80e480c30ebc00a8b6900e2218446d8143018e00dc05480610a3d07061f581bf877a3fbc3c841bd8132039422680bc81070f9c3bd83690e360c7400683af2052005441386390106089c0c14133826606e609b80de836f1aec00141b58e1e201c98e81b51e4e304a0dac8070eea4fa455a41b395ba000a0d7c47b08fa2e3200cc00d008e00620d5cd31001234da0d3c5e7033f1cd47dc419d889603920c9c3db201105fe2d88b7c81c31b0c362401380260712048c17f0122180c0704091812238d20bfce25094238ba009c3b1002505f60be817f03260a4c86784ad21a9064e8a484ad05f105fe0be84b909460be414990dc82fb05fc0be82931bea127c6f7417f9b8e0a4c6f6417582d605d40bf8dc7053235320bfc17d0532355424f8d4e82fb372424f8dce82eb05d425c84a3159e43720bac9cb095a433c14c8ee6823b04740ba90d3093e436a0bac4a50962433a0b8c2e301bd05a6010801f0046057608f83271205056621d8d9e825b072c0e48d74825316ac5a6411f8042008c34540f58c52000e0ae800300122e6a001c0031729034e25480e4818b)))) (q (q (ReplayFast.packedGroup 6 0x2abc3cc814f02922512018c00100120dac0168029000a004438d800d261633f43b2831f0486039439e8031128e297c09c81f301d61e640a492bb128900c608e92bb08790006016801d001e1c6c0188a9f03c2156c03f80110e7e1cf401480050e36003400480972616028c3b58243000201a40198a1b208242fc86290b721820314077852d022100ce4a38a5f027207cc06280ea80632a849c48654805b1c6c0f28715001200ba014c01d001e0044014800b0e7e5082014c01d001e1c540028bfd07b60eac03881191ad1007600e801587be005482c401d802200749408005001a0efc6b3831d07ce004438a871f0e3650bc3b288f7018618e47a44021889a026405e401d80221cfc39e80050e2a1dd4a17871b12721d9444e921b0d524c2c07280ab001a16ac0108a9308ce035400a83ef0ef2007430887d48043004438d8005127216ac39f873d0e3a1c543ba942f0eca227490d800d04861aa498580e50e3e02ac31980e111662f4c0718655003a032407c851920e602c409c401d84861e640a880c501a22a2409c8028802b1c7c008871b0eca094a002c715001a004400a800f075e0014038802d104e1c6c39e873f00c20d1416f85190152142c018930b0de5001600a800f0e3e00b441380050c661c740dc8015001e1c7438f802d07d6037a002c0110e7e00540088709001e0ebc019873d0e3a1b8c413800d00a6039438d930b0e3e00b401380df1516078430a8097019203fc2db80050ed50056041871f01560044371871b01ca008498585ab06fe1dac2f4803508ce005400188b30e7a1b1446080d5100e03144968365158e2b345648acb158a0c2c31b89da802b004401085ab0dc600d4233837f0ed61c6c98580e501561c7400a801d0ae248a406a4035806a00842d580110dc61c243918015002216ac38486e30e460dfc38f871b0d8a2f4c3c84035810600841bf876b0b561c6c008930b01ca1c7c05586e30e1200343ba80350e7a2a4c0cc8037036a035201bc7750a323f541624035801a0044371877516d20054319402180221b8c0104011802213dc0074021801a011c5b4815a802b1c7438f81328023008401b8709005a1d2c38e854f07d604dc01b802d00421c2438e874b0a9e2a7c38a800d002a209c38d9023007200442d9930b176900460108037005a1c2438e874b0a9e2a7c81180390bd20fac5478715001a00541d7871b006203cc013830b0c6a00441d282a30ed200d40a680e52616487c1258a2b14e200fc05b8aec807f266c53b40398e36068201bc71b0042016401b8707006b1d9c3b4803500ed00de010871f0e960c0438f871507b62ff46b4900d002100d637884668063009c1d18790804f1dec1f5879080431c6c010802700621c7c49c83e7063a1c546b380c3025e0da401786171e9100c60218020804f009c384871f075e008438d871501061d0490780cb057d009e38f882700421c6c31580250e3a009c54f93690935009e050807e8043009c01081451c0d008601a83af0e12009c010945b1c0d0086006802707d600d438a88270042036c0bc8015075e1c2454f80d9019a1c6c3bd874103c2037432783a3074a18cc3ad832304d21454287874d01ca12642fb822910921e4c0c78a75006202da01ac7690ece053401383eb0ef61d0438a848d06d21c6c54f80db09320c7c0a3812f20460034004845b0486039401a80730d2e01e40378dbf06aa35e201ac2431f6e228c35c40278e3e009a018c2db12dd009e01389f501f900be0c19213020e4a22013c027005b1c540068015075e2da2013c08f011a064c180801d005a003401380090491008604284ff1bd5003e0078055006a016c3a0871b00a21d9c38e8499005e0a443b4836b0bd2008438a871f033225f4246831f038e033402e800d001205a403f80030e62039402480fd02aa05345b18073007e1de401c803101d2015c46d8036807f01cc7c585e90d2e00fc03180ef059e0fe402f81af1bde361c6b581ef1bb900fe34b803f095e128c0cb892522a240b49c6891e807f1a5c0398f8b013e026c25d80b922e61334040403186d617a4001803901d2015c0188861006f01e403e803e806317a40b4859d006e00c41038079007f0dac01f93dd0f421e9c3fc88230462019425d86d5020901960cb8181059a0bca01cc063012203bc0cb8ae91b22368c71b8d630071016e02887690ece003438d8009001e008401a871502d201240334051806a0154007871d12fa0c7c006871b0012008438a816900fe1cfc072930b24521cf40248aaf0eca0252024c00d00a100be3b3876902aa1da41b587670bd2003438d8009001e008401a87150092486c03f805500061cc4072930b02a6053402d80d500e603f42b7897d005e123461c809d0a2a2c7c1df818b00ca116c03cc079095e128c86b407d84160824876405780ae128c2234079a19e12ec86f406580c603bc03281af1b9237bc71784cd088901960778f8b01021a5c3bc8091032e2ba46c88da31ac61e3a031c0ed1bf612846fe405b9e020b64236856302b90126190806502c60c9c3458902806b015438d800d0bfa00d423c80490bc6018c004800d0e3617f401a80e500aa11e4024893b0da24e24010800f000616542a9871500b6053c40381bb176e2514036ca6f14f229d43428a7280b71c6c2fe803501ca0154004800d08f2) (q (ReplayFast.packedGroup 5 0x1c54460800d16d21efc38484670e3e1c6c76786d1002600540fe81b103460c7c3288aa10a8e06fc00c801f0046047c2ce875d07360b1498e81a50eca049c0c6401981ca48a437981a507061a1c3b280d502ee049c1964013801e00041d8800500d6051438a88c1001a00245b487bf004a119c38f871b035a0294328930b0de6004c92f82a303810056000801b001e0094004800500d6051407e87150e3605cc00a80230242047c0dd816f003216745418cfc802b000400d800f07620034004800516d200940a284670e3e1c6c07280150ca248a498581a50d6a0ffc06a401b8036039c3c080148037002400a80010e361cc400d921f0b3e119c05580e50f02104c00e81ab06fe1aa498581951a3d00765cf86a902062e2a00dc0ab0022039400480150da2003400d8781162a2d044a3813f173900560008011001a002400a83bd16d20074026804500a1007600a870900020ef4a0f80030fc6487c00880e50da22d3400e87150042320c1268cb4804315fc3a88b58803b00245aa401580220024002801b002a007401087150782003452f80ab0da200a487088cb105a012c58586d1001a297c87088cb105a232444b80ab01ca0cbc3a98a8d025100a662d8bf9179632ec187810926a50086002801500122d54002801b002a002438a801d0022003452f86d121c2230c466802117d602ec5d740218022001400d800d01560024368801514be007487088cb105a25043bd871f01ca4d4c5df81850ca2315a00ec71b16ad006e4af8000800b00044af800e8003000400680211555000600d801d001e00040388029000a00245aa8af714d22d4c0de8b4a8043006c00e800f000201c40028011001203940158a6515e62cbc5968021164900ae3688bb30cda045454b401b803a003c00080710052001400886d10e3600340048b7716062cc45d28b5716320394226836d02450006014871b00f61c6c000877900564c2c00d85fd1d7100ae38d8009003a003c00083eb0e2a00bc0068779053a004439e871d01ca00141f4800300521b440168765005617fc9c482d920e64aec03684f5016203dc0208781169e2d543af863e80570394121845b02ee17fc3cc81510a3e00aa016c71b00120074007800107d61c5401780110e7a0394002800d04861dac016811d006604e2016d2bb001a004439e80e5000a0024121802908c100063bd8005003a003c01680010e2a00c438f890b0eea004439d873d0e3a002400180050da21c6c00687650662090c0728035006e04749328495108e008c4f5806d016a139c0898ea903223ffa01bc0e5245a119c12d8701087900d60048005001a251c01480408067) (ReplayFast.packedGroup 4 0x2d0400c800916fe09bc1878b9f14e619cc087840509aa0f0404b400d80321b444b080b715fe09bc116896e8013080c000801f0af2003c1db841d003e295498e80010022013c006876902ae3a140038961022e005c0af92bd0486204c35080090365005e05592c103160a44159829f24ba06a400b832b1d1e3aec73e944f1d8d00461db841d003e003c52a931d0002062c1f9804f001a383c83b8edd007601d47e2400f803600041db800f04ba0042007c01b0002007c00e8579076e10740958417000e258401081570d960094152925d036606a40118fe308d240d42658f010156003a011c3b7003a006c000801f0316050401140258036000400f801d03160224011c96108ce15e41f9802280370edc00e841720b2052c403922900360714220839f02d9008e02784e7001a008a00ec3b70039008e71390851fa6035c86940218242055a00fc3b7243e007620e80010541006e4038bb080330004003803c802f37cc6f08d8b289e367a006c00d068100560e481b6802703d4a22400f801e0ddc06991a32036180c8ce400f801e469a008c41d0eee0adc00b400fa362180c80f400d8abe0392004c6010b39000e3128002800b193400140018036003c00083b1000a00340048b69004e000400d800f004a002400880e5000a0ec4035814501fa))) (q (ReplayFast.packedGroup 3 0x448e8019012e0f044b086cb16822dfc0048a73021e41642f480071d0a2e2c2be85a7111e20e4756826901562cb41c881610ec6372c335830f123208a40018bc3027a112437f930b173e40dc26d8b37018e3522001cba112c22dfc00c8005021e000c4b080ab00321b2c5a0830f16fe1da436890590bd22cb47428b8b0afa169c0058763111e2e7c6e58bc30cde2e72005c7610ce6031c9ed4005801229ca001c00d076a25843658b4100322dfc82c85e9021e042c69380131056002c44b84170b4e0f041ef857b0afa3e040538161000600140e48a2514f9003657f876900121b2c5a0800d173a2f0c5d089610d96) (q (ReplayFast.packedGroup 1 0x1dfc5a983870002013c3be800312c21b2c5a0801900122dfc82c85e914e6043c002810b0336349c41588970b4e15f45c58015033a2dca002c0030ed2) (ReplayFast.packedGroup 0 0x804f0efa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40379 : (runProg 6 (evenMask 217) (s40379,get4 s40379 0) p40379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h20 h64 h72 h75 h76 h84 h100 h112 h119 h124 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u124 (R u121 Z3045 121) 124) 127)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s40379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z7313,(R u1 Z3 1)⟩,⟨(R u76 Z790 76),Z4554,Z7843,(R u76 Z790 76)⟩,⟨(R u64 Z1626 64),(R (R Z5356 u100 100) u112 112),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2295,Z6834,Z2295,Z2295⟩⟩,⟨⟨Z194,Z3683,Z7461,Z194⟩,⟨Z1056,Z4924,Z1056,Z1056⟩,⟨Z1776,Z5600,Z1776,Z1776⟩,⟨(R u121 Z2542 121),(R Z6915 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3903 u20 20) u84 84),Z7588,(R u65 Z418 65)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5067 u20 20) u84 84),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z1953,(R Z5725 u112 112),Z1953,Z1953⟩,⟨(R u126 Z2806 126),Z7029,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z646,(R Z4228 u112 112),Z7716,Z646⟩,⟨(R u76 Z1432 76),(R (R Z5151 u20 20) u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u57 Z2091 57),(R Z6754 u75 75),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7196 u75 75),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3547,Z7359,(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z4594 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),Z5432,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2345 u125 125),Z6854,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z271,Z3721,Z7484,Z271⟩,⟨Z1104,Z4960,Z1104,Z1104⟩,⟨Z1821,Z5620,Z1821,Z1821⟩,⟨Z2599,Z6941,Z2599,Z2599⟩⟩,⟨⟨(R u76 Z477 76),Z4088,Z7613,(R u76 Z477 76)⟩,⟨(R u121 Z1277 121),(R (R Z5089 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1973,(R Z5797 u112 112),Z1973,Z1973⟩,⟨(R u127 (R u119 Z2862 119) 127),Z7075,(R u127 (R u119 Z2862 119) 127),(R u127 (R u119 Z2862 119) 127)⟩⟩,⟨⟨Z681,Z4332,Z7750,Z681⟩,⟨(R Z1495 u125 125),(R (R (R Z5174 u20 20) u84 84) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2145,Z6775,Z2145,Z2145⟩,⟨Z3352,(R Z7227 u75 75),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7401,(R u1 Z39 1)⟩,⟨(R Z911 u84 84),(R Z4652 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1713,Z5469,Z1713,Z1713⟩,⟨Z2423,Z6874,Z2423,Z2423⟩⟩,⟨⟨(R u7 Z309 7),Z3763,Z7524,(R u7 Z309 7)⟩,⟨Z1125,(R Z4998 u100 100),Z1125,Z1125⟩,⟨Z1837,Z5644,Z1837,Z1837⟩,⟨(R u119 Z2645 119),Z6974,(R u119 Z2645 119),(R u119 Z2645 119)⟩⟩,⟨⟨Z519,(R (R Z4140 u20 20) u84 84),Z7647,Z519⟩,⟨(R Z1337 u122 122),(R (R (R Z5108 u20 20) u84 84) u112 112),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u71 Z2016 71),Z6716,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u119 Z2914 119),Z7131,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z702,(R Z4444 u112 112),Z7780,Z702⟩,⟨Z1553,(R Z5235 u100 100),Z1553,Z1553⟩,⟨(R Z2188 u122 122),Z6794,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3390,(R Z7250 u75 75),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z7428,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z4904 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1756,(R (R Z5525 u100 100) u112 112),Z1756,Z1756⟩,⟨(R u64 Z2464 64),Z6894,(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u7 Z335 7),Z3823,Z7552,(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z5025,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1919,(R (R Z5680 u100 100) u112 112),Z1919,Z1919⟩,⟨(R u124 Z2697 124),Z6999,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z599,(R (R Z4167 u20 20) u84 84),Z7688,Z599⟩,⟨(R Z1389 u123 123),(R (R (R Z5129 u20 20) u84 84) u100 100),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2048,Z6735,Z2048,Z2048⟩,⟨(R u57 Z3033 57),Z7163,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4500 u100 100),Z7813,(R u71 Z740 71)⟩,⟨(R u127 Z1588 127),(R Z5294 u112 112),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R Z2238 u75 75) u123 123),Z6813,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3446,(R Z7278 u75 75),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3506,Z7325,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4559,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,Z5369,Z1637,Z1637⟩,⟨(R (R Z2320 u46 46) u61 61),Z6840,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3691,Z7465,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R Z4930 u112 112),Z1072,Z1072⟩,⟨Z1787,Z5604,Z1787,Z1787⟩,⟨(R u121 Z2551 121),Z6924,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z3946 u112 112),Z7592,(R u65 Z431 65)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z5073 u20 20) u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z1957,(R Z5754 u112 112),Z1957,Z1957⟩,⟨(R u126 Z2813 126),(R Z7048 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z651,Z4254,Z7721,Z651⟩,⟨Z1447,(R (R Z5157 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u57 Z2102 57),(R Z6758 u75 75),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,(R Z7204 u75 75),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3568,Z7371,(R u65 Z27 65)⟩,⟨Z864,Z4602,Z864,Z864⟩,⟨(R u1 Z1678 1),Z5437,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2382 126),Z6859,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨Z292,Z3729,Z7495,Z292⟩,⟨Z1108,(R Z4979 u100 100),Z1108,Z1108⟩,⟨Z1825,Z5626,Z1825,Z1825⟩,⟨(R Z2610 u122 122),Z6951,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u76 Z481 76),Z4108,Z7618,(R u76 Z481 76)⟩,⟨Z1288,(R (R Z5093 u20 20) u84 84),Z1288,Z1288⟩,⟨Z1977,(R Z5818 u112 112),Z1977,Z1977⟩,⟨(R u127 (R u119 Z2866 119) 127),Z7087,(R u127 (R u119 Z2866 119) 127),(R u127 (R u119 Z2866 119) 127)⟩⟩,⟨⟨Z685,Z4358,Z7755,Z685⟩,⟨(R Z1499 u125 125),(R (R Z5183 u20 20) u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2160 u58 58),Z6781,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3359,(R Z7235 u75 75),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3609,Z7406,(R u1 Z43 1)⟩,⟨Z915,(R Z4659 u112 112),Z915,Z915⟩,⟨Z1720,(R Z5488 u112 112),Z1720,Z1720⟩,⟨(R u127 Z2439 127),Z6879,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 Z316 7),Z3782,Z7532,(R u7 Z316 7)⟩,⟨Z1129,(R Z5005 u112 112),Z1129,Z1129⟩,⟨Z1871,(R (R Z5656 u100 100) u112 112),Z1871,Z1871⟩,⟨(R u119 Z2652 119),Z6978,(R u119 Z2652 119),(R u119 Z2652 119)⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z4147 u20 20) u84 84),Z7660,(R u76 Z586 76)⟩,⟨Z1341,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1341,Z1341⟩,⟨(R u119 (R u71 Z2022 71) 119),Z6720,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z2923,Z7145,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z707 7),(R Z4472 u100 100),Z7785,(R u7 Z707 7)⟩,⟨Z1564,(R Z5240 u112 112),Z1564,Z1564⟩,⟨Z2196,Z6799,Z2196,Z2196⟩,⟨Z3417,(R Z7258 u75 75),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3653,Z7437,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R (R Z4908 u20 20) u84 84),Z1023,Z1023⟩,⟨(R Z1760 u100 100),(R Z5569 u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2476 u46 46),Z6898,(R Z2476 u46 46),(R Z2476 u46 46)⟩⟩,⟨⟨(R u7 Z339 7),Z3837,Z7559,(R u7 Z339 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5039 u112 112),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z1923,(R (R Z5688 u100 100) u112 112),Z1923,Z1923⟩,⟨Z2738,Z7010,Z2738,Z2738⟩⟩,⟨⟨Z620,(R (R Z4172 u20 20) u84 84),Z7692,Z620⟩,⟨(R (R Z1393 u75 75) u123 123),(R (R (R Z5133 u20 20) u84 84) u100 100),(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨Z2054,Z6740,Z2054,Z2054⟩,⟨(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R Z7180 u75 75),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3119 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z758,Z4518,Z7820,Z758⟩,⟨(R u127 Z1594 127),(R Z5320 u112 112),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2242,Z6818,Z2242,Z2242⟩,⟨Z3454,(R Z7284 u75 75),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3522,Z7333,(R u1 Z14 1)⟩,⟨(R u1 Z827 1),Z4566,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1646,(R Z5397 u112 112),Z1646,Z1646⟩,⟨Z2328,Z6844,Z2328,Z2328⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3708,Z7470,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z4942,Z1076,Z1076⟩,⟨Z1791,(R Z5610 u112 112),Z1791,Z1791⟩,⟨(R (R Z2581 u54 54) u58 58),Z6928,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R Z461 u12 12),Z4054,Z7598,(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),(R (R Z5079 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z1962,(R Z5769 u112 112),Z1962,Z1962⟩,⟨Z2821,Z7060,Z2821,Z2821⟩⟩,⟨⟨Z657,Z4275,Z7736,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5162 u20 20) u84 84),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2119 121),(R Z6762 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R Z7210 u75 75),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7378,(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z4622 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),(R (R Z5447 u100 100) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2394 126),Z6864,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R Z296 u72 72),Z3738,Z7506,(R Z296 u72 72)⟩,⟨Z1114,Z4983,Z1114,Z1114⟩,⟨Z1829,(R Z5632 u112 112),Z1829,Z1829⟩,⟨Z2617,Z6957,Z2617,Z2617⟩⟩,⟨⟨Z485,(R (R Z4126 u20 20) u84 84),Z7623,Z485⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5097 u20 20) u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u7 Z1990 7),(R Z5838 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z7097,Z2878,Z2878⟩⟩,⟨⟨Z691,Z4386,Z7760,Z691⟩,⟨(R u126 Z1536 126),(R Z5201 u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2171,Z6785,Z2171,Z2171⟩,⟨Z3376,(R Z7241 u75 75),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7413,(R u65 Z63 65)⟩,⟨Z935,Z4674,Z935,Z935⟩,⟨Z1729,Z5494,Z1729,Z1729⟩,⟨(R u127 Z2444 127),Z6886,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3787,Z7540,(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),Z5012,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1894,(R Z5664 u100 100),Z1894,Z1894⟩,⟨Z2666,Z6986,Z2666,Z2666⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4152 u20 20) u84 84),Z7665,(R u76 Z590 76)⟩,⟨Z1350,(R (R Z5119 u20 20) u84 84),Z1350,Z1350⟩,⟨Z2035,Z6725,Z2035,Z2035⟩,⟨(R u57 Z2945 57),Z7150,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4480 u100 100),Z7799,(R u7 Z716 7)⟩,⟨(R Z1577 u63 63),Z5244,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2209,Z6804,Z2209,Z2209⟩,⟨Z3424,(R Z7266 u75 75),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,Z7445,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1044,(R (R Z4912 u20 20) u84 84),Z1044,Z1044⟩,⟨(R Z1764 u100 100),(R Z5590 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2515 57),(R Z6903 u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3854,Z7573,(R u7 Z343 7)⟩,⟨(R Z1203 u20 20),Z5051,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1931,(R Z5694 u100 100),Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),Z7017,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z629,(R (R Z4180 u20 20) u84 84),Z7699,Z629⟩,⟨(R (R (R Z1419 u12 12) u20 20) u60 60),(R (R Z5140 u20 20) u84 84),(R (R (R Z1419 u12 12) u20 20) u60 60),(R (R (R Z1419 u12 12) u20 20) u60 60)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),Z6744,(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,⟨(R u126 Z3207 126),(R Z7184 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z773,(R Z4527 u112 112),Z7827,Z773⟩,⟨Z1600,Z5342,Z1600,Z1600⟩,⟨Z2253,Z6823,Z2253,Z2253⟩,⟨Z3470,Z7297,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,Z7347,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4580,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1656 u128 128),Z5404,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2336,Z6849,Z2336,Z2336⟩⟩,⟨⟨Z267,Z3715,Z7476,Z267⟩,⟨Z1088,Z4955,Z1088,Z1088⟩,⟨(R Z1816 u100 100),Z5614,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2589,Z6936,Z2589,Z2589⟩⟩,⟨⟨(R u76 Z469 76),(R Z4074 u100 100),Z7606,(R u76 Z469 76)⟩,⟨(R u121 Z1270 121),(R (R Z5083 u20 20) u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1968,Z5779,Z1968,Z1968⟩,⟨(R u119 Z2855 119),Z7064,(R u119 Z2855 119),(R u119 Z2855 119)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4291,Z7744,(R (R Z676 u30 30) u46 46)⟩,⟨Z1481,(R (R Z5168 u20 20) u84 84),Z1481,Z1481⟩,⟨(R u121 Z2126 121),Z6771,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z7220 u75 75),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7386,Z35⟩,⟨Z907,Z4636,Z907,Z907⟩,⟨(R u65 Z1703 65),(R Z5457 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2403,Z6869,Z2403,Z2403⟩⟩,⟨⟨(R u7 Z303 7),Z3756,Z7515,(R u7 Z303 7)⟩,⟨Z1119,Z4987,Z1119,Z1119⟩,⟨Z1833,Z5638,Z1833,Z1833⟩,⟨(R Z2638 u55 55),Z6965,(R Z2638 u55 55),(R Z2638 u55 55)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4132 u20 20) u84 84),Z7637,(R Z514 u12 12)⟩,⟨Z1322,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1322,Z1322⟩,⟨(R u71 Z2007 71),(R Z5847 u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u64 Z2898 64),Z7112,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨Z696,Z4430,Z7774,Z696⟩,⟨(R u126 Z1544 126),(R Z5215 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2183 u122 122),Z6789,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3384,(R Z7245 u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7417,(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z4694,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1743,(R Z5514 u112 112),Z1743,Z1743⟩,⟨(R u64 Z2460 64),Z6890,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3805,Z7546,(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),Z5016,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1903,(R Z5668 u100 100),Z1903,Z1903⟩,⟨Z2678,Z6994,Z2678,Z2678⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R (R (R Z4162 u20 20) u84 84) u112 112),Z7673,(R u76 (R Z594 u75 75) 76)⟩,⟨Z1363,(R (R Z5123 u20 20) u84 84),Z1363,Z1363⟩,⟨Z2042,Z6729,Z2042,Z2042⟩,⟨(R u121 Z2962 121),Z7156,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4488 u100 100) u112 112),Z7806,(R u7 Z723 7)⟩,⟨Z1582,(R Z5270 u112 112),Z1582,Z1582⟩,⟨Z2217,Z6809,Z2217,Z2217⟩,⟨Z3430,(R Z7273 u75 75),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3671,Z7453,(R Z164 u20 20)⟩,⟨Z1049,(R (R Z4917 u20 20) u84 84),Z1049,Z1049⟩,⟨Z1768,(R Z5594 u100 100),Z1768,Z1768⟩,⟨(R u57 Z2525 57),(R Z6910 u75 75),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u1 Z392 1),Z3875,Z7581,(R u1 Z392 1)⟩,⟨Z1210,(R (R Z5063 u20 20) u84 84),Z1210,Z1210⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5702 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u119 Z2761 119),Z7022,(R u119 Z2761 119),(R u119 Z2761 119)⟩⟩,⟨⟨Z637,Z4220,Z7708,Z637⟩,⟨(R u124 Z1424 124),(R (R Z5145 u20 20) u84 84),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),(R Z6750 u75 75),(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨(R u127 (R u119 Z3257 119) 127),(R Z7191 u75 75),(R u127 (R u119 Z3257 119) 127),(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨(R Z783 u12 12),Z4534,Z7834,(R Z783 u12 12)⟩,⟨Z1614,Z5346,Z1614,Z1614⟩,⟨(R u124 Z2271 124),Z6830,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3489,Z7302,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z7314,(R u1 Z4 1)⟩,⟨(R u76 Z796 76),Z4555,Z7844,(R u76 Z796 76)⟩,⟨Z1633,(R Z5359 u100 100),Z1633,Z1633⟩,⟨Z2310,Z6835,Z2310,Z2310⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3684,Z7462,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1058,(R Z4925 u100 100),Z1058,Z1058⟩,⟨Z1777,(R Z5601 u112 112),Z1777,Z1777⟩,⟨(R u121 Z2544 121),Z6918,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3915,Z7589,(R u65 Z421 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z5068 u20 20) u84 84),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z1954,(R Z5732 u112 112),Z1954,Z1954⟩,⟨(R u126 Z2807 126),(R Z7043 u75 75),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z647,Z4239,Z7718,Z647⟩,⟨(R u124 Z1433 124),(R (R Z5152 u20 20) u84 84),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u57 Z2095 57),(R Z6755 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 (R (R Z3289 u60 60) u63 63) 64),(R Z7197 u75 75),(R u64 (R (R Z3289 u60 60) u63 63) 64),(R u64 (R (R Z3289 u60 60) u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3550,Z7364,(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R Z4595 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2346 u125 125),Z6856,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z272,Z3722,Z7486,Z272⟩,⟨Z1105,Z4961,Z1105,Z1105⟩,⟨Z1822,Z5621,Z1822,Z1822⟩,⟨Z2602,Z6942,Z2602,Z2602⟩⟩,⟨⟨(R u76 Z478 76),Z4091,Z7614,(R u76 Z478 76)⟩,⟨(R u121 Z1279 121),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1974,(R Z5798 u112 112),Z1974,Z1974⟩,⟨(R u119 Z2863 119),Z7076,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z682,Z4334,Z7751,Z682⟩,⟨(R Z1496 u125 125),(R (R (R Z5175 u20 20) u84 84) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2151,Z6777,Z2151,Z2151⟩,⟨Z3353,(R Z7231 u75 75),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3596,Z7402,(R u1 Z40 1)⟩,⟨(R Z912 u84 84),(R Z4654 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1714,(R Z5474 u112 112),Z1714,Z1714⟩,⟨(R Z2425 u63 63),Z6875,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u7 Z312 7),Z3775,Z7525,(R u7 Z312 7)⟩,⟨Z1126,(R Z4999 u100 100),Z1126,Z1126⟩,⟨Z1838,Z5647,Z1838,Z1838⟩,⟨(R u119 Z2646 119),Z6975,(R u119 Z2646 119),(R u119 Z2646 119)⟩⟩,⟨⟨(R u76 Z583 76),(R (R (R Z4142 u20 20) u84 84) u100 100),Z7649,(R u76 Z583 76)⟩,⟨(R Z1338 u122 122),(R (R Z5110 u20 20) u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u71 Z2018 71),Z6717,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2916,Z7132,Z2916,Z2916⟩⟩,⟨⟨Z703,Z4458,Z7782,Z703⟩,⟨Z1554,Z5236,Z1554,Z1554⟩,⟨Z2189,Z6795,Z2189,Z2189⟩,⟨Z3412,(R Z7251 u75 75),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3647,Z7432,Z88⟩,⟨(R Z967 u84 84),(R (R Z4905 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1757,(R Z5526 u100 100),Z1757,Z1757⟩,⟨Z2472,Z6895,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z336 7),Z3830,Z7553,(R u7 Z336 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5029 u112 112),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z1920,(R Z5681 u100 100),Z1920,Z1920⟩,⟨(R u124 Z2703 124),Z7002,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z605,(R (R Z4168 u20 20) u84 84),Z7689,Z605⟩,⟨(R (R Z1390 u75 75) u123 123),(R (R (R Z5130 u20 20) u84 84) u100 100),(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨Z2049,Z6737,Z2049,Z2049⟩,⟨(R u57 Z3034 57),Z7165,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4503 u100 100),Z7815,(R u71 Z745 71)⟩,⟨(R u127 Z1589 127),(R Z5295 u112 112),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2239 u75 75) u123 123),Z6814,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨Z3447,(R Z7279 u75 75),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3517,Z7326,(R u1 Z11 1)⟩,⟨(R u1 Z817 1),Z4560,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,(R Z5375 u112 112),Z1638,Z1638⟩,⟨Z2323,Z6841,Z2323,Z2323⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3692,Z7466,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1073,Z4932,Z1073,Z1073⟩,⟨Z1788,Z5605,Z1788,Z1788⟩,⟨Z2556,Z6925,Z2556,Z2556⟩⟩,⟨⟨(R Z436 u75 75),(R Z3947 u112 112),Z7593,(R Z436 u75 75)⟩,⟨Z1235,(R (R Z5075 u20 20) u84 84),Z1235,Z1235⟩,⟨Z1959,(R Z5761 u112 112),Z1959,Z1959⟩,⟨(R u126 Z2815 126),(R Z7051 u75 75),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z652,Z4256,Z7725,Z652⟩,⟨Z1461,(R (R (R Z5158 u20 20) u84 84) u112 112),Z1461,Z1461⟩,⟨(R u121 Z2112 121),(R Z6759 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,(R Z7205 u75 75),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3569,Z7372,(R u65 Z28 65)⟩,⟨Z873,Z4608,Z873,Z873⟩,⟨(R u65 Z1689 65),Z5439,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2384 126),Z6860,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨Z293,Z3732,Z7499,Z293⟩,⟨Z1110,Z4980,Z1110,Z1110⟩,⟨Z1826,Z5627,Z1826,Z1826⟩,⟨(R Z2611 u122 122),Z6952,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4122 u20 20) u84 84),Z7619,(R u76 Z482 76)⟩,⟨Z1296,(R (R Z5094 u20 20) u84 84),Z1296,Z1296⟩,⟨(R u7 Z1981 7),(R Z5819 u112 112),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u119 Z2868 119) 127),Z7089,(R u127 (R u119 Z2868 119) 127),(R u127 (R u119 Z2868 119) 127)⟩⟩,⟨⟨Z686,(R Z4375 u100 100),Z7756,Z686⟩,⟨(R u126 Z1530 126),(R (R Z5184 u20 20) u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6782,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3372,(R Z7238 u75 75),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3610,Z7409,(R u1 Z44 1)⟩,⟨(R Z916 u84 84),(R Z4660 u112 112),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1723,(R Z5489 u112 112),Z1723,Z1723⟩,⟨Z2440,Z6881,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z317 7),Z3783,Z7533,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5006,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1879,(R Z5658 u100 100),Z1879,Z1879⟩,⟨Z2655,Z6980,Z2655,Z2655⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4148 u20 20) u84 84),Z7661,(R u76 Z587 76)⟩,⟨Z1346,(R (R Z5116 u20 20) u84 84),Z1346,Z1346⟩,⟨(R u119 (R u71 Z2023 71) 119),Z6721,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R Z2930 u128 128),Z7146,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4474 u100 100),Z7787,(R u7 Z710 7)⟩,⟨Z1565,Z5241,Z1565,Z1565⟩,⟨Z2198,Z6800,Z2198,Z2198⟩,⟨Z3418,(R Z7259 u75 75),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3654,Z7438,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,(R (R (R Z4909 u20 20) u84 84) u100 100),Z1025,Z1025⟩,⟨(R Z1761 u100 100),(R Z5587 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2507,Z6899,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z340 7),Z3839,Z7568,(R u7 Z340 7)⟩,⟨Z1182,Z5042,Z1182,Z1182⟩,⟨Z1924,(R (R Z5689 u100 100) u112 112),Z1924,Z1924⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7011,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z621,(R (R Z4176 u20 20) u84 84),Z7694,Z621⟩,⟨Z1394,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1394,Z1394⟩,⟨Z2055,Z6741,Z2055,Z2055⟩,⟨(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R Z7181 u75 75),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3120 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨Z761,Z4520,Z7823,Z761⟩,⟨(R u127 Z1595 127),Z5327,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2243,Z6819,Z2243,Z2243⟩,⟨Z3456,(R Z7285 u75 75),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,Z7336,(R u1 Z15 1)⟩,⟨(R u1 Z830 1),Z4568,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1649,(R Z5398 u112 112),Z1649,Z1649⟩,⟨Z2330,Z6845,Z2330,Z2330⟩⟩,⟨⟨Z247,Z3710,Z7472,Z247⟩,⟨Z1077,(R Z4945 u112 112),Z1077,Z1077⟩,⟨(R Z1813 u100 100),Z5611,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6932,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z462 u12 12),Z4056,Z7599,(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5080 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1963,(R Z5770 u112 112),Z1963,Z1963⟩,⟨(R u119 Z2852 119),Z7061,(R u119 Z2852 119),(R u119 Z2852 119)⟩⟩,⟨⟨Z663,Z4279,Z7741,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5165 u20 20) u84 84) u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2121 121),Z6764,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3324,(R Z7213 u75 75),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3579,Z7383,(R u65 Z32 65)⟩,⟨(R Z888 u20 20),(R Z4623 u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5448 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2396 u112 112),Z6865,(R Z2396 u112 112),(R Z2396 u112 112)⟩⟩,⟨⟨(R Z297 u72 72),Z3739,Z7508,(R Z297 u72 72)⟩,⟨Z1115,(R Z4984 u112 112),Z1115,Z1115⟩,⟨Z1830,(R Z5633 u112 112),Z1830,Z1830⟩,⟨Z2623,Z6961,Z2623,Z2623⟩⟩,⟨⟨Z486,(R (R Z4127 u20 20) u84 84),Z7624,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5098 u20 20) u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u7 Z1992 7),(R Z5839 u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u64 Z2895 64),Z7100,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨Z692,Z4387,Z7761,Z692⟩,⟨(R u126 Z1539 126),Z5204,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2173,Z6786,Z2173,Z2173⟩,⟨Z3378,(R Z7242 u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,Z7414,(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z4679,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1734,(R Z5509 u100 100),Z1734,Z1734⟩,⟨(R u127 Z2446 127),Z6887,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u71 Z327 71),Z3789,Z7541,(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5013,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1897,(R (R Z5665 u100 100) u112 112),Z1897,Z1897⟩,⟨Z2667,Z6988,Z2667,Z2667⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z4154 u20 20) u84 84),Z7667,(R u76 Z591 76)⟩,⟨Z1355,(R (R (R Z5120 u20 20) u84 84) u112 112),Z1355,Z1355⟩,⟨Z2036,Z6726,Z2036,Z2036⟩,⟨(R u57 Z2947 57),Z7152,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4483 u100 100),Z7800,(R u7 Z719 7)⟩,⟨(R Z1578 u63 63),(R (R Z5251 u100 100) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2210,Z6806,Z2210,Z2210⟩,⟨Z3425,(R Z7267 u75 75),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z141,Z3663,Z7446,Z141⟩,⟨Z1046,(R (R (R Z4914 u20 20) u84 84) u112 112),Z1046,Z1046⟩,⟨Z1765,(R (R Z5591 u100 100) u112 112),Z1765,Z1765⟩,⟨(R u57 Z2518 57),(R Z6905 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3861,Z7575,(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),(R (R Z5058 u20 20) u84 84),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1937,(R Z5695 u100 100),Z1937,Z1937⟩,⟨(R u119 Z2748 119),Z7018,(R u119 Z2748 119),(R u119 Z2748 119)⟩⟩,⟨⟨Z631,Z4211,Z7705,Z631⟩,⟨(R (R (R Z1420 u12 12) u20 20) u60 60),(R (R (R Z5141 u20 20) u84 84) u112 112),(R (R (R Z1420 u12 12) u20 20) u60 60),(R (R (R Z1420 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2079 u72 72) u100 100),Z6746,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨(R u126 Z3208 126),(R Z7185 u75 75),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z774,(R Z4528 u112 112),Z7828,Z774⟩,⟨Z1606,Z5343,Z1606,Z1606⟩,⟨(R Z2264 u12 12),Z6824,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3471,Z7299,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,Z7355,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z4590,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1657 u128 128),Z5408,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2339,Z6850,Z2339,Z2339⟩⟩,⟨⟨Z268,Z3716,Z7477,Z268⟩,⟨(R (R Z1101 u30 30) u54 54),Z4956,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1817,Z5617,Z1817,Z1817⟩,⟨Z2590,Z6938,Z2590,Z2590⟩⟩,⟨⟨(R u76 Z470 76),Z4082,Z7607,(R u76 Z470 76)⟩,⟨(R u121 Z1271 121),(R (R Z5084 u20 20) u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1969,(R Z5789 u112 112),Z1969,Z1969⟩,⟨(R u127 (R u119 Z2856 119) 127),Z7068,(R u127 (R u119 Z2856 119) 127),(R u127 (R u119 Z2856 119) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4322 u100 100),Z7746,(R (R Z677 u30 30) u46 46)⟩,⟨Z1484,(R (R Z5169 u20 20) u84 84),Z1484,Z1484⟩,⟨(R u121 Z2128 121),Z6772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z7221 u75 75),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7398,(R u1 Z36 1)⟩,⟨Z908,Z4640,Z908,Z908⟩,⟨(R u65 Z1704 65),Z5458,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2406,Z6870,Z2406,Z2406⟩⟩,⟨⟨(R u7 Z304 7),Z3757,Z7518,(R u7 Z304 7)⟩,⟨Z1121,Z4988,Z1121,Z1121⟩,⟨Z1834,Z5639,Z1834,Z1834⟩,⟨(R Z2639 u55 55),Z6966,(R Z2639 u55 55),(R Z2639 u55 55)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4136 u20 20) u84 84),Z7639,(R Z515 u12 12)⟩,⟨Z1325,(R (R Z5104 u20 20) u84 84),Z1325,Z1325⟩,⟨(R u71 Z2010 71),Z6713,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u119 Z2905 119),Z7122,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨Z699,Z4434,Z7776,Z699⟩,⟨(R u126 Z1545 126),Z5216,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2185 u122 122),Z6790,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3385,(R Z7246 u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7418,(R u65 Z68 65)⟩,⟨Z943,Z4698,Z943,Z943⟩,⟨Z1744,Z5515,Z1744,Z1744⟩,⟨Z2461,Z6891,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z331 71),Z3806,Z7547,(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),Z5017,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1905,(R Z5669 u100 100),Z1905,Z1905⟩,⟨(R (R Z2690 u20 20) u60 60),Z6995,(R (R Z2690 u20 20) u60 60),(R (R Z2690 u20 20) u60 60)⟩⟩,⟨⟨(R u76 (R Z595 u75 75) 76),(R (R (R Z4163 u20 20) u84 84) u112 112),Z7674,(R u76 (R Z595 u75 75) 76)⟩,⟨Z1364,(R (R Z5124 u20 20) u84 84),Z1364,Z1364⟩,⟨Z2043,(R Z6731 u75 75),Z2043,Z2043⟩,⟨(R u121 Z2963 121),Z7158,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4490 u100 100),Z7808,(R u7 Z725 7)⟩,⟨(R u127 Z1583 127),Z5273,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2220,Z6810,Z2220,Z2220⟩,⟨Z3441,(R Z7274 u75 75),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3674,Z7454,(R (R Z165 u12 12) u20 20)⟩,⟨Z1051,(R (R Z4918 u20 20) u84 84),Z1051,Z1051⟩,⟨Z1770,(R Z5595 u100 100),Z1770,Z1770⟩,⟨(R u121 Z2535 121),(R Z6911 u75 75),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u1 Z398 1),Z3881,Z7582,(R u1 Z398 1)⟩,⟨Z1212,(R (R Z5064 u20 20) u84 84),Z1212,Z1212⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5710 u112 112),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2770 u125 125),Z7023,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z638,Z4224,Z7712,Z638⟩,⟨(R u76 Z1426 76),(R (R Z5148 u20 20) u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2083,(R Z6751 u75 75),Z2083,Z2083⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7193 u75 75),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z784 u12 12),Z4539,Z7835,(R Z784 u12 12)⟩,⟨(R u64 Z1616 64),Z5347,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u76 Z2272 76),Z6831,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3491,Z7303,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,Z7320,(R u1 Z5 1)⟩,⟨(R (R Z808 u72 72) u112 112),Z4556,Z7846,(R (R Z808 u72 72) u112 112)⟩,⟨Z1634,(R Z5360 u100 100),Z1634,Z1634⟩,⟨(R (R Z2316 u46 46) u61 61),Z6837,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3689,Z7463,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,Z4926,Z1064,Z1064⟩,⟨Z1779,Z5602,Z1779,Z1779⟩,⟨(R u121 Z2547 121),Z6919,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3931,Z7590,(R u65 Z422 65)⟩,⟨(R Z1232 u72 72),(R (R Z5069 u20 20) u84 84),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨Z1955,(R Z5734 u112 112),Z1955,Z1955⟩,⟨(R u126 Z2809 126),(R Z7046 u75 75),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z649,Z4243,Z7719,Z649⟩,⟨(R u124 (R u76 Z1436 76) 124),(R (R Z5153 u20 20) u84 84),(R u124 (R u76 Z1436 76) 124),(R u124 (R u76 Z1436 76) 124)⟩,⟨(R u57 Z2097 57),(R Z6756 u75 75),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,(R Z7200 u75 75),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3563,Z7366,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4596 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1668 1),Z5435,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2347 u125 125),Z6857,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z290,Z3725,Z7491,Z290⟩,⟨Z1106,Z4962,Z1106,Z1106⟩,⟨Z1823,Z5622,Z1823,Z1823⟩,⟨(R Z2607 u122 122),Z6944,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4094 u112 112),Z7615,(R u76 Z479 76)⟩,⟨(R u121 Z1280 121),(R (R Z5091 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1975,(R Z5799 u112 112),Z1975,Z1975⟩,⟨(R u119 Z2864 119),Z7077,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨Z683,(R Z4342 u112 112),Z7752,Z683⟩,⟨(R Z1497 u125 125),(R (R Z5178 u20 20) u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6779,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3355,(R Z7232 u75 75),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3606,Z7404,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R Z4656 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1715,Z5475,Z1715,Z1715⟩,⟨(R Z2426 u63 63),Z6876,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u7 Z314 7),Z3778,Z7526,(R u7 Z314 7)⟩,⟨Z1127,Z5002,Z1127,Z1127⟩,⟨Z1839,(R Z5653 u100 100),Z1839,Z1839⟩,⟨Z2649,Z6976,Z2649,Z2649⟩⟩,⟨⟨(R u76 Z584 76),(R (R (R Z4144 u20 20) u84 84) u100 100),Z7650,(R u76 Z584 76)⟩,⟨(R Z1339 u122 122),(R (R Z5111 u20 20) u84 84),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u119 (R u71 Z2019 71) 119),Z6718,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z2917,Z7133,Z2917,Z2917⟩⟩,⟨⟨Z704,Z4460,Z7783,Z704⟩,⟨Z1555,Z5237,Z1555,Z1555⟩,⟨Z2193,Z6796,Z2193,Z2193⟩,⟨Z3413,(R Z7252 u75 75),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3649,Z7434,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4906 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1758,(R Z5529 u100 100),Z1758,Z1758⟩,⟨(R u64 Z2473 64),Z6896,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u7 Z337 7),Z3833,Z7554,(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z5036 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1921,(R Z5684 u100 100),Z1921,Z1921⟩,⟨(R (R Z2715 u84 84) u100 100),Z7003,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨Z609,(R (R Z4170 u20 20) u84 84),Z7690,Z609⟩,⟨(R (R Z1391 u75 75) u123 123),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨Z2052,Z6738,Z2052,Z2052⟩,⟨(R u124 Z3117 124),Z7168,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4504 u100 100),Z7818,(R u71 Z746 71)⟩,⟨Z1591,Z5303,Z1591,Z1591⟩,⟨(R (R Z2240 u75 75) u123 123),Z6815,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3449,(R Z7281 u75 75),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3519,Z7328,(R u1 Z12 1)⟩,⟨(R u1 Z821 1),(R Z4562 u112 112),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1640,(R Z5383 u112 112),Z1640,Z1640⟩,⟨Z2325,Z6842,Z2325,Z2325⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3696,Z7468,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1074,Z4933,Z1074,Z1074⟩,⟨Z1789,Z5608,Z1789,Z1789⟩,⟨Z2560,Z6926,Z2560,Z2560⟩⟩,⟨⟨Z440,(R (R Z4050 u20 20) u84 84),Z7594,Z440⟩,⟨(R u57 Z1239 57),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1960,Z5764,Z1960,Z1960⟩,⟨(R u126 Z2816 126),Z7054,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z653,(R Z4266 u100 100),Z7734,Z653⟩,⟨Z1464,(R (R Z5160 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u121 Z2115 121),(R Z6760 u75 75),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R Z7208 u75 75),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3570,Z7375,(R u65 Z29 65)⟩,⟨Z882,Z4610,Z882,Z882⟩,⟨(R u65 Z1692 65),Z5440,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2391 126),Z6861,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R Z294 u72 72),Z3733,Z7502,(R Z294 u72 72)⟩,⟨Z1112,Z4981,Z1112,Z1112⟩,⟨Z1827,Z5628,Z1827,Z1827⟩,⟨(R Z2612 u122 122),Z6953,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z483,(R (R Z4123 u20 20) u84 84),Z7620,Z483⟩,⟨Z1302,(R (R (R Z5095 u20 20) u84 84) u112 112),Z1302,Z1302⟩,⟨(R u7 Z1984 7),(R Z5820 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u119 Z2869 119) 127),Z7090,(R u127 (R u119 Z2869 119) 127),(R u127 (R u119 Z2869 119) 127)⟩⟩,⟨⟨Z687,Z4382,Z7757,Z687⟩,⟨(R u126 Z1533 126),(R (R Z5187 u20 20) u84 84),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6783,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3373,(R Z7239 u75 75),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3611,Z7411,(R u1 Z45 1)⟩,⟨Z928,(R Z4662 u112 112),Z928,Z928⟩,⟨Z1724,(R Z5490 u112 112),Z1724,Z1724⟩,⟨(R u127 Z2441 127),(R Z6884 u75 75),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 Z324 71),Z3784,Z7537,(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5007,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1885,(R Z5660 u100 100),Z1885,Z1885⟩,⟨(R u119 Z2658 119),Z6982,(R u119 Z2658 119),(R u119 Z2658 119)⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4150 u20 20) u84 84),Z7662,(R u76 Z588 76)⟩,⟨Z1347,(R (R Z5117 u20 20) u84 84),Z1347,Z1347⟩,⟨Z2030,Z6723,Z2030,Z2030⟩,⟨(R u57 Z2939 57),Z7147,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4476 u100 100),Z7797,(R u7 Z713 7)⟩,⟨Z1574,Z5242,Z1574,Z1574⟩,⟨Z2204,Z6801,Z2204,Z2204⟩,⟨Z3420,(R Z7260 u75 75),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3656,Z7439,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,(R (R Z4910 u20 20) u84 84),Z1028,Z1028⟩,⟨(R Z1762 u100 100),(R Z5588 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2509 57),(R Z6901 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3840,Z7571,(R u7 Z341 7)⟩,⟨Z1191,Z5043,Z1191,Z1191⟩,⟨Z1925,(R (R Z5690 u100 100) u112 112),Z1925,Z1925⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7012,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z625,(R (R Z4178 u20 20) u84 84),Z7695,Z625⟩,⟨Z1395,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1395,Z1395⟩,⟨Z2056,Z6742,Z2056,Z2056⟩,⟨(R u124 (R (R Z3121 u122 122) u123 123) 124),(R Z7182 u75 75),(R u124 (R (R Z3121 u122 122) u123 123) 124),(R u124 (R (R Z3121 u122 122) u123 123) 124)⟩⟩,⟨⟨Z762,Z4523,Z7824,Z762⟩,⟨(R u127 Z1597 127),(R Z5340 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2244,Z6821,Z2244,Z2244⟩,⟨Z3458,(R Z7288 u75 75),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,Z7337,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z4576,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1654 u128 128),(R Z5399 u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2332,Z6846,Z2332,Z2332⟩⟩,⟨⟨Z263,Z3712,Z7474,Z263⟩,⟨Z1079,Z4948,Z1079,Z1079⟩,⟨(R Z1814 u100 100),Z5612,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6933,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z464 u12 12),Z4062,Z7600,(R Z464 u12 12)⟩,⟨(R u121 Z1265 121),(R (R (R Z5081 u20 20) u84 84) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1965,(R Z5771 u112 112),Z1965,Z1965⟩,⟨(R u127 (R u119 Z2853 119) 127),Z7062,(R u127 (R u119 Z2853 119) 127),(R u127 (R u119 Z2853 119) 127)⟩⟩,⟨⟨(R Z673 u30 30),Z4283,Z7742,(R Z673 u30 30)⟩,⟨Z1475,(R (R Z5166 u20 20) u84 84),Z1475,Z1475⟩,⟨(R u121 Z2123 121),Z6766,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3325,(R Z7217 u75 75),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z7384,(R u65 Z33 65)⟩,⟨Z897,(R Z4624 u112 112),Z897,Z897⟩,⟨(R u65 Z1700 65),(R Z5449 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6866,Z2401,Z2401⟩⟩,⟨⟨Z298,Z3741,Z7510,Z298⟩,⟨Z1116,Z4985,Z1116,Z1116⟩,⟨Z1831,(R Z5634 u112 112),Z1831,Z1831⟩,⟨(R Z2634 u55 55),Z6963,(R Z2634 u55 55),(R Z2634 u55 55)⟩⟩,⟨⟨Z491,(R (R Z4128 u20 20) u84 84),Z7633,Z491⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5099 u20 20) u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u7 Z1995 7),(R Z5840 u112 112),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z2896 64),Z7101,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨Z693,Z4391,Z7769,Z693⟩,⟨(R u126 Z1541 126),(R Z5210 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2177,Z6787,Z2177,Z2177⟩,⟨Z3380,(R Z7243 u75 75),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,Z7415,(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z4682,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1735,Z5511,Z1735,Z1735⟩,⟨(R Z2449 u112 112),Z6888,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u71 Z328 71),Z3799,Z7542,(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5014 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1899,(R Z5666 u100 100),Z1899,Z1899⟩,⟨Z2669,Z6990,Z2669,Z2669⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z4156 u20 20) u84 84),Z7668,(R u76 Z592 76)⟩,⟨Z1358,(R (R Z5121 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2038,Z6727,Z2038,Z2038⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7153,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4486 u100 100) u112 112),Z7801,(R u7 Z720 7)⟩,⟨(R Z1579 u63 63),(R Z5255 u100 100),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2212,Z6807,Z2212,Z2212⟩,⟨Z3427,(R Z7270 u75 75),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3665,Z7447,(R (R Z162 u12 12) u20 20)⟩,⟨Z1047,(R (R Z4915 u20 20) u84 84),Z1047,Z1047⟩,⟨Z1766,(R Z5592 u100 100),Z1766,Z1766⟩,⟨(R u57 Z2521 57),(R Z6906 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z387,Z3866,Z7578,Z387⟩,⟨Z1206,(R (R Z5059 u20 20) u84 84),Z1206,Z1206⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5698 u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u119 Z2757 119),Z7019,(R u119 Z2757 119),(R u119 Z2757 119)⟩⟩,⟨⟨Z632,Z4212,Z7706,Z632⟩,⟨Z1421,(R (R Z5142 u20 20) u84 84),Z1421,Z1421⟩,⟨(R (R Z2080 u72 72) u112 112),(R Z6748 u75 75),(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨(R u126 Z3209 126),(R Z7188 u75 75),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z779 u12 12),Z4530,Z7830,(R Z779 u12 12)⟩,⟨Z1611,Z5344,Z1611,Z1611⟩,⟨(R (R Z2266 u12 12) u60 60),Z6825,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3472,Z7300,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,Z7356,(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4591,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1658 u128 128),Z5418,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2342 u125 125),Z6851,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z269,Z3718,Z7479,Z269⟩,⟨(R (R Z1102 u30 30) u54 54),Z4957,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1819,(R Z5618 u112 112),Z1819,Z1819⟩,⟨Z2592,Z6939,Z2592,Z2592⟩⟩,⟨⟨Z472,Z4084,Z7610,Z472⟩,⟨(R u121 Z1274 121),(R (R Z5085 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1971,Z5792,Z1971,Z1971⟩,⟨(R u127 (R u119 Z2859 119) 127),Z7072,(R u127 (R u119 Z2859 119) 127),(R u127 (R u119 Z2859 119) 127)⟩⟩,⟨⟨Z679,Z4326,Z7748,Z679⟩,⟨Z1485,(R (R (R Z5172 u20 20) u84 84) u112 112),Z1485,Z1485⟩,⟨Z2131,Z6773,Z2131,Z2131⟩,⟨Z3341,(R Z7222 u75 75),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3593,Z7399,(R u1 Z37 1)⟩,⟨Z909,(R Z4650 u112 112),Z909,Z909⟩,⟨Z1706,Z5465,Z1706,Z1706⟩,⟨Z2408,Z6871,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z305 7),Z3759,Z7520,(R u7 Z305 7)⟩,⟨Z1123,(R Z4991 u100 100),Z1123,Z1123⟩,⟨Z1835,Z5640,Z1835,Z1835⟩,⟨Z2642,Z6968,Z2642,Z2642⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4138 u20 20) u84 84),Z7641,(R Z517 u12 12)⟩,⟨Z1328,(R (R Z5105 u20 20) u84 84),Z1328,Z1328⟩,⟨(R u71 Z2012 71),(R Z6714 u75 75),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u119 Z2910 119),Z7126,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨Z700,Z4440,Z7777,Z700⟩,⟨(R u126 Z1546 126),Z5218,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2186 u122 122),Z6791,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3386,(R Z7248 u75 75),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,Z7421,(R u65 Z69 65)⟩,⟨Z954,Z4711,Z954,Z954⟩,⟨Z1746,Z5518,Z1746,Z1746⟩,⟨(R u64 Z2462 64),Z6892,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u71 Z332 71),Z3808,Z7548,(R u71 Z332 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5021,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z1909,(R (R Z5673 u100 100) u112 112),Z1909,Z1909⟩,⟨Z2693,Z6996,Z2693,Z2693⟩⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R (R (R Z4164 u20 20) u84 84) u112 112),Z7675,(R u76 (R Z596 u75 75) 76)⟩,⟨Z1368,(R (R (R Z5127 u20 20) u84 84) u100 100),Z1368,Z1368⟩,⟨Z2044,Z6732,Z2044,Z2044⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7159,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4494 u100 100),Z7809,(R u71 Z733 71)⟩,⟨Z1585,(R Z5278 u112 112),Z1585,Z1585⟩,⟨Z2226,Z6811,Z2226,Z2226⟩,⟨Z3443,(R Z7275 u75 75),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3675,Z7455,(R (R Z166 u12 12) u20 20)⟩,⟨Z1053,Z4922,Z1053,Z1053⟩,⟨Z1771,Z5598,Z1771,Z1771⟩,⟨(R u121 Z2538 121),(R Z6912 u75 75),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u1 Z401 1),Z3887,Z7583,(R u1 Z401 1)⟩,⟨Z1217,(R (R Z5065 u20 20) u84 84),Z1217,Z1217⟩,⟨Z1951,Z5713,Z1951,Z1951⟩,⟨(R u126 Z2800 126),Z7024,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z641,(R Z4226 u112 112),Z7713,Z641⟩,⟨(R u124 Z1427 124),(R (R Z5149 u20 20) u84 84),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u57 Z2086 57),(R Z6752 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7194 u75 75),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u76 Z785 76),Z4543,Z7837,(R u76 Z785 76)⟩,⟨Z1623,Z5348,Z1623,Z1623⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6832,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨Z3495,Z7305,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,Z7322,(R u1 Z6 1)⟩,⟨Z811,Z4558,Z7849,Z811⟩,⟨Z1635,(R Z5366 u112 112),Z1635,Z1635⟩,⟨(R (R Z2318 u46 46) u61 61),Z6839,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3690,Z7464,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,Z4927,Z1070,Z1070⟩,⟨Z1782,Z5603,Z1782,Z1782⟩,⟨(R u121 Z2548 121),Z6922,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3939,Z7591,(R u65 Z430 65)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R Z5070 u20 20) u84 84),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨Z1956,(R Z5735 u112 112),Z1956,Z1956⟩,⟨(R u126 Z2812 126),(R Z7047 u75 75),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z650,Z4244,Z7720,Z650⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R Z5154 u20 20) u84 84),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨(R u57 Z2100 57),(R Z6757 u75 75),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,(R Z7203 u75 75),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,Z7370,(R u65 Z26 65)⟩,⟨Z859,Z4598,Z859,Z859⟩,⟨(R u1 Z1672 1),(R Z5436 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2380 126),Z6858,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨Z291,Z3727,Z7494,Z291⟩,⟨Z1107,Z4966,Z1107,Z1107⟩,⟨Z1824,(R Z5625 u112 112),Z1824,Z1824⟩,⟨(R Z2608 u122 122),Z6949,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4096 u112 112),Z7616,(R u76 Z480 76)⟩,⟨Z1282,(R (R Z5092 u20 20) u84 84),Z1282,Z1282⟩,⟨Z1976,(R Z5817 u112 112),Z1976,Z1976⟩,⟨(R u127 (R u119 Z2865 119) 127),Z7078,(R u127 (R u119 Z2865 119) 127),(R u127 (R u119 Z2865 119) 127)⟩⟩,⟨⟨Z684,Z4346,Z7754,Z684⟩,⟨(R Z1498 u125 125),(R (R Z5180 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6780,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3357,(R Z7233 u75 75),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3608,Z7405,(R u1 Z42 1)⟩,⟨(R Z914 u84 84),(R Z4658 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1717,(R Z5481 u112 112),Z1717,Z1717⟩,⟨(R Z2427 u63 63),Z6878,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z315 7),Z3780,Z7528,(R u7 Z315 7)⟩,⟨Z1128,Z5003,Z1128,Z1128⟩,⟨Z1844,(R Z5655 u100 100),Z1844,Z1844⟩,⟨(R u119 Z2651 119),Z6977,(R u119 Z2651 119),(R u119 Z2651 119)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4146 u20 20) u84 84),Z7654,(R u76 Z585 76)⟩,⟨(R Z1340 u122 122),(R (R Z5112 u20 20) u84 84),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u71 Z2021 71),Z6719,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2920,Z7139,Z2920,Z2920⟩⟩,⟨⟨Z705,(R Z4470 u100 100),Z7784,Z705⟩,⟨Z1558,Z5238,Z1558,Z1558⟩,⟨Z2194,Z6798,Z2194,Z2194⟩,⟨Z3415,(R Z7255 u75 75),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,Z7436,(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R (R Z4907 u20 20) u84 84),Z969,Z969⟩,⟨(R Z1759 u100 100),Z5551,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u64 Z2474 64),Z6897,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u7 Z338 7),Z3835,Z7557,(R u7 Z338 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5037 u112 112),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z1922,(R (R Z5687 u100 100) u112 112),Z1922,Z1922⟩,⟨Z2719,Z7009,Z2719,Z2719⟩⟩,⟨⟨Z615,(R (R Z4171 u20 20) u84 84),Z7691,Z615⟩,⟨(R (R Z1392 u75 75) u123 123),(R (R (R Z5132 u20 20) u84 84) u100 100),(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨Z2053,Z6739,Z2053,Z2053⟩,⟨(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),(R Z7176 u75 75),(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3118 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4516,Z7819,(R u71 Z751 71)⟩,⟨(R u127 Z1592 127),Z5314,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2241 u75 75) u123 123),Z6816,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨Z3451,(R Z7283 u75 75),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3521,Z7329,(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z4564 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1643,(R Z5390 u112 112),Z1643,Z1643⟩,⟨Z2326,Z6843,Z2326,Z2326⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3707,Z7469,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1075,Z4939,Z1075,Z1075⟩,⟨Z1790,Z5609,Z1790,Z1790⟩,⟨Z2576,Z6927,Z2576,Z2576⟩⟩,⟨⟨Z459,(R (R Z4051 u20 20) u84 84),Z7595,Z459⟩,⟨(R u57 Z1242 57),(R (R Z5078 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1961,(R Z5768 u112 112),Z1961,Z1961⟩,⟨(R u126 Z2818 126),Z7058,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z654,(R Z4267 u100 100),Z7735,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5161 u20 20) u84 84),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2117 121),(R Z6761 u75 75),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R Z7209 u75 75),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,Z7377,(R u65 Z30 65)⟩,⟨(R Z885 u20 20),Z4612,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5444 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2393 126),Z6863,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R Z295 u72 72),Z3737,Z7505,(R Z295 u72 72)⟩,⟨Z1113,Z4982,Z1113,Z1113⟩,⟨Z1828,Z5629,Z1828,Z1828⟩,⟨Z2613,Z6955,Z2613,Z2613⟩⟩,⟨⟨Z484,(R (R Z4124 u20 20) u84 84),Z7621,Z484⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5096 u20 20) u84 84),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u7 Z1986 7),Z5828,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z2874 119),Z7091,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z689,Z4383,Z7759,Z689⟩,⟨(R u126 Z1535 126),Z5195,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2164,Z6784,Z2164,Z2164⟩,⟨Z3375,(R Z7240 u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7412,(R u65 Z62 65)⟩,⟨Z932,(R Z4664 u112 112),Z932,Z932⟩,⟨Z1726,(R Z5491 u112 112),Z1726,Z1726⟩,⟨(R u127 Z2443 127),Z6885,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 Z325 71),Z3786,Z7539,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5008,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1893,(R Z5663 u100 100),Z1893,Z1893⟩,⟨(R Z2663 u123 123),Z6985,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u76 Z589 76),(R (R Z4151 u20 20) u84 84),Z7663,(R u76 Z589 76)⟩,⟨Z1349,(R (R Z5118 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2032,Z6724,Z2032,Z2032⟩,⟨(R u57 Z2940 57),Z7148,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4478 u100 100),Z7798,(R u7 Z714 7)⟩,⟨(R Z1576 u63 63),Z5243,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨Z2207,Z6802,Z2207,Z2207⟩,⟨Z3422,(R Z7265 u75 75),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,Z7442,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,(R (R Z4911 u20 20) u84 84),Z1032,Z1032⟩,⟨Z1763,(R Z5589 u100 100),Z1763,Z1763⟩,⟨(R u57 Z2512 57),(R Z6902 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3841,Z7572,(R u7 Z342 7)⟩,⟨Z1197,Z5047,Z1197,Z1197⟩,⟨Z1928,(R Z5693 u100 100),Z1928,Z1928⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z7016,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩⟩,⟨⟨Z628,(R (R Z4179 u20 20) u84 84),Z7698,Z628⟩,⟨(R (R Z1415 u12 12) u20 20),(R (R Z5138 u20 20) u84 84),(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2059,Z6743,Z2059,Z2059⟩,⟨(R (R u124 (R Z3123 u122 122) 124) u128 128),(R Z7183 u75 75),(R (R u124 (R Z3123 u122 122) 124) u128 128),(R (R u124 (R Z3123 u122 122) 124) u128 128)⟩⟩,⟨⟨Z772,Z4524,Z7825,Z772⟩,⟨(R u127 Z1598 127),Z5341,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2247,Z6822,Z2247,Z2247⟩,⟨Z3469,Z7293,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3531,Z7346,(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z4578,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1655 u128 128),(R Z5400 u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2334,Z6848,Z2334,Z2334⟩⟩,⟨⟨Z266,Z3713,Z7475,Z266⟩,⟨Z1082,Z4953,Z1082,Z1082⟩,⟨(R Z1815 u100 100),Z5613,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6935,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u76 Z467 76),Z4064,Z7605,(R u76 Z467 76)⟩,⟨(R u121 Z1268 121),(R (R Z5082 u20 20) u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1966,Z5775,Z1966,Z1966⟩,⟨(R u119 Z2854 119),Z7063,(R u119 Z2854 119),(R u119 Z2854 119)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4288 u112 112),Z7743,(R (R Z675 u30 30) u46 46)⟩,⟨Z1476,(R (R Z5167 u20 20) u84 84),Z1476,Z1476⟩,⟨(R u121 Z2125 121),Z6769,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,(R Z7219 u75 75),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z7385,(R u65 Z34 65)⟩,⟨Z899,Z4627,Z899,Z899⟩,⟨(R u65 Z1701 65),(R Z5451 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2402,Z6867,Z2402,Z2402⟩⟩,⟨⟨(R u7 Z302 7),Z3750,Z7512,(R u7 Z302 7)⟩,⟨Z1118,Z4986,Z1118,Z1118⟩,⟨Z1832,(R Z5635 u112 112),Z1832,Z1832⟩,⟨(R Z2635 u55 55),Z6964,(R Z2635 u55 55),(R Z2635 u55 55)⟩⟩,⟨⟨Z512,(R (R Z4130 u20 20) u84 84),Z7636,Z512⟩,⟨Z1320,(R (R Z5102 u20 20) u84 84),Z1320,Z1320⟩,⟨(R Z1998 u55 55),(R Z5844 u112 112),(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2897,Z7105,Z2897,Z2897⟩⟩,⟨⟨Z695,Z4399,Z7770,Z695⟩,⟨(R u126 Z1542 126),Z5213,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2180,Z6788,Z2180,Z2180⟩,⟨Z3382,(R Z7244 u75 75),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7416,(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z4683,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1737,Z5512,Z1737,Z1737⟩,⟨Z2459,Z6889,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z329 71),Z3801,Z7544,(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),Z5015,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1902,(R Z5667 u100 100),Z1902,Z1902⟩,⟨Z2672,Z6993,Z2672,Z2672⟩⟩,⟨⟨(R u76 (R Z593 u75 75) 76),(R (R Z4158 u20 20) u84 84),Z7669,(R u76 (R Z593 u75 75) 76)⟩,⟨Z1361,(R (R Z5122 u20 20) u84 84),Z1361,Z1361⟩,⟨Z2041,Z6728,Z2041,Z2041⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4487 u100 100) u112 112),Z7803,(R u7 Z722 7)⟩,⟨Z1581,(R Z5261 u112 112),Z1581,Z1581⟩,⟨Z2213,Z6808,Z2213,Z2213⟩,⟨Z3428,(R Z7272 u75 75),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3666,Z7448,(R Z163 u12 12)⟩,⟨Z1048,(R (R Z4916 u20 20) u84 84),Z1048,Z1048⟩,⟨Z1767,(R Z5593 u100 100),Z1767,Z1767⟩,⟨(R u57 Z2522 57),(R Z6909 u75 75),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u1 Z389 1),Z3868,Z7579,(R u1 Z389 1)⟩,⟨(R Z1207 u20 20),(R (R Z5060 u20 20) u84 84),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5699 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u119 Z2758 119),Z7020,(R u119 Z2758 119),(R u119 Z2758 119)⟩⟩,⟨⟨Z635,Z4216,Z7707,Z635⟩,⟨(R u76 Z1423 76),(R (R Z5143 u20 20) u84 84),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R Z6749 u75 75),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R Z7189 u75 75),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z780 u12 12),Z4531,Z7833,(R Z780 u12 12)⟩,⟨Z1612,(R Z5345 u112 112),Z1612,Z1612⟩,⟨(R (R Z2267 u12 12) u60 60),Z6829,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3473,Z7301,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7357,(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4592,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R Z5424 u112 112),Z1659,Z1659⟩,⟨(R Z2344 u125 125),Z6852,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z270,Z3719,Z7481,Z270⟩,⟨Z1103,(R Z4959 u112 112),Z1103,Z1103⟩,⟨Z1820,Z5619,Z1820,Z1820⟩,⟨Z2598,Z6940,Z2598,Z2598⟩⟩,⟨⟨Z476,Z4086,Z7612,Z476⟩,⟨(R u121 Z1276 121),(R (R Z5088 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1972,(R Z5796 u112 112),Z1972,Z1972⟩,⟨(R u127 (R u119 Z2860 119) 127),Z7074,(R u127 (R u119 Z2860 119) 127),(R u127 (R u119 Z2860 119) 127)⟩⟩,⟨⟨Z680,Z4330,Z7749,Z680⟩,⟨Z1487,(R (R (R Z5173 u20 20) u84 84) u112 112),Z1487,Z1487⟩,⟨Z2136,Z6774,Z2136,Z2136⟩,⟨Z3351,(R Z7225 u75 75),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,Z7400,(R u1 Z38 1)⟩,⟨Z910,(R Z4651 u112 112),Z910,Z910⟩,⟨Z1712,(R Z5466 u112 112),Z1712,Z1712⟩,⟨Z2412,Z6872,Z2412,Z2412⟩⟩,⟨⟨(R u7 Z306 7),Z3760,Z7522,(R u7 Z306 7)⟩,⟨Z1124,(R (R Z4995 u100 100) u112 112),Z1124,Z1124⟩,⟨Z1836,Z5643,Z1836,Z1836⟩,⟨Z2643,Z6972,Z2643,Z2643⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4139 u20 20) u84 84),Z7646,(R Z518 u12 12)⟩,⟨(R Z1336 u122 122),(R (R Z5106 u20 20) u84 84),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z6715,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u119 Z2911 119),Z7130,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨Z701,(R Z4442 u112 112),Z7778,Z701⟩,⟨Z1547,Z5222,Z1547,Z1547⟩,⟨(R Z2187 u122 122),Z6793,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3388,(R Z7249 u75 75),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3644,Z7427,(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z4712,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1755,(R Z5522 u100 100),Z1755,Z1755⟩,⟨Z2463,Z6893,Z2463,Z2463⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z3809,Z7550,(R (R u71 Z333 71) u72 72)⟩,⟨(R u71 Z1167 71),(R Z5022 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1914,(R Z5677 u100 100),Z1914,Z1914⟩,⟨(R u124 Z2694 124),Z6998,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R (R Z4166 u20 20) u84 84),Z7676,(R u76 (R Z597 u75 75) 76)⟩,⟨Z1372,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1372,Z1372⟩,⟨Z2047,Z6733,Z2047,Z2047⟩,⟨(R u57 Z3032 57),Z7161,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4499 u100 100),Z7810,(R u71 Z739 71)⟩,⟨(R u127 Z1586 127),(R Z5285 u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2236 u123 123),Z6812,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3445,(R Z7276 u75 75),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3677,Z7459,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1054,Z4923,Z1054,Z1054⟩,⟨Z1773,Z5599,Z1773,Z1773⟩,⟨(R u121 Z2541 121),(R Z6914 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u1 Z402 1),Z3899,Z7585,(R u1 Z402 1)⟩,⟨Z1223,(R (R (R Z5066 u20 20) u84 84) u112 112),Z1223,Z1223⟩,⟨Z1952,(R Z5718 u112 112),Z1952,Z1952⟩,⟨(R u126 Z2803 126),Z7025,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z644,(R Z4227 u112 112),Z7714,Z644⟩,⟨(R u124 (R u76 Z1430 76) 124),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R u57 Z2089 57),(R Z6753 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z7195 u75 75),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z787,Z4544,Z7838,Z787⟩,⟨(R u64 Z1625 64),Z5349,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u124 (R u76 Z2284 76) 124),Z6833,(R u124 (R u76 Z2284 76) 124),(R u124 (R u76 Z2284 76) 124)⟩,⟨Z3498,Z7312,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40379 ok40379)
