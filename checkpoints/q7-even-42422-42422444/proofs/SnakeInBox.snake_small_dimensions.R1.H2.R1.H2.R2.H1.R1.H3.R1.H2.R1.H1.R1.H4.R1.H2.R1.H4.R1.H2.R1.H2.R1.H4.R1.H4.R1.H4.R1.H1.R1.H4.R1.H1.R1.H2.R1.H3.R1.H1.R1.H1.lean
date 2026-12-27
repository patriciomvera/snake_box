import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s28496 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98964502642699) (lf 90117) (lf 90117)) (node (lf 90068884532267570048622602) (lf 8855446061760190873654) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 1130493676758532122) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 7674755343157132083220) (lf 2056419) (lf 2056419))) (node (node (lf 11543879812) (lf 1080966175351767098) (lf 11543879812) (lf 11543879812)) (node (lf 12148170899) (lf 963880279876485192) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 138001460478008) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 107759119400992) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834835) (lf 954848891365916700) (lf 100615582834835) (lf 100615582834835)) (node (lf 1432179320012849198) (lf 8855473099850629562452) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 7181492323) (lf 7453277314084833198088) (lf 7181492323) (lf 7181492323)) (node (lf 3457325) (lf 107758045659192) (lf 3457325) (lf 3457325))) (node (node (lf 2885984291) (lf 8633913994989921583156) (lf 2885984291) (lf 2885984291)) (node (lf 126458200129735) (lf 1053968765098475622) (lf 126458200129735) (lf 126458200129735)) (node (lf 130307900137643) (lf 7231871351402665394188) (lf 130307900137643) (lf 130307900137643)) (lf 3490139))) (node (node (node (lf 1597603) (lf 116556688949259) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 8043681238323460374586) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430984) (lf 138000118136864) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523800679) (lf 7453340372176197894166) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288604689) (lf 116558434123860) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 8855491107652069310536) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1558295504352788506) (lf 1130525565414785092) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293453) (lf 891802893152731172) (lf 3293453) (lf 3293453))) (node (node (lf 32437539397651) (lf 9150620974244193681436) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033730115) (lf 9150621006130030886998) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 8191264170624869285896) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211577) (lf 6980042808) (lf 3211577) (lf 3211577))) (node (node (lf 55528894341157) (lf 981883683269722164) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333745221) (lf 1130525561388253192) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856929895) (lf 882782497342423052) (lf 62129856929895) (lf 62129856929895)) (lf 3178857))) (node (node (node (lf 10000375941) (lf 125352782102539) (lf 10000375941) (lf 10000375941)) (node (lf 8707709976289488486564) (lf 9150566947541339553850) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1744981) (lf 1130512369127571492) (lf 1744981) (lf 1744981)) (node (lf 8120901689) (lf 738675005042491418) (lf 8120901689) (lf 8120901689))) (node (node (lf 46732801187861) (lf 125354527146084) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1026943867054456908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 630578716770140168) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 909818391173873702) (lf 3326231) (lf 3326231))) (node (node (lf 1286173) (lf 7822320301741961707564) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1035947769519194202) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 666609714423037964) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 999906875724726340) (lf 3195205) (lf 3195205))) (node (node (lf 125906229436549) (lf 837769591349788726) (lf 125906229436549) (lf 125906229436549)) (node (lf 114362699776136) (lf 1130514566540247052) (lf 114362699776136) (lf 114362699776136)) (node (lf 16108085482) (lf 7453376395475658784780) (lf 16108085482) (lf 16108085482)) (lf 3506547))) (node (node (node (lf 10268778629) (lf 1080949682677350428) (lf 10268778629) (lf 10268778629)) (node (lf 1369121227842879504) (lf 1116994970625966138) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52232775720983) (lf 1130500274902138922) (lf 52232775720983) (lf 52232775720983)) (node (lf 1810621) (lf 909811793030365210) (lf 1810621) (lf 1810621))) (node (node (lf 117108525670533) (lf 8264961085922410414108) (lf 117108525670533) (lf 117108525670533)) (node (lf 9224227824150619963546) (lf 136347898544204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843297) (lf 693629115311538184) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 936842186887659562) (lf 3195173) (lf 3195173))) (node (node (lf 990895282651824268) (lf 9150593961442522431532) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1630279) (lf 9150639026026098540640) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 7305604284502109274124) (lf 66528037642343) (lf 66528037642343)) (lf 3178833)) (node (node (lf 11879620745) (lf 100064014467126) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 1130488178931875862) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507124760752) (lf 882786895388737556) (lf 132507124760752) (lf 132507124760752)) (lf 85770362912779)))) (node (node (node (node (lf 155659) (lf 1116994970222805003) (lf 155659) (lf 155659)) (node (lf 129204227498147) (lf 9150611981338590085174) (lf 129204227498147) (lf 129204227498147)) (node (lf 53331750395977) (lf 137999044509722) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 1071938082557329428) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 963880281621315656) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 8855446071655795523656) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 16845045816) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 765702102512386084) (lf 3293443) (lf 3293443))) (node (node (lf 118209782161559) (lf 9150566931048665137180) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819325111) (lf 1053958869493825620) (lf 12819325111) (lf 12819325111)) (node (lf 15772459235) (lf 74773770469384) (lf 15772459235) (lf 15772459235)) (node (lf 3211569) (lf 999907975236206648) (lf 3211569) (lf 3211569))) (node (node (lf 11208532131) (lf 8265042163909842763828) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 9150666053121420951658) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498250) (lf 7305676342096147333132) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3342687))) (node (node (node (lf 1409359877) (lf 1080983764853276683) (lf 1409359877) (lf 1409359877)) (node (lf 1351106279510409228) (lf 981886979388571706) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107619411) (lf 138001997414432) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 8191264178321450680342) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 1117010365533585494) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930775) (lf 1080973870188331080) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224371956933029675162) (lf 138001997692998) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260687) (lf 7453277330577507614758) (lf 3260687) (lf 3260687))) (node (node (lf 10404224881745549475850) (lf 1053928083168247836) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161584323) (lf 1080981566769725526) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 936823496263729160) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359035) (lf 7453367415764194721854) (lf 3359035) (lf 3359035))) (node (node (lf 11611185315) (lf 8486529193584326639668) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 1130484879725854732) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574823) (lf 999876089398886412) (lf 69826572574823) (lf 69826572574823)) (lf 3359083))) (node (node (node (lf 13221666949) (lf 1117024657037197323) (lf 13221666949) (lf 13221666949)) (node (lf 8707709976289488437388) (lf 1008908579568877626) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1531270608053633044) (lf 1130534359360454692) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2040052) (lf 7453250302382673575962) (lf 2040052) (lf 2040052))) (node (node (lf 86321931657363) (lf 1080992563630833770) (lf 86321931657363) (lf 86321931657363)) (node (lf 171531867463734) (lf 1117015860944044108) (lf 171531867463734) (lf 171531867463734)) (node (lf 69825498701911) (lf 5682263782215928414216) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 7453277332776530870314) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1116987273641558060) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 9150666044325327929434) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805726941383) (lf 7453151215494289850380) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 936857581124190278) (lf 3227975) (lf 3227975))) (node (node (lf 10846928735012479320070) (lf 8855274924974350483510) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 50032947060803) (lf 1130488178797658132) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584211049) (lf 8781559983183671934988) (lf 7584211049) (lf 7584211049)) (lf 3408249))) (node (node (node (lf 106507) (lf 954857689203769388) (lf 106507) (lf 106507)) (node (lf 1369155862660481040) (lf 109959619117128) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 103367511432038939215151126) (lf 1130512369530224682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523735103) (lf 84669375381530) (lf 8523735103) (lf 8523735103))) (node (node (lf 7822122132367603810436) (lf 819740902544556060) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12685107373) (lf 9150548947436481200212) (lf 12685107373) (lf 12685107373)) (node (lf 53332689952801) (lf 6272631650169745866760) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162407) (lf 909823886718599216) (lf 3162407) (lf 3162407))) (node (node (lf 1564823) (lf 1026915281496997932) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 1117015861346893920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227529) (lf 891789696731185164) (lf 62129454227529) (lf 62129454227529)) (lf 3375445)) (node (node (lf 11141415048) (lf 8634031089679745056822) (lf 11141415048) (lf 11141415048)) (node (lf 1495239061920104516) (lf 1130496975025029142) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 81369766297620) (lf 811091) (lf 811091)) (lf 1008900880973791243)))) (node (node (node (node (lf 548883) (lf 128649974611979) (lf 548883) (lf 548883)) (node (lf 128654404575394) (lf 1035927978309894198) (lf 128654404575394) (lf 128654404575394)) (node (lf 62128917192777) (lf 1103492969715548186) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 7453223278585886048278) (lf 2007269) (lf 2007269))) (node (node (lf 647215) (lf 109961364357192) (lf 647215) (lf 647215)) (node (lf 31339638464533) (lf 8634103157169387765832) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438565960) (lf 1130511271360757822) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3227913) (lf 792723700276658212) (lf 3227913) (lf 3227913))) (node (node (lf 963870386017198226) (lf 8634085118581622439964) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819341489) (lf 8634058128869695373398) (lf 12819341489) (lf 12819341489)) (node (lf 15504007363) (lf 7674728314962298044424) (lf 15504007363) (lf 15504007363)) (node (lf 3326257) (lf 111056580591672) (lf 3326257) (lf 3326257))) (node (node (lf 11476983971) (lf 98964502839348) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874311) (lf 1130480481410842632) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175177963) (lf 8191120057635816423436) (lf 16175177963) (lf 16175177963)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 1053965465221333003) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 102263037722682) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 16845176864) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 82470352125974) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1080983767537811546) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1117009263874179148) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 138002266128458) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 1071947978161717286) (lf 3195157) (lf 3195157))) (node (node (lf 10537361555) (lf 9150395803058917769260) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 9150593986731289870426) (lf 15235342531) (lf 15235342531)) (node (lf 1099004218327990436) (lf 1071931485487693832) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506491) (lf 909831585313407038) (lf 3506491) (lf 3506491))) (node (node (lf 125906229436579) (lf 8855473082258443518004) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912455614661) (lf 1130493675819008012) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324271) (lf 7453340366678639755276) (lf 69826438324271) (lf 69826438324271)) (lf 3539307))) (node (node (node (lf 319495) (lf 774704908015599644) (lf 319495) (lf 319495)) (node (lf 7449485359) (lf 9150611983537613340730) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 1130512369261789222) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056429) (lf 882790193923817498) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670547) (lf 131951596912752) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814629418) (lf 125352782102604) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364418639) (lf 5682272789415183171592) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473693) (lf 93464394399786) (lf 3473693) (lf 3473693))) (node (node (lf 1279039888305586188) (lf 9150539918246993887276) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571875973) (lf 8855464099248444571744) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108016365720846534) (lf 666609717644263436) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3408201) (lf 114356189331536) (lf 3408201) (lf 3408201))) (node (node (lf 88859811120685952352403462) (lf 9150485880549023481910) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291179273090748661770) (lf 1103475377126588436) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 7305586274501646270484) (lf 62129856716849) (lf 62129856716849)) (lf 3187075))) (node (node (node (lf 1155085) (lf 1026919681288339508) (lf 1155085) (lf 1155085)) (node (lf 1974449) (lf 8855392028460266979400) (lf 1974449) (lf 1974449)) (node (lf 1108007568553951430) (lf 138000118513706) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040505) (lf 909820588183601184) (lf 1040505) (lf 1040505))) (node (node (lf 7822230220957885309060) (lf 8855337961075482624028) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1548445) (lf 8486511196778003169364) (lf 1548445) (lf 1548445)) (node (lf 123709958095056) (lf 7453232278088559411208) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309863) (lf 882802289893998640) (lf 3309863) (lf 3309863))) (node (node (lf 158331889221648) (lf 9150638997438796218412) (lf 158331889221648) (lf 158331889221648)) (node (lf 98531217821735768159698950) (lf 8855491123045232099428) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028488) (lf 738667308461096972) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3490133)) (node (node (lf 25841543503907) (lf 8265105215404137693238) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436465227) (lf 1130512368188047382) (lf 5436465227) (lf 5436465227)) (node (lf 2023669) (lf 7453232284685629177876) (lf 2023669) (lf 2023669)) (lf 94566456066059)))) (node (node (node (node (lf 1335429) (lf 1008922871206674443) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9150666024534118629430) (lf 1417261) (lf 1417261)) (node (lf 131956429430984) (lf 137999044902938) (lf 131956429430984) (lf 131956429430984)) (node (lf 8523817079) (lf 7453277321781414592534) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473613) (lf 1008922874964869204) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 8634112164368642523208) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 52232909840411) (lf 138001460691006) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 7453340379872779288612) (lf 3178765) (lf 3178765))) (node (node (lf 10268885140) (lf 8486529180390187106332) (lf 10268885140) (lf 10268885140)) (node (lf 1556656) (lf 9150593984532266614870) (lf 1556656) (lf 1556656)) (node (lf 8634112179769926238370) (lf 891787498916200456) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473717) (lf 114355115524152) (lf 3473717) (lf 3473717))) (node (node (lf 15235113123) (lf 8043744285419708792884) (lf 15235113123) (lf 15235113123)) (node (lf 57729259986953) (lf 1130496974085505032) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175177901) (lf 7305703363693911605260) (lf 16175177901) (lf 16175177901)) (lf 3539301))) (node (node (node (lf 9463472261) (lf 123153758814219) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 8265105217603160948794) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430134467) (lf 1130500274499485732) (lf 14430134467) (lf 14430134467)) (node (lf 1117028512710705334) (lf 882790193923620890) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161207443) (lf 123155503890528) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220161190) (lf 117656200593484) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101304989) (lf 16845176920) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 7453376409769309945894) (lf 3211543) (lf 3211543))) (node (node (lf 120407060603027) (lf 9150404810258172526636) (lf 120407060603027) (lf 120407060603027)) (node (lf 1613893) (lf 1026940570264436826) (lf 1613893) (lf 1613893)) (node (lf 61029942616103) (lf 6051198665889813790732) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 891820485338775620) (lf 3277119) (lf 3277119))) (node (node (lf 12148056197) (lf 1053941277307781172) (lf 12148056197) (lf 12148056197)) (node (lf 114362699792580) (lf 1130500272888872972) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507192090855) (lf 882782498684698636) (lf 132507192090855) (lf 132507192090855)) (lf 3359091))) (node (node (node (lf 9740205138888510980100) (lf 963856092365504540) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 9150639005135377612858) (lf 4228243495) (lf 4228243495)) (node (lf 1098999269653250196) (lf 137999850078246) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2007261) (lf 84669375119386) (lf 2007261) (lf 2007261))) (node (node (lf 99516071190661) (lf 774704906270769180) (lf 99516071190661) (lf 99516071190661)) (node (lf 105016045559979) (lf 1117021358502264908) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321435) (lf 6493947543058389352456) (lf 15101321435) (lf 15101321435)) (node (lf 3211553) (lf 7453367404769078444074) (lf 3211553) (lf 3211553))) (node (node (lf 846763051944411276) (lf 9150566939844758159404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026930679425286276) (lf 8855473106447699329120) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720617126) (lf 675616916899020812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440973) (lf 130849266532440) (lf 3440973) (lf 3440973))) (node (node (lf 126456052375714) (lf 1035927976699068470) (lf 126456052375714) (lf 126456052375714)) (node (lf 15705137346) (lf 1130512368053829652) (lf 15705137346) (lf 15705137346)) (node (lf 132507191877809) (lf 7305604288900155785236) (lf 132507191877809) (lf 132507191877809)) (lf 3473791))) (node (node (node (lf 80999653353768227677749252) (lf 1008906382290452534) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 8265105225299742343240) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568553853078) (lf 1130507971886301232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 991329) (lf 891820483057057824) (lf 991329) (lf 991329))) (node (node (lf 1252047976952643590) (lf 8486457122796149047324) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1564735) (lf 8486529211176512684116) (lf 1564735) (lf 1564735)) (node (lf 15101296848) (lf 7453250292487068925960) (lf 15101296848) (lf 15101296848)) (node (lf 3244331) (lf 999895881279586352) (lf 3244331) (lf 3244331))) (node (node (lf 158336117121040) (lf 1116987274044571692) (lf 158336117121040) (lf 158336117121040)) (node (lf 127008023044291) (lf 1080989263351119972) (lf 127008023044291) (lf 127008023044291)) (node (lf 1630363545429098538) (lf 7674584201973245181964) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3342681)) (node (node (lf 58827831894059) (lf 9150566945342316298294) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989323) (lf 1130525562327777302) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 81369766494228) (lf 2056439) (lf 2056439)) (lf 1026919677798285323))))) (node (node (node (node (node (lf 155653) (lf 1116992771199516683) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 9150593966940080570422) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1712209) (lf 1130494776270176282) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 936830092259754004) (lf 2056403) (lf 2056403))) (node (node (lf 11544002701) (lf 1116994972370796602) (lf 11544002701) (lf 11544002701)) (node (lf 12550856883) (lf 8265123239698251857992) (lf 12550856883) (lf 12550856883)) (node (lf 53332287348809) (lf 138001997414456) (lf 53332287348809) (lf 53332287348809)) (node (lf 3219847) (lf 7453232293481722200100) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879251) (lf 8043744272225569259548) (lf 118207768879251) (lf 118207768879251)) (node (lf 1432213954964701230) (lf 9150621005030519259220) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 6913024067) (lf 891787497708126216) (lf 6913024067) (lf 6913024067)) (node (lf 3506477) (lf 107759119401016) (lf 3506477) (lf 3506477))) (node (node (lf 2886000675) (lf 9150422829054728552500) (lf 2886000675) (lf 2886000675)) (node (lf 126458200121538) (lf 9150666050922397696102) (lf 126458200121538) (lf 126458200121538)) (node (lf 131407411962027) (lf 7453232280287582666764) (lf 131407411962027) (lf 131407411962027)) (lf 3539291))) (node (node (node (lf 106663500726404) (lf 1053959967663112203) (lf 106663500726404) (lf 106663500726404)) (node (lf 1351106279510458404) (lf 8855337977568157040698) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728595) (lf 138000520839200) (lf 1728595) (lf 1728595)) (node (lf 8523800663) (lf 882787996242837526) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436088337) (lf 981902376712224854) (lf 5436088337) (lf 5436088337)) (node (lf 1098981675319459988) (lf 9150639012831959007304) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 122610245001371) (lf 1130514570432561222) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 8781559996377811468324) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 1035913684658733084) (lf 50029725442067) (lf 50029725442067)) (node (lf 5033746499) (lf 9150639020528540401750) (lf 5033746499) (lf 5033746499)) (node (lf 1603338648727339044) (lf 909801898499457032) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3227961) (lf 130849266401336) (lf 3227961) (lf 3227961))) (node (node (lf 10773132750418740527108) (lf 8486511179185817124916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933166948361) (lf 137997836943368) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574827) (lf 891789696731381772) (lf 69826572574827) (lf 69826572574827)) (lf 3211625))) (node (node (node (lf 11074117765) (lf 1080992560946429963) (lf 11074117765) (lf 11074117765)) (node (lf 8707655931444491223180) (lf 981886981804605498) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 48933972254741) (lf 1130514568150859812) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 7453223280784909303834) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182836931262867980292) (lf 1080990364607578214) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 1035951066443415628) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034767) (lf 7231754255613330292744) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 936839987864404006) (lf 3162395) (lf 3162395))) (node (node (lf 18143888236565) (lf 8265042159511796252716) (lf 18143888236565) (lf 18143888236565)) (node (lf 55531042086981) (lf 8855491117547673960538) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 7010429357724455305228) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227973) (lf 107759119564868) (lf 3227973) (lf 3227973))) (node (node (lf 8412526040113556504708) (lf 8264979114614571089974) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 1130525561656688652) (lf 1663051) (lf 1663051)) (node (lf 16108085478) (lf 909804096448970764) (lf 16108085478) (lf 16108085478)) (lf 3539315))) (node (node (node (lf 13490004101) (lf 1116978479696379932) (lf 13490004101) (lf 13490004101)) (node (lf 11216124826914795126800) (lf 981894675969966152) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106488855) (lf 138000118251562) (lf 48934106488855) (lf 48934106488855)) (node (lf 1126034063100707004) (lf 8191264180520473935898) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 117110136348821) (lf 8486322014807327686684) (lf 117110136348821) (lf 117110136348821)) (node (lf 9224218816401005428890) (lf 8265105231896812109908) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690018385) (lf 8191047997842755108872) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227941) (lf 93465468403754) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 1008900882987483180) (lf 1269911) (lf 1269911)) (node (lf 47833655337027) (lf 1053965466563592288) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129454243913) (lf 7453178237092054122508) (lf 62129454243913) (lf 62129454243913)) (lf 3211601)) (node (node (lf 96768164659336) (lf 7896161326730020814902) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921869) (lf 137998775877654) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506990543024) (lf 891794094777696276) (lf 132506990543024) (lf 132506990543024)) (lf 810742494416699403)))) (node (node (node (node (lf 286731) (lf 102263037575179) (lf 286731) (lf 286731)) (node (lf 129205167038635) (lf 1026920779055136822) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418185) (lf 1130507970409906202) (lf 62127843418185) (lf 62127843418185)) (node (lf 1728691) (lf 7453178242589612261398) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 1008916277895102536) (lf 647185) (lf 647185)) (node (lf 12550824083) (lf 9150593976835685220424) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 138003608223800) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 8191120070829955956772) (lf 3318163) (lf 3318163))) (node (node (lf 14429642899) (lf 981870489130188828) (lf 14429642899) (lf 14429642899)) (node (lf 1564859) (lf 9150666041026793046100) (lf 1564859) (lf 1564859)) (node (lf 15369789635) (lf 1071931485487300616) (lf 15369789635) (lf 15369789635)) (node (lf 3244337) (lf 108858631045176) (lf 3244337) (lf 3244337))) (node (node (lf 11476967587) (lf 9150485879449511854132) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 1080992561886003306) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224444023324234498218) (lf 7453250294686092181516) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 1117012562409111563) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292645) (lf 1035930175722324026) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107586627) (lf 138002265882656) (lf 6107586627) (lf 6107586627)) (node (lf 7986667575) (lf 909809595080851478) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 117657945751638) (lf 1812127763) (lf 1812127763)) (node (lf 31339772698647) (lf 1117002667207360584) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029609626) (lf 1130534361642156102) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293455) (lf 909818389160460326) (lf 3293455) (lf 3293455))) (node (node (lf 10404368996933625331722) (lf 9150666010240467468316) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15235326147) (lf 1117010363788755030) (lf 15235326147) (lf 15235326147)) (node (lf 130307497435301) (lf 74773770731528) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391803) (lf 7453376422963449479230) (lf 3391803) (lf 3391803))) (node (node (lf 12148056227) (lf 8855464075059188760628) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874249) (lf 1130485979237498892) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856897103) (lf 76972793724940) (lf 62129856897103) (lf 62129856897103)) (lf 3441003))) (node (node (node (lf 13221798021) (lf 131949851967499) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 8486529196882861523002) (lf 3288719403) (lf 3288719403)) (node (lf 1531272257522401300) (lf 1130496976098770982) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056427) (lf 8781415875692177211418) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 1117021360649863274) (lf 99516071190675) (lf 99516071190675)) (node (lf 171531867463732) (lf 123153758814284) (lf 171531867463732) (lf 171531867463732)) (node (lf 52232909938767) (lf 7305577260705321746440) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293467) (lf 792726998811541546) (lf 3293467) (lf 3293467))) (node (node (lf 1279039888305635348) (lf 94566456328236) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182403) (lf 1080983765792981082) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 7674512144379207122956) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 108858631192646) (lf 3260743) (lf 3260743))) (node (node (lf 10847144907794593103878) (lf 9150422830154240180278) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979623499) (lf 137998641659924) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913489) (lf 936825694213242892) (lf 62129856913489) (lf 62129856913489)) (lf 3449251))) (node (node (node (lf 221195) (lf 1053936881006100524) (lf 221195) (lf 221195)) (node (lf 1450157) (lf 7896161336625625464904) (lf 1450157) (lf 1450157)) (node (lf 122609976631495) (lf 1103492970789290026) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523604031) (lf 909817289648668704) (lf 8523604031) (lf 8523604031))) (node (node (lf 7822230220957885309074) (lf 8486340029205837201436) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12685107357) (lf 963886876946251860) (lf 12685107357) (lf 12685107357)) (node (lf 6510338081) (lf 7453223270889304653832) (lf 6510338081) (lf 6510338081)) (node (lf 3211559) (lf 96762929283120) (lf 3211559) (lf 3211559))) (node (node (lf 1826967) (lf 8855473077860397006892) (lf 1826967) (lf 1826967)) (node (lf 98531217785703672605851654) (lf 8855473108646722584676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 909804095509102604) (lf 66527500738633) (lf 66527500738633)) (lf 3391829)) (node (node (lf 11812520072) (lf 8855392018564662329398) (lf 11812520072) (lf 11812520072)) (node (lf 1495239061920104460) (lf 1130500273559961622) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811059) (lf 999880487445200916) (lf 811059) (lf 811059)) (lf 1053936877918584843)))) (node (node (node (node (lf 548899) (lf 131948912148491) (lf 548899) (lf 548899)) (node (lf 128655344107691) (lf 8855491097756464660534) (lf 128655344107691) (lf 128655344107691)) (node (lf 101553310987325458780586000) (lf 1130514567479771162) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 7453232285785140805654) (lf 2007253) (lf 2007253))) (node (node (lf 9961593105863934033926) (lf 131951596798028) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1387139475112869924) (lf 8855464086054305038408) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12691900407449987498056) (lf 1130512370872401982) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3260681) (lf 792723701350400036) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 8855446047466539712540) (lf 84122774184073) (lf 84122774184073)) (node (lf 12752224432) (lf 9150566962934502342742) (lf 12752224432) (lf 12752224432)) (node (lf 15504007331) (lf 882780299661443080) (lf 15504007331) (lf 15504007331)) (node (lf 3375413) (lf 999910174259494968) (lf 3375413) (lf 3375413))) (node (node (lf 12013854883) (lf 8265096207105371308084) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 1130488177992351752) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726117) (lf 765688909446594572) (lf 15906726117) (lf 15906726117)) (lf 3424613))) (node (node (node (lf 2483200005) (lf 1080987063388209159) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 8486457139288823463994) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 138004682096672) (lf 14295916739) (lf 14295916739)) (node (lf 16577781975) (lf 999881587628425238) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 1117012564556841050) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 116556688949324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832853205) (lf 1130534361910591562) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 7453340380972290916390) (lf 3227925) (lf 3227925))) (node (node (lf 12550643867) (lf 810742499382820908) (lf 12550643867) (lf 12550643867)) (node (lf 14161633475) (lf 1008926171754922074) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 5534689831825006821388) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 8781560010671462629438) (lf 3522875) (lf 3522875))) (node (node (lf 12148121765) (lf 9150620987438333214772) (lf 12148121765) (lf 12148121765)) (node (lf 110514274869385) (lf 1130494775330652172) (lf 110514274869385) (lf 110514274869385)) (node (lf 110620845065368920025317422) (lf 8191210129628363997196) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3162479))) (node (node (node (lf 581639) (lf 810733705034629148) (lf 581639) (lf 581639)) (node (lf 3154468903) (lf 1026922978078392378) (lf 3154468903) (lf 3154468903)) (node (lf 1098999269653364884) (lf 1103492970520854566) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056413) (lf 909811792090693658) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283283) (lf 136349643423864) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629402) (lf 1080990361923141708) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756520526) (lf 6493929528659879837704) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3490077) (lf 93465468141610) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 954857687458938924) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377182341) (lf 9150612004428334268512) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 8781316788803793485836) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195211) (lf 1071971067906162768) (lf 3195211) (lf 3195211))) (node (node (lf 12282290339) (lf 900819989488533558) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 1130496974890811412) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454063665) (lf 7453160227091591118868) (lf 62129454063665) (lf 62129454063665)) (lf 3219847))) (node (node (node (lf 42333143965709) (lf 1080962876816883764) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 9150539933640156676168) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 1130525563669954602) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040497) (lf 111055640920096) (lf 1040497) (lf 1040497))) (node (node (lf 1237015) (lf 9150485866255372320796) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 8855446078252865290324) (lf 12685058221) (lf 12685058221)) (node (lf 15101313244) (lf 747672310840082440) (lf 15101313244) (lf 15101313244)) (node (lf 3326247) (lf 936845485422542896) (lf 3326247) (lf 3326247))) (node (node (lf 1297089471455658000) (lf 1053936879261270060) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 118210990497987) (lf 9150639028225121796196) (lf 118210990497987) (lf 118210990497987)) (node (lf 1925227) (lf 7231862344203410636812) (lf 1925227) (lf 1925227)) (lf 3539285)) (node (node (lf 32438747504683) (lf 9150548930943806783542) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436465223) (lf 1103492969447112726) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 7305676346494193844244) (lf 2056437) (lf 2056437)) (lf 98961147199499)))) (node (node (node (node (lf 1597573) (lf 1053958868151468043) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 1080963974583681078) (lf 26941055131685) (lf 26941055131685)) (node (lf 15034097864) (lf 1130534358689366042) (lf 15034097864) (lf 15034097864)) (node (lf 8121147495) (lf 792716003695263766) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731785) (lf 1026937273474383956) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 8855473093253559795784) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 1130525565012131902) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195149) (lf 7453367401470543560740) (lf 3195149) (lf 3195149))) (node (node (lf 10268885128) (lf 9150611967044938924060) (lf 10268885128) (lf 10268885128)) (node (lf 1540272) (lf 1008923972731666518) (lf 1540272) (lf 1540272)) (node (lf 1876069) (lf 891787499989942280) (lf 1876069) (lf 1876069)) (node (lf 3506485) (lf 999913472794427448) (lf 3506485) (lf 3506485))) (node (node (lf 1351717) (lf 9150548929844295155764) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1130500272620437512) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 7453277316283856453644) (lf 15906676909) (lf 15906676909)) (lf 3359079))) (node (node (node (lf 10000343173) (lf 1053967664244621323) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577741) (lf 963872583295090746) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430134419) (lf 137999715598372) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 891797393312579610) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 1035953268822163556) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 1035947767908483148) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832803997) (lf 138003608305758) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 7674755353052736733222) (lf 3227927) (lf 3227927))) (node (node (lf 120409073885339) (lf 819749698637578284) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042021443) (lf 8634112174264247173210) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 6124985642184786214924) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 936856480538820676) (lf 3309887) (lf 3309887))) (node (node (lf 15369412773) (lf 9150666023434607001652) (lf 15369412773) (lf 15369412773)) (node (lf 936859236700815496) (lf 137998104985612) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131957436268774) (lf 8191237151226128269324) (lf 131957436268774) (lf 131957436268774)) (lf 3391859))) (node (node (node (lf 9740205138888510980100) (lf 981870490875019292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 1053944575842664506) (lf 7449468967) (lf 7449468967)) (node (lf 1761367) (lf 1130525563401519142) (lf 1761367) (lf 1761367)) (node (lf 2007229) (lf 7453340374375221149722) (lf 2007229) (lf 2007229))) (node (node (lf 117108257235077) (lf 9150395794262824747036) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911211163) (lf 128651317035084) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321431) (lf 693629113164054536) (lf 15101321431) (lf 15101321431)) (node (lf 3244321) (lf 909820589123387434) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 981879285223211052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 9150621011627589025888) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243941) (lf 6272586616372495335436) (lf 62129454243941) (lf 62129454243941)) (lf 3457357)) (node (node (lf 11879637157) (lf 1053942375476985910) (lf 11879637157) (lf 11879637157)) (node (lf 15705260235) (lf 1130514567077117972) (lf 15705260235) (lf 15705260235)) (node (lf 132507057660081) (lf 7453178241490100633620) (lf 132507057660081) (lf 132507057660081)) (lf 136349643374599))) (node (node (node (lf 81000833945388945089052676) (lf 1026920780799967286) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 8634040106774604464200) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 1130514568956166192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 925793) (lf 936856480001851424) (lf 925793) (lf 925793))) (node (node (lf 10256777044238822162438) (lf 8634031075386093895708) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576148527) (lf 9150611997831264501844) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 765686709349597192) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 909831583300042808) (lf 3260715) (lf 3260715))) (node (node (lf 1297089471455658000) (lf 7822239241346715402292) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 117661167575234) (lf 1117018060370149476) (lf 117661167575234) (lf 117661167575234)) (node (lf 1630363545428901930) (lf 738667310608580620) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359067)) (node (node (lf 58827831861283) (lf 981884782781349942) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 137998776467478) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 81370840236052) (lf 2023651) (lf 2023651)) (lf 1053941275965161483))))) (node (node (node (node (node (lf 286725) (lf 100064014286859) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 1008906380545622070) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53331750412365) (lf 1130496975293464602) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 8191291198819703324692) (lf 2056371) (lf 2056371))) (node (node (lf 94568470126724) (lf 102264782962746) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388643) (lf 9150566955237920948296) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769431) (lf 134703730999352) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227907) (lf 7305676355290286866468) (lf 3227907) (lf 3227907))) (node (node (lf 12282175639) (lf 8855401011470265925660) (lf 12282175639) (lf 12282175639)) (node (lf 1432213954964668462) (lf 1035944470984310868) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 106993846205060452603936802) (lf 909801896486043656) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3522861) (lf 909835981346619448) (lf 3522861) (lf 3522861))) (node (node (lf 3422904355) (lf 837768495193604148) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 1080990362862747750) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 765688906225369100) (lf 131407411765419) (lf 131407411765419)) (lf 3277151))) (node (node (node (lf 1089541) (lf 1008926169741606923) (lf 1089541) (lf 1089541)) (node (lf 1351106279510458380) (lf 9150485882748046737466) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5839167571) (lf 16844783648) (lf 5839167571) (lf 5839167571)) (node (lf 8523800631) (lf 7453376400973216923670) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 1008923974476496982) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 1053952272424058952) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 1130517868967493702) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211535) (lf 936838888352776228) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 8855491083462813499420) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 1053959969005453398) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 8781559980984648679432) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3277113) (lf 1071978764487606328) (lf 3277113) (lf 3277113))) (node (node (lf 10773348923200854310916) (lf 9150593965840568942644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 1130534357481406472) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129856929871) (lf 909804095509299212) (lf 62129856929871) (lf 62129856929871)) (lf 3228009))) (node (node (node (lf 13221601413) (lf 1117021358502264843) (lf 13221601413) (lf 13221601413)) (node (lf 8707709976289488486540) (lf 8486511182484352008250) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531272257522516036) (lf 1130525563267301412) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 13872496543862660726840) (lf 7453232287984164061210) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10182981046450943836164) (lf 1117019161626607718) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 171527639580724) (lf 1053965465221333068) (lf 171527639580724) (lf 171527639580724)) (node (lf 69825498701915) (lf 7453115184498247565320) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 91266445148198) (lf 3195163) (lf 3195163))) (node (node (lf 18143888236557) (lf 9150485875051465343020) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681079912863791333380) (lf 9150639022727563657306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 7231790286609372577804) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 936857580050448454) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 8486340043499488362550) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 1130534357749841932) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040935654) (lf 8191264172823892541452) (lf 16040935654) (lf 16040935654)) (lf 3252619))) (node (node (node (lf 13490135177) (lf 85772108546076) (lf 13490135177) (lf 13490135177)) (node (lf 11216124826914795126800) (lf 1080973869248512072) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 1130507971483648042) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800671) (lf 909811794104107034) (lf 8523800671) (lf 8523800671))) (node (node (lf 117110136283269) (lf 8855256896282189807644) (lf 117110136283269) (lf 117110136283269)) (node (lf 1548475) (lf 8634040113371674230868) (lf 1548475) (lf 1548475)) (node (lf 53332690018337) (lf 693629116385280008) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260709) (lf 999892582744703018) (lf 3260709) (lf 3260709))) (node (node (lf 1564827) (lf 8486529189186280128556) (lf 1564827) (lf 1564827)) (node (lf 56630151028807) (lf 9150666047623862812768) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755017) (lf 76969572302860) (lf 66527500755017) (lf 66527500755017)) (lf 3244369)) (node (node (lf 11812520100) (lf 8043735279319965663286) (lf 11812520100) (lf 11812520100)) (node (lf 42336231399437) (lf 1130493676490096662) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 909808493555613716) (lf 974931) (lf 974931)) (lf 900814488306286603)))) (node (node (node (node (lf 548875) (lf 1026930672914726923) (lf 548875) (lf 548875)) (node (lf 129205167022243) (lf 8855473083357955145782) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388905489) (lf 1130511268944838682) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056518695862450) (lf 693636811892932630) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385035) (lf 1080973871933161544) (lf 385035) (lf 385035)) (node (lf 6863008549520194945170) (lf 1008916276150272072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865737) (lf 16845176888) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178761) (lf 765702103586127908) (lf 3178761) (lf 3178761))) (node (node (lf 118209782145171) (lf 8412724189696705167388) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564855) (lf 1080980467258097748) (lf 1564855) (lf 1564855)) (node (lf 15369789603) (lf 7453340364479616499720) (lf 15369789603) (lf 15369789603)) (node (lf 3260721) (lf 1071965570347876408) (lf 3260721) (lf 3260721))) (node (node (lf 12013838499) (lf 900818889976905780) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1117021358905032810) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 7674611223571009454092) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309923))) (node (node (node (lf 4630585349) (lf 1026943867054456839) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292621) (lf 1053944574500241466) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107586579) (lf 138002668584992) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 8781559988681230073878) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 1008926173499752538) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 1035944469373550668) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224362949183415074970) (lf 1130517869235929162) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3326223) (lf 91265371144230) (lf 3326223) (lf 3326223))) (node (node (lf 10404369013426366930954) (lf 1080949680932519964) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 13624729795) (lf 8412724223781565628506) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 1071931485487562760) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440955) (lf 7674755366246876266558) (lf 3440955) (lf 3440955))) (node (node (lf 15369281699) (lf 9150611980239078457396) (lf 15369281699) (lf 15369281699)) (node (lf 57730333745161) (lf 1130488178260787212) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 1071933684510556172) (lf 69826438324327) (lf 69826438324327)) (lf 3457387))) (node (node (node (lf 73735) (lf 136347898544135) (lf 73735) (lf 73735)) (node (lf 3288719399) (lf 8634103149472806371386) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 1130500274633703462) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056411) (lf 7453277323980437848090) (lf 2056411) (lf 2056411))) (node (node (lf 117108257235091) (lf 128653062029418) (lf 117108257235091) (lf 117108257235091)) (node (lf 1531963) (lf 1035953265466703948) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 7453151213295266594824) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375389) (lf 792726999885283370) (lf 3375389) (lf 3375389))) (node (node (lf 1279039888305635340) (lf 8265096202707324796972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125908377215173) (lf 1117012562812010586) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143297191) (lf 666609716570521612) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 999907975907491910) (lf 3293511) (lf 3293511))) (node (node (lf 10847144912192639614982) (lf 837769594705231926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979639883) (lf 1130493676355878932) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856913457) (lf 8191291194421656813580) (lf 62129856913457) (lf 62129856913457)) (lf 3473785))) (node (node (node (lf 352267) (lf 1116987275789402156) (lf 352267) (lf 352267)) (node (lf 16174686381) (lf 8265096218100487585864) (lf 16174686381) (lf 16174686381)) (node (lf 135804653068487) (lf 1130514568553513002) (lf 135804653068487) (lf 135804653068487)) (node (lf 69826438225983) (lf 909818389160312864) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7822230218758660702340) (lf 9150422815860589019164) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548469) (lf 9150566961834990714964) (lf 1548469) (lf 1548469)) (node (lf 53332287299617) (lf 738665112659066888) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227943) (lf 96764003024944) (lf 3227943) (lf 3227943))) (node (node (lf 1827007) (lf 9150620983040286703660) (lf 1827007) (lf 1827007)) (node (lf 98531217821732469624815622) (lf 9150621013826612281444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 76972793528332) (lf 66528037642313) (lf 66528037642313)) (lf 3424597)) (node (node (lf 11812503688) (lf 9150539923744552026166) (lf 11812503688) (lf 11812503688)) (node (lf 1495237412451287052) (lf 1130507970141470742) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 738671706507608084) (lf 679987) (lf 679987)) (lf 1080958476085461003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495530507) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944578930204834) (lf 9150639002936354357302) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 101553901350691461298454544) (lf 1130517866014703642) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007221) (lf 7453250300183650320406) (lf 2007221) (lf 2007221))) (node (node (lf 1140957193) (lf 136349643374668) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112869908) (lf 9150611991234194735176) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 12691900407449987481672) (lf 1130514569895690302) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 3293449) (lf 909817289648832548) (lf 3293449) (lf 3293449))) (node (node (lf 84122707067016) (lf 9150593952646429409308) (lf 84122707067016) (lf 84122707067016)) (node (lf 1556668) (lf 981902374967394390) (lf 1556668) (lf 1556668)) (node (lf 15772442819) (lf 882780300735184904) (lf 15772442819) (lf 15772442819)) (node (lf 3391797) (lf 111057654333496) (lf 3391797) (lf 3391797))) (node (node (lf 15235080355) (lf 9150539922645040398388) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745223) (lf 137997836353544) (lf 57730333745223) (lf 57730333745223)) (node (lf 15906726061) (lf 8781415867995595816972) (lf 15906726061) (lf 15906726061)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 1080987063388209163) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125901) (lf 9150539925943575281722) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916691) (lf 1130494776941264932) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 1071939182069088278) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 119856969007194) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 1035945568885194828) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1130525566220091472) (lf 14832853149) (lf 14832853149)) (node (lf 3293461) (lf 7453367402570055188518) (lf 3293461) (lf 3293461))) (node (node (lf 14698127515) (lf 819749695282135084) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 8855464095949909688410) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 5682263784414951669772) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162431) (lf 7674737355146901635140) (lf 3162431) (lf 3162431))) (node (node (lf 11611185285) (lf 1035926878798266420) (lf 11611185285) (lf 11611185285)) (node (lf 114912455614601) (lf 1103475376589717516) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361578709332567638062) (lf 7305793435686459179020) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3285391))) (node (node (node (lf 1122313) (lf 837755302798901276) (lf 1122313) (lf 1122313)) (node (lf 4228243499) (lf 8855473085556978401338) (lf 4228243499) (lf 4228243499)) (node (lf 1098995421161226388) (lf 1130514568285077542) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2056381) (lf 936833390257569818) (lf 2056381) (lf 2056381))) (node (node (lf 99516339658901) (lf 8043555121041219354652) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414164371814563866) (lf 1117019159478976588) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913288357932669026382) (lf 7453160220494521352200) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3522845) (lf 1071950177184972842) (lf 3522845) (lf 3522845))) (node (node (lf 103914386137229) (lf 8043744281021662281772) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276696404162) (lf 1026943868799320160) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1071983720075411622) (lf 5682272791614206427148) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3375437) (lf 999913473465630800) (lf 3375437) (lf 3375437))) (node (node (lf 15503515811) (lf 954863182198439990) (lf 15503515811) (lf 15503515811)) (node (lf 129207314768067) (lf 1130507970007253012) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192107217) (lf 693635710233821204) (lf 132507192107217) (lf 132507192107217)) (lf 3416479))) (node (node (node (lf 42333143932933) (lf 1116991673835913268) (lf 42333143932933) (lf 42333143932933)) (node (lf 3691421747) (lf 954873080621727816) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951382) (lf 138000118644778) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1040481) (lf 6979780640) (lf 1040481) (lf 1040481))) (node (node (lf 47832446984211) (lf 900805695837372444) (lf 47832446984211) (lf 47832446984211)) (node (lf 12685058205) (lf 9150593983432754987092) (lf 12685058205) (lf 12685058205)) (node (lf 123709958095056) (lf 6494019600652427411464) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162411) (lf 96764003287088) (lf 3162411) (lf 3162411))) (node (node (lf 158336117121052) (lf 9150666019036560490540) (lf 158336117121052) (lf 158336117121052)) (node (lf 127007083520195) (lf 1053967665586847844) (lf 127007083520195) (lf 127007083520195)) (node (lf 61030076604459) (lf 7305649320498383061004) (lf 61030076604459) (lf 61030076604459)) (lf 3359063)) (node (node (lf 58827026571307) (lf 963870384271835190) (lf 58827026571307) (lf 58827026571307)) (node (lf 6376005711) (lf 1130514567211335702) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 7453250299084138692628) (lf 2007251) (lf 2007251)) (lf 954862082686615563)))) (node (node (node (node (lf 1335443) (lf 1080980466318344203) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 1116992771602710582) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107839688) (lf 137999715434528) (lf 16107839688) (lf 16107839688)) (node (lf 8121147479) (lf 909809593067438102) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 1080980469002928212) (lf 3288473609) (lf 3288473609)) (node (lf 1098981675319574692) (lf 9150620998433449492552) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1558297154224275482) (lf 138001460822078) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244301) (lf 882795692824231972) (lf 3244301) (lf 3244301))) (node (node (lf 10268868744) (lf 1026906485403975708) (lf 10268868744) (lf 10268868744)) (node (lf 1597507) (lf 9150611998930776129622) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 7674755336560062316552) (lf 57731139264581) (lf 57731139264581)) (node (lf 3522869) (lf 114356189265976) (lf 3522869) (lf 3522869))) (node (node (lf 29140078338083) (lf 963869284760207412) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874309) (lf 1130514566271811592) (lf 57729796874309) (lf 57729796874309)) (node (lf 1080994218402152620) (lf 792710506137124876) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3408231))) (node (node (node (lf 11074084997) (lf 1080989262411497483) (lf 11074084997) (lf 11074084997)) (node (lf 130303739076749) (lf 8486484160886587736122) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1130507971080994852) (lf 14698569923) (lf 14698569923)) (node (lf 8121032793) (lf 909811792090497050) (lf 8121032793) (lf 8121032793))) (node (node (lf 7748434236364146507923) (lf 1080989265095950436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 1117012562409111628) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008927827197329564) (lf 1130534363252768862) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277079) (lf 909818390100131878) (lf 3277079) (lf 3277079))) (node (node (lf 120409073868947) (lf 9150422824656682041388) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412161093) (lf 8855473103149164445786) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 6272559594774731063308) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 8191291225207982391364) (lf 3350935) (lf 3350935))) (node (node (lf 15369281669) (lf 1080962875072053300) (lf 15369281669) (lf 15369281669)) (node (lf 110514207752328) (lf 1130507969470382092) (lf 110514207752328) (lf 110514207752328)) (node (lf 131957436268774) (lf 882782499758440460) (lf 131957436268774) (lf 131957436268774)) (lf 3424627))) (node (node (node (lf 1188989884648439812) (lf 1026906487148806172) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 7449600047) (lf 9150666026733141884986) (lf 7449600047) (lf 7449600047)) (node (lf 48934106587159) (lf 137999850209318) (lf 48934106587159) (lf 48934106587159)) (node (lf 1941725) (lf 882790196339834906) (lf 1941725) (lf 1941725))) (node (node (lf 117110136316053) (lf 810733703289798684) (lf 117110136316053) (lf 117110136316053)) (node (lf 9224227824150620029098) (lf 1117024657037197388) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070935) (lf 7305604282303086018568) (lf 14967070935) (lf 14967070935)) (node (lf 3277089) (lf 8191264189316566958122) (lf 3277089) (lf 3277089))) (node (node (lf 990895282651873428) (lf 8486511174787770613804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276495052932) (lf 1035951068054077536) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500755045) (lf 693631312187310092) (lf 66527500755045) (lf 66527500755045)) (lf 3490125)) (node (node (lf 11208532105) (lf 1080963973643862070) (lf 11208532105) (lf 11208532105)) (node (lf 128657491845314) (lf 1130525562193559572) (lf 128657491845314) (lf 128657491845314)) (node (lf 132507124990160) (lf 693635712381304852) (lf 132507124990160) (lf 132507124990160)) (lf 1080949679992307723))) (node (node (node (lf 94568470126724) (lf 1116992773347541046) (lf 94568470126724) (lf 94568470126724)) (node (lf 12550840499) (lf 8855401035659521736776) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1130525564072607792) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162371) (lf 107758045659168) (lf 3162371) (lf 3162371))) (node (node (lf 1252047979033059334) (lf 8855392004271011168284) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 69823216705591) (lf 1026937271729553492) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 765686710423339016) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 104459510726712) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 9150404814656219037748) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 8855491124144743727206) (lf 126457260597442) (lf 126457260597442)) (node (lf 1630361895557480490) (lf 8191093036038052151308) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3440987)) (node (node (lf 90067113590792198824411146) (lf 8412724203990356328502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 1130534358420930582) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 7453340371076686266388) (lf 2023635) (lf 2023635)) (lf 1080962874132037643))))) (node (node (node (node (node (lf 548869) (lf 1080966172666970123) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 8855464076158700388406) (lf 102815948431523) (lf 102815948431523)) (node (lf 53331750412361) (lf 1130500273828397082) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 999880487445659668) (lf 1859795) (lf 1859795))) (node (node (lf 139275) (lf 954873082366558280) (lf 139275) (lf 139275)) (node (lf 12282388627) (lf 981894678385999944) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 138002265882680) (lf 66526426882121) (lf 66526426882121)) (node (lf 3252619) (lf 7453250307880231714852) (lf 3252619) (lf 3252619))) (node (node (lf 14429659287) (lf 9150548916650155622428) (lf 14429659287) (lf 14429659287)) (node (lf 11732696719070832541742) (lf 9150639019429028773972) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15504023779) (lf 74772696727560) (lf 15504023779) (lf 15504023779)) (node (lf 3178801) (lf 108857557303352) (lf 3178801) (lf 3178801))) (node (node (lf 6644129827) (lf 7822320306140008218676) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453701) (lf 1117019159881777254) (lf 44535120453701) (lf 44535120453701)) (node (lf 129207851638955) (lf 7231889365801174908940) (lf 129207851638955) (lf 129207851638955)) (lf 3318163))) (node (node (node (lf 872488965) (lf 1053962166686400523) (lf 872488965) (lf 872488965)) (node (lf 1351104630041640972) (lf 900822188511789114) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6107603027) (lf 138001460477984) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 7674755344256643710998) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1080981568514555990) (lf 1543675923) (lf 1543675923)) (node (lf 34638441930791) (lf 9150666034429723279432) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029675210) (lf 1130525565549002822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244303) (lf 7453250308979743342630) (lf 3244303) (lf 3244303))) (node (node (lf 50031738707987) (lf 9150638988642703196188) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624713411) (lf 9150666042126304673878) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727093284) (lf 936823495189987336) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3309881) (lf 130849266532408) (lf 3309881) (lf 3309881))) (node (node (lf 10773348927598900822020) (lf 1008905281033994292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333810761) (lf 1103463281961631756) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856929839) (lf 76971719983116) (lf 62129856929839) (lf 62129856929839)) (lf 3342697))) (node (node (node (lf 11074183301) (lf 128651317035019) (lf 11074183301) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 9150593969139103825978) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1531272257522515988) (lf 137999715991588) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712122612) (lf 765696602806763546) (lf 16712122612) (lf 16712122612))) (node (node (lf 10182981059645083369476) (lf 126454038773862) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1405189058262908980) (lf 1080987063388209228) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 53332690001999) (lf 5534689829625983565832) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 7305703380186586021930) (lf 3244315) (lf 3244315))) (node (node (lf 15944730714125) (lf 900814491930394668) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 1053962168028708954) (lf 117111478853827) (lf 117111478853827)) (node (lf 127008828350631) (lf 7305577262904345001996) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 8191291226307494019142) (lf 3211591) (lf 3211591))) (node (node (lf 56628540203047) (lf 8633913996089433210934) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829174317131) (lf 1130485979774369812) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 909804097522712588) (lf 1974385) (lf 1974385)) (lf 3375481))) (node (node (node (lf 109961364447364) (lf 810742501127651372) (lf 109961364447364) (lf 109961364447364)) (node (lf 1369155862660497424) (lf 1117002666804346952) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 103367511432038939215151174) (lf 1130511270018580522) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523735135) (lf 999883785980543002) (lf 8523735135) (lf 8523735135))) (node (node (lf 6641530511650192507012) (lf 9150404801462079504412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12685107381) (lf 8855401042256591503444) (lf 12685107381) (lf 12685107381)) (node (lf 6510338129) (lf 909801896485847048) (lf 6510338129) (lf 6510338129)) (node (lf 3309861) (lf 1071950177185366058) (lf 3309861) (lf 3309861))) (node (node (lf 1826971) (lf 9150611975841031946284) (lf 1826971) (lf 1826971)) (node (lf 56630687899719) (lf 1080987064327864416) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642341) (lf 882782497342226444) (lf 66528037642341) (lf 66528037642341)) (lf 3342673)) (node (node (lf 96768164659336) (lf 8486457137089800208438) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 936830091722489876) (lf 974899) (lf 974899)) (lf 94563100622859)))) (node (node (node (node (lf 286739) (lf 125351037075467) (lf 286739) (lf 286739)) (node (lf 102266125508770) (lf 9150620988537844842550) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192781) (lf 1130512368456482842) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 909809593067241494) (lf 2040053) (lf 2040053))) (node (node (lf 647179) (lf 1117002668952191048) (lf 647179) (lf 647179)) (node (lf 1482805) (lf 8486529204579442917448) (lf 1482805) (lf 1482805)) (node (lf 66526963769417) (lf 138004682096696) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211529) (lf 7305703376888051138596) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 8486511165991677591580) (lf 14429905047) (lf 14429905047)) (node (lf 12819325111) (lf 1117009264277127252) (lf 12819325111) (lf 12819325111)) (node (lf 15772475619) (lf 7305793433487435923464) (lf 15772475619) (lf 15772475619)) (node (lf 3309873) (lf 936859778536783928) (lf 3309873) (lf 3309873))) (node (node (lf 15235063971) (lf 1116991671688069172) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 1117024657439916144) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224435015574619766954) (lf 765688908372852748) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 1026943867054456843) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 1116994970222952506) (lf 130304007577771) (lf 130304007577771)) (node (lf 14430150867) (lf 138003608223776) (lf 14430150867) (lf 14430150867)) (node (lf 16712130775) (lf 936831191771381782) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 1053962169773539418) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508503) (lf 1080980466318344268) (lf 65424767508503) (lf 65424767508503)) (node (lf 9224371956382669815962) (lf 1130525565817438282) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178773) (lf 91266444886054) (lf 3178773) (lf 3178773))) (node (node (lf 10404369013426299748362) (lf 1116978477951549468) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14161600707) (lf 8855446081551400173658) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 999873891047030792) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473723) (lf 8191264200311683235902) (lf 3473723) (lf 3473723))) (node (node (lf 125905692565667) (lf 1026919679543509044) (lf 125905692565667) (lf 125905692565667)) (node (lf 99135754527527676485877828) (lf 137998104789004) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 69826438324303) (lf 7231979437793722482700) (lf 69826438324303) (lf 69826438324303)) (lf 3506539))) (node (node (node (lf 188423) (lf 136347898544139) (lf 188423) (lf 188423)) (node (lf 4228259887) (lf 8855464078357723643962) (lf 4228259887) (lf 4228259887)) (node (lf 121510330671253) (lf 1130507971215212582) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056379) (lf 8191147086930162090010) (lf 2056379) (lf 2056379))) (node (node (lf 99516339626131) (lf 1117024659184746608) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576050203) (lf 1117018059967332428) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 666607517547266056) (lf 69825364451407) (lf 69825364451407)) (node (lf 3440925) (lf 909820588183715882) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 8486457131592242069548) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111478853765) (lf 8486529217773582450784) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 8191020978444014092300) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 999910174930747466) (lf 3342663) (lf 3342663))) (node (node (lf 10847144912193109417990) (lf 8265042165009354391606) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829979607107) (lf 1130494775867523092) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584210993) (lf 76972793987084) (lf 7584210993) (lf 7584210993)) (lf 3539321))) (node (node (node (lf 614411) (lf 1008905282778824756) (lf 614411) (lf 614411)) (node (lf 16174686381) (lf 8634031099575349706824) (lf 16174686381) (lf 16174686381)) (node (lf 122609976533143) (lf 1130517867088445482) (lf 122609976533143) (lf 122609976533143)) (node (lf 14093884494345342271550) (lf 91266444738592) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 7822230220957683957892) (lf 837755301054070812) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548461) (lf 981901275455766612) (lf 1548461) (lf 1548461)) (node (lf 123710025212113) (lf 6494001586253917896712) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260711) (lf 1071953475719856176) (lf 3260711) (lf 3260711))) (node (node (lf 122058542629014) (lf 8855491092258906521644) (lf 122058542629014) (lf 122058542629014)) (node (lf 98531217821735768226848774) (lf 1035953267077333092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757368004680) (lf 6272631652368769122316) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473749)) (node (node (lf 1400875) (lf 954863185017077814) (lf 1400875) (lf 1400875)) (node (lf 1495239061920055308) (lf 1130511268676403222) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1666396739890462770) (lf 7453223277486374420500) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1116987273641295883)))) (node (node (node (node (lf 1204357) (lf 8456339467) (lf 1204357) (lf 1204357)) (node (lf 128655344099490) (lf 1053942376819408950) (lf 128655344099490) (lf 128655344099490)) (node (lf 132506252353737) (lf 1130525562596212762) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023543) (lf 7305703369191469744150) (lf 2023543) (lf 2023543))) (node (node (lf 2214731789) (lf 963886878691082324) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 1026930674659786824) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1130517868430622782) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 1071946878650089508) (lf 3326217) (lf 3326217))) (node (node (lf 84122707067016) (lf 1008892086894460956) (lf 84122707067016) (lf 84122707067016)) (node (lf 12752224432) (lf 8855446079352376918102) (lf 12752224432) (lf 12752224432)) (node (lf 15772442787) (lf 7674737322161552801800) (lf 15772442787) (lf 15772442787)) (node (lf 3424565) (lf 1071967769371164728) (lf 3424565) (lf 3424565))) (node (node (lf 12013887651) (lf 954862085505450036) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1130493675550572552) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 7231916387398939181068) (lf 16175177957) (lf 16175177957)) (lf 3506533))) (node (node (node (lf 4630814725) (lf 1117015860944044043) (lf 4630814725) (lf 4630814725)) (node (lf 97318390243469) (lf 954865384040333370) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698602707) (lf 1130496975964553252) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 84666153697306) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 1117015863091724384) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 1117010363385823308) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305045) (lf 138002668781648) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 882796792335859750) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 8855256905078282829868) (lf 102814874558611) (lf 102814874558611)) (node (lf 8338874188302428700867) (lf 9150612001129799385178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 666609712812425228) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 891820484265033796) (lf 3244351) (lf 3244351))) (node (node (lf 15369347237) (lf 9150639001836842729524) (lf 15369347237) (lf 15369347237)) (node (lf 114912455598217) (lf 1130496974353940492) (lf 114912455598217) (lf 114912455598217)) (node (lf 110621361578709332299202606) (lf 7453367388276404027404) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3482023))) (node (node (node (lf 1188959098322862084) (lf 900805697582202908) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 9150620990736868098106) (lf 7449468971) (lf 7449468971)) (node (lf 9003002017000365523092) (lf 1130517866820010022) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007277) (lf 84668301377562) (lf 2007277) (lf 2007277))) (node (node (lf 117108525703317) (lf 9150359765465805717532) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414162721943142426) (lf 126452293746764) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195735) (lf 675614717875765256) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178785) (lf 7453340383171314171946) (lf 3178785) (lf 3178785))) (node (node (lf 121506572181645) (lf 9150548925446248644652) (lf 121506572181645) (lf 121506572181645)) (node (lf 954873085387358340) (lf 8634112177562782056544) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1108012517094375590) (lf 7453160222693544607756) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391821) (lf 122052770775128) (lf 3391821) (lf 3391821))) (node (node (lf 15503646887) (lf 1008906378532192310) (lf 15503646887) (lf 15503646887)) (node (lf 14631395522) (lf 1103489670777962516) (lf 14631395522) (lf 14631395522)) (node (lf 132507192107185) (lf 7231817312605183361044) (lf 132507192107185) (lf 132507192107185)) (lf 3383707))) (node (node (node (lf 42334217805837) (lf 98966248079412) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959857203) (lf 8043744296414825070664) (lf 3959857203) (lf 3959857203)) (node (lf 1108003719927611542) (lf 1130534359763107882) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991345) (lf 909831583300042784) (lf 991345) (lf 991345))) (node (node (lf 1252030384766599174) (lf 85770363306012) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 12684992669) (lf 1008922873220038740) (lf 12684992669) (lf 12684992669)) (node (lf 15101313232) (lf 7305676339897124077576) (lf 15101313232) (lf 15101313232)) (node (lf 3195179) (lf 1071953475720118320) (lf 3195179) (lf 3195179))) (node (node (lf 1297089471455658000) (lf 1080958477025542188) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 127008023060679) (lf 9150666049822886068324) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545429098570) (lf 7453223273088327909388) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3227993)) (node (node (lf 58827831877675) (lf 8634058111277509328950) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 1130517865746268182) (lf 5302214727) (lf 5302214727)) (node (lf 2007219) (lf 909808493555810324) (lf 2007219) (lf 2007219)) (lf 981883680853491723)))) (node (node (node (node (lf 1597587) (lf 1117009263874179083) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 900822185156345914) (lf 24741897609229) (lf 24741897609229)) (node (lf 16107962577) (lf 137999849668640) (lf 16107962577) (lf 16107962577)) (node (lf 8121147447) (lf 82470351863830) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1117009266021957716) (lf 5435957257) (lf 5435957257)) (node (lf 1098981675319574676) (lf 1035937873914544200) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1558297154224209946) (lf 1130534361105285182) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260685) (lf 7453376408669798318116) (lf 3260685) (lf 3260685))) (node (node (lf 1269787) (lf 8855473069064303984668) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 1026938371241181270) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 909801897425715208) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408183) (lf 122052099637304) (lf 3408183) (lf 3408183))) (node (node (lf 29140078338053) (lf 9150566944242804670516) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120437257) (lf 137997836812296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 792710507210866700) (lf 1957999) (lf 1957999)) (lf 3457383))) (node (node (node (lf 13221568645) (lf 1117018059967332363) (lf 13221568645) (lf 13221568645)) (node (lf 6936768500368374268044) (lf 8634058113476532584506) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 1130511269615927332) (lf 14698569875) (lf 14698569875)) (node (lf 8121032761) (lf 6272631660065350516762) (lf 8121032761) (lf 8121032761))) (node (node (lf 1220629) (lf 1117018062114979940) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 119855223881804) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 8191264187117543702566) (lf 3293463) (lf 3293463))) (node (node (lf 981886983818403986) (lf 837764097147093036) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 55530505183301) (lf 9150621008329054142554) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 6493920523659648335884) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 936856481612562500) (lf 3547567) (lf 3547567))) (node (node (lf 125906229502117) (lf 1116991672091082804) (lf 125906229502117) (lf 125906229502117)) (node (lf 114362699792520) (lf 1130512367516958732) (lf 114362699792520) (lf 114362699792520)) (node (lf 131957436268774) (lf 8781532961585907662860) (lf 131957436268774) (lf 131957436268774)) (lf 3473779))) (node (node (node (lf 1188989885118226438) (lf 1053928084913078300) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1450033) (lf 1080966173606936634) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1130534359494672422) (lf 52232775721031) (lf 52232775721031)) (node (lf 1941693) (lf 891797394520850458) (lf 1941693) (lf 1941693))) (node (node (lf 99516339626117) (lf 819740899189112860) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150620029082) (lf 131949851967564) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160269373654) (lf 7453178234893030866952) (lf 123160269373654) (lf 123160269373654)) (node (lf 3293473) (lf 909820590197129258) (lf 3293473) (lf 3293473))) (node (node (lf 990895282651873420) (lf 8855446056262632734764) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276696404100) (lf 8855491120846208843872) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 57731273498697) (lf 7231817308207136849932) (lf 57731273498697) (lf 57731273498697)) (lf 3539277)) (node (node (lf 11879637129) (lf 1116992771199696950) (lf 11879637129) (lf 11879637129)) (node (lf 128657491845314) (lf 1130534358286712852) (lf 128657491845314) (lf 128657491845314)) (node (lf 132507124990128) (lf 81367618813972) (lf 132507124990128) (lf 132507124990128)) (lf 1116978477548142603))) (node (node (node (lf 10470137988) (lf 100065759707190) (lf 10470137988) (lf 10470137988)) (node (lf 12148170915) (lf 9150548940839411433544) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 1130534360165761072) (lf 48934106603593) (lf 48934106603593)) (node (lf 3187075) (lf 999906875724562464) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044238822162438) (lf 9150539909450900865052) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 69823216705583) (lf 8634112170965712289876) (lf 69823216705583) (lf 69823216705583)) (node (lf 7181475939) (lf 7305703361494888349704) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 104460584468536) (lf 3375405) (lf 3375405))) (node (node (lf 2617548835) (lf 819754096684089396) (lf 2617548835) (lf 2617548835)) (node (lf 1035945575462789314) (lf 9150639029324633423974) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407546245291) (lf 738667311682322444) (lf 131407546245291) (lf 131407546245291)) (lf 3473755)) (node (node (lf 90068884478223274941366282) (lf 8486511180285328752694) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 137999044313114) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 7453376399873705295892) (lf 2023603) (lf 2023603)) (lf 1116991671687872523))))))
set_option maxRecDepth 524288 in
private def p28496 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x302c7f28c05202205a40f98be120fe0aac604507f98162ffc0b68c1702d22f8432a864b18060c6c13881db03be17046008b9311aa1004806507d8086020283dc655062541e614e89b9034214bc5ba507785f241d632a831496c719e45b14a1382c641d410c86550c0a17e415d831304e219cc50950758c0a17e432582bb142d41ce0b182baa0df1934327906ea0e31934327802700522ef45ea906f815e054c09f506d87f240b4609506b84f20bf41695069980a15d46094ba182d20af25ccc25f200d09960278b99049609948348ca7174241ac65d4b99809e2e6463a8c6920d70e6402f506987fa0fe4833d02d194531461fe83f918a1416613b9058979303dc05580a7179141963e886f4a0c7009c02b50618c9a192c6368f9318d1417e3e286eca0bb1b6c82dc7c50d21415e035905698a331547c98c5081ff013c049901901fd4166149819505a51ca63eb8728a0af05946015055814202745ca47098dee1c2413150538052015a828c5cd04cd413e3e9869aa09b19343258c03182614f47c98c0ea0971a8c04950498a463f9e2f78fe70f1d411e3338b46a08b010c03e504380da01440c1902f03fe1bac820c7d30ded40fe1da8066a02f405c376503d80a240ba81dc09300f61a8c3e88698a07300e403e503787f60ffc65146878d4e024a33fc0930d461a9c33f86870d1a1d2480ad01500b540d63e28748a0671bc43c3874ca06305f410b502f8306072a816c64d0c960f6a815c32308ca0dc2814c575064612641e950279f26329a812c6bb01ed408e05581651809408602b800301ed09961328092a03f01e4130869b0e131f4c3844a138c9e192c4e4893703ee284a80ed01901251c3e3878092a0371f1435d50198d76405e3e286a68e1f1aa47c080f684cb1aac132868b8d161c3a80ac00706d5404e2ba8bf4a02301ac0368c04a01f1f4435b4bcd8282050c03e804117993fbe0278feea01b013c015809b1fab015c0498fd50d19401e32a831a987f1ed43644b97987e2e5c1c68c40978b193c325900891ab1954328864f0c9623545e28c7f200e402e12090098322085a803c26b11a9401629b837098ff2354802826b18fd401662f88d50432059460d806b200e40140508c32a00f3f340b68cbca00b09340288fd6a00302847eb4bc5978a23541198c7700da08dc63f824b02da32f47e6816917fa013c61980a101261a8c33f8707043209827efcfdf0dd13ffe3e886e8978b2f1446a8fff1866025c03486550ca2400463b824702da05a40b28cbd17fa306c0a2804f1f9a1a0c049825303b6317a801c7d30d8940065e288d51ffe30cc04b80690432193c326864b0456085c62480210062059460d814500f21a6433f86c302da05a41ef8cbd17fa32cc055849902553ffe32a86510c9e192c12282491ffb062c10b4ba58fa21d1252dc7d30d49235646a8fe518ee30cc0b6816902ca32f45fe8c1b1f9a2f7c52d809701362f145d28ffb8072020252dc0ab009e01b4327864d0c961a0c04981f303ea296c0948a3f0d86131433f86d702e51a0e055804f0d053fe6036824b01423fd27fbc051039205c437487d10dad3fd60b880931faa1b5a7f9c67f0d1a015a7f8c14100f93fbe05580930d071a8c35286a70cfe1a0c34386d70d8a1aec0b9812b098203e27f6c6bd0f6a1bba7f5c0f700ae3fa635b8fdf8fa21a324aac6d90d631f4c35848d59fbe193432586030bf205b40b48165197a2ff446a8cb31f2632ac23d846512a93f9e3eb87b89fcb193c32582129fc71afc0c181c91fc31a2c3784fdf8c9a192c0b68165197a306c7eec49907b632ca7edc6f101261a2c3554fd9830607227ebc26101261c1c7eac7d10d45235660d8c3317be1954329864d093223547e9c15f02ba3f46020808097bf05040a1814517be2f147e7c04100f93f36326864b07fa0fe47e5ccab1f2632ca7e4c9791f8f19cc4ba4fc58ca6180c2f9834d08a13f0e0dd8f909f6f17142ef41959f6e1ca20c9c193032a18327e0c10905793efe3e487158faa1c527dec61504f60a7a318c6311f513eee0c780229f73184c21784bb01ae114a7dbc7d70e253ed621384468f7b1ef42f7476d8f961db23bdc77b0fae1b327d9c49d05a63ec63c0878b0e613ebe3b48fad8fae1dea7d5c65f062d3ea630786469f4f119c3b487758fae1dd2170c64f05be0b8414482108e2f1f2c38b4fa5803a007c28c4fa385e2198a7d0c6110a5a19742284f9f88fe3e7621284449f37005c00f83569de336e41108ef09f3306340c58f8a9f2f062c1084231831608c41074f95865a0f5a7c9c32d07bd3e4630a82ed05390e467c88d27072234627c8cf871a520e5468b4f8f8dd23e363e8870685c7193c17482e29f17193c17147358fa21cd27c4c2ef0cc53e1e1d3838f1a353e161be863306f53e0e3a58f818f6a1af27bfc2e704fa0a720c7c18d031e18327bec0ad01d11926307864888f31f443b0447388f217f42394f7988ea11cc3198f789ef70c9c1eb4f7987623dde192837c9eeb0ed41be4f73876e019a7b8c3b506f517d621c843b0c1617d414e8f6f838206c40114f6d8afe084a7b5c191041d1e463ea87909ed3182c2fe81d705793d9e30585fd02c6059415d4f65879612827b1c54d1ebd3d8621984350045169e2d285a701253d7e0c881d89ebb13047adc4290935104620584111591) (q (ReplayFast.packedGroup 6 0x192c0c481d903b640b4641806f0aea323c2e0854d0b8e4014613908518f2026c0fa8264a00b01341548255184a026c0494c83992a0aa46434c31854a40540b2804d0c9a192c8159005055230c45cb818903b2321c29b8f9307be3234641831d07320daa5cbc04d00aa19343258c431f260f7c620831d064e11945cb8368986340540268165054a40ac8028bc50c9a192c6188c6d20c20f7c2328c75063a428a802c64d0c9632547c983df1926008418e8465200a0762618c06d20564054026864d0c9609548068c2b1f260f7c6188c29063a1194851c39906d140ae5e29015023e05d40b2902b0aea414e63282a918c530de8068c36a0570a9480a8165009a414c85185372056323c2a68c930552320a647cc9f0552323a851c64b03b217140c48c48a0a701bc5e2901502ca192c85185c500de2f140268537205615346498c2920a631a2851cc9f186631dc829c25520194056160811f02ea059c0b28163009a2f9c5f18bed17f22f1404d909b17d201b412a80930d461a9c3e887c50d1a1d2482982a521462fd42ba901517f9428e026864d0c963e4c1ef8bf100420c7419381d917de14dc84fc38d06d5414e0b1816717f2426c0b28bed05822f9c5e28be904aa2f8c04d804d00da024c35487b50e721a9c3e287490d461f44346901521462ff280ac04d0c9617142a6853717e22fec1cc9014a06313a420a42c182ce05940b1804d20a60b045f18bed17f2026c12c909b214a427c04986a70f8a1bb4325864f1fb207248188be8a14b059483d42c180aa0b0485290ab8136415461150a5a0a64294853c2591009423e325864f1fb207248188c20900b01344f887870de2072400780051fd50b068298167009a192c32790a504b2201416089f10f0e1bc47ec81c9204340c463949f1809a1a5435f9020900b429412c9053009a026c04a8baf20de08b45e58c21014e3f647f680f68583429412c9053009a192c16087b50d521bbc0e481cf0016423a2d3c4011f990b06852825920a6058c0b286050bf20714160811f02ea013432590ab214e27c440290ad04da170450d8c330b42169c80bd017039d42b632789cd1fca24ec0fb8c2093e3414c0b181650c0a17e40e282c102ce194c300864b0cda13342628c330b8a17042ec8c310aae30b427a83ab13e20ddc4e750ab8dba1af4852905302c6059430285f9038a0b04326864b13f619b484b82710b8230ca852d05302c6059430285f9038a0b040b3804d0c9a193c8388c271936026c02b868d0d221a4c3e887c50f6a1adc36d90a701ee03f44fd80a509924292854cc2b1f2630a2853c6dd0d7a0134326864f01ee03f405284c1214b04fc0a08172a14719b418250a18f6a1ce284ccc210e9e307284bc04d0c9a193c07b8171014a425a829d09902ca195418b816320a62eac013816717f2426c0b28bed04b22f8c04d804d213e3f527f9cff30d45414e0b1816717f2426c0b28bed04b22f8c04d804d213e024c35187d10d1a41bc8298bc6a13f01b40348be9213b08b45d5509b8c9a192c1fc83fd17ea3e4c5f8509982ca0134326864b0c9e0ac48388c270136015c346868f0fa21f4c35186b70d364214046824d04a631e46328fe5045a085c10c8bbd003a01e484bc141027d42160b28c270136059c64d804d0c9a192c8428bd5014e03e42328c931f26325403783f9012542160b28c270136059c64d804d20de2ef4034908501253ff6055806d059e0ac4094907920361b1a52dc0150126296c3404c398c96193c61c8ffd18c1423e0498537080217147e6474f8316423a365c06b0d951d0e3e287428e771cf43a7422d8c96193c11682128d970c04094873b0f0e1b2a7dfcfbf20ed4256352809288f3024c20a84790d45424e04d8c1ea12302a40538c0302c62f9a5ddc141028a29345dd508f8c96193c1158214a11b41740b8508b8ce22de2844c2cf025141fe026809500f2016482d869ca0f302ac07b50438cf22a32395c7d50e553e36026809b02e203dc63fd01b0db52f263da86fa96c719c459246fd8dfa1e1c3504a4d846e41124dcc6711371284e37e80150f0e1a224e3cb63171926062ec85c092df1aac049476b8faa1daa435c27705291bd613b82d28b7b0f7c64a44cf8dea3e341304175a00e41d40b28175099e41d4325826b04e205a47f2896f180a16f443585f383be046a2dec64b1806094c82185370b5216f463f44cf8c9609ac4b94175a0ea059483a900702ea133c0b489c6899f19542f986050c021944325864f03b6300414e852f099e26024e3cbe1181218142fc864b0c9e300c15e82ab138d133e0d08a4c82eb284c0b2864b02ea41fc50b8a130c0a17e42678ba093ef19dc5c544cf8caa17cc30286010ca2192c80381db20f230020bac21914263f9460281f3202241fc267821b043e301c5d68bff02d22f8402781750f0e1bc47ec8c0303be2e4c04d802b201a015c34687d102da1adc60b84d101f905d65ff8be1009e1afc36f8bc9008201f40a0867502e9133e10c8a131fca30140f9901120fe30040b48be10c9a18142fc864b02da305c5ff84cf13ee0af40ed9006899f013c26684cf01fa1af43da86a90dde024c7ec809b180607745c9507784ee0a4a509d07720fe302c10c8fe51426319283fd07f210f059483a508587f240b464a5083992a0fec64f50818316085283fd0770432) (ReplayFast.packedGroup 6 0x192c327817d0306085c5f446a182da195418b816b04662f8c04d81f517c201ac5f3816d17da096402686f10f0e1aac04986ed0f8a1cdc37c86a10c9a18042fc864b184a2fa40c182cf060608142d78bfd0b8a17042ec855717ee3e4c1f88bf4984b07d40b58be100d62f8c04d864b0c9e084c116821905822eaa5ddc2b1214d1ade326864b07f60ffc8544265849a192c2e285c10a6e171c0e58f8f04cd08ce11982650c961adc126825304b6308c6108c3317763f9235bc1f517fe1adc1558c2498b3085c6104c3b82da309a604c37d179f0e1402d47bb8faa1eec2f74bbb84da170235bc04d0d6e41e25d9c21903f91ade35e87b50dde423a132cc1f046707d404d823302da0994601905718b6401c35b8c5f04d630c4325864f0426312c12b8fef0282050c0a28bcf1f9e2eca35bc64b0d3709c42e04683808601fa132c65506360994155816d013607d40268c09191602ac3418c3b05f61a343e886b701f21184644468383ea3024035809b009a1d3c5dd8c630d06094c04983f9205a321a17dc04d05fd08ce04d81f5009a0bec119869b18b2302c63c80ab20f23e3435b8141028a1f4461c8bbd0d1a0164526802b1879316617d82330136429a119c2fb01e607d40b7809b009a300c62780ab20f2323c7c686bb176605040a187c5179e1cdc7e78233189630d612a82cf06010bee07981f502de026c0268c811806313c03580ab191e2ecc17d814102862f3c7e782190466312c12a82cf20f6293461a802b030231640fe86f90dee1f143e986910d761b6402c80f9090605e2119c219009a08b41198c4d186a093c015826100ae416c38542fb991e2ecc0fa8c0301360134325864f02e2320c36e82fb059e1ed4625870d042608b410c82611899323e0fa8c0300d6026c026864b0c9e05140b88c830dba0b3c3da8c4b0d3e084c10c802700f1320e055806b0d8e04a2640c2ab05623202630c1f5181602ac079816f01360134329864d00b21a343e886b701f2116c27c84de98730e146308c97187232441d18c9898c30ea464c4c3983ea302c055809b009a30e407c86b70fa21b5c630817309c2106a630c143028a2f545de8c51808201fa61cc45b1932118c6498c01864a0dea5e5c04d00bd1b1e32686c70d8a1f143e986bb0db203e45dcc17313e3116c27084de85ff00ac02b42c1804e2f2a132c09b03ea1a6c1328c0705fe30043a782c118090bfe04d81f5009a192c0bf880513e2096c3c38c1b0de230e2132c69b04ca026c02690790d6e1f4434682ff20c62ee234dc09b049a201217fc04d20f21af43da86ef0d6e1f44346809b0c960bfc402805704b60014015869b1873073429b85c49797051403c469b98ee1d3c62442ff81360b06129880484cb013413290790d6e1f4434686bd0f6a1bbc04d804d0c96201402b824d04a6096c002802b1872073411685370b8a31da132c09b03ea20141268253180e08b460241f58c9a192c32781670582405413281f518b6307c6478c4b1fca085c10c801d004204fc1ef814118aa01bc628909302e23e3436e90910f6a2f3c34f906f00f22eca0fac1650caa192c5e290a305fe07d420083f507fa3f342e285c10a9a32942ec831685ff01b4037902d18d907d68518bc504ca40540b3816502c601340fa8c651842026c17f80930d4e1a6c3e2800320490bfe5e28c210ca617e4325864f0c0609741278c7718c217142e085d90a9a13d4637847b18d213a42328b1b05fe28e234dcbc51842026c0268ff283eb1a6c132901502ca01340fa800320e203dc12a901c83eb1a6c1329015009a193432781f5027e02947f5469b80aa026c82a8c83184507d602a81f5215605940fa907f0282428c1329015023e05d402680930d461a9c3548bcb0fa21f143da869b0dae1aec39c821d03ee03f46118c7902e61324183507f84aa092c63c41f5a146405408f817502ce05940b1804d0ca617e4325864f0c0607d46418bcb0126095412b81f9184e327c2e285c10bb2153427a8c9708f6324c274846514712f2e1329015009a1a8c35387d10f8a1b5c35d80f7014e425c5d7906f1795320e08f81750c96026c04f8c2d205a320c61541f58282047c0ba804d012a1a6c0fa8fd48d3702548518265202a0594026807920fe1a7434d83850f8a1f4c35d86a501fa024c22d846504aa095c6498c9f0a9a0e02851cbc504ca40540b38165009a326c6178c73013601b412a90a301261a8c35387d10f8a1b5c35d9096a147059c842902d195d099680a816702ca099464d82a91915421632583f707f6329c65e90538a9a17127ebc575195d09961608165009a1934325864f04ca424c6278c1f186231446478c4b1fca085c10c801d004204fc1ef814118aa01bc81587d30d3601e45d9822d189a093c7eb502b8db205c2647c2c118a230c40b28c4f2126013403682551fa931460138029176641bc5e74c318c9a192c62842658c9a192c13283f908020ff47e685c50a9a0f6c651426582ca013461887450fa21a34132802b191e40ac6134c8f84ca00ac61887450fa21a345e2804d191e3084815c09b00ad401612e8c76991f30c43a487c50d4e40540369004990715d44c08c3284cb30c43a487c50d4e2f1480a816520a609940369005187909960b29015178a414c618874b0f6a1af43a487c50d4e1d143e8868d054a047c0ba816700aa))) (q (q (ReplayFast.packedGroup 6 0x193439b867f082a138426a87490e961f143da86a70d7a024c12a8c0518e605ac26f8be908b602ac07c44d5809a19341b7836b08b60c8c26f84d48cff0e642de90070c9617042ec85c50a6e07d41168bc5202219fa39bc04d045a2f140fa90110c96171429b85bd07321ab480385c10bb2171c818867f98de095433f46ad8c9a192c3b287670f8a1cf43a486ad06d6024c18e832304aa0f7c636447989d211e22ded0070c9617042ec85c50a6e08b41b081f5178a404432985f90c9e180c2de81751816301460c8c1502d205b41cc8bff09ea11ec5f08c1709d2119433f81f9147116f6803864b0b8217642e285370b7a327465b816902da0e4c5fd8737197516f62de8745184e0e64026816917c602ac232805f1fd203e23a2cc3b185d16f61cc90070c9617042ec85c70b8a14dc026864d0b7a12fc0b68233192e02ac3a7836b0e8a1d2c3e887b50ec21af420a89f101f11d3e0038c608b7b0e6432585c50a6e01342de805f0d1a1f443a2836b064613522dec399200e192c2e085d90b8e171429b804d0b7a05a43a7873781561cda2dec64d0c96325c27484150eca1f143a4836b063a0c8c2de474fa00e192c2e085d90b8e01345fb84e9082a017c82d87648e6f013423280f91f060dba350c64b20a50f3e12a82cf0022004c09783cf040919fe026867e89ab0134326864b195e3e4c1ef8ca7063a0c9c26a46999f2632ba1f8c22d178a31940fa9011009a1934325802b030200540ff831d0aea16f2132d03719560fdc6594233993605ac5f6422d83ea013432586a1045a17042e3823304ca300c60f8c5b186201ac04d80930d461f4438383f104ce31321f8c265183e026c0fa8c0300d608cc02686a118b630c404986a30fa21d84325822d0b82171c2ec8c5d18ae0b0627483ab08290996119864b045a171429b86a103ea013432782c1182e30bc035809b0e6e0fc463e826502fa060c34c43f18c9617042e2864d0c0217e42ec8557196a3e4c1f88cae8e6f024c35387c50dda192c32786f1205e408234cc21718e50b06119864b045a171429b81f5009a193432782c117fe026c8368699042e00840be83df0de201bc6094699a02230140c186f0858308cc325822d0b8a14dc2e0804d0c9a01ac16086990dd21bc41fc83fd21511ba604e809f1846176461646998c96193c0be818318b10b0603582330c9608b42e285370b82013432686010bf2193c04d855706c23e4c160817d000a060c10b906107f23f52160c5c70de2072c1fa83f90dd232b43e885d90e0e099c63d42338c9608b42e0823302d2193c34c8259049a094c63282c118f11a66325822d0b8208cc0b4864f189e09541278c4b189a0b061368212845b08cc0b4822d0582096c12e8c4e8583317c12c8c9e845b1cdc11981690d4207d4026864b0c9e08b462f8c1b1866327c65e8fcd00d6024c35187d10d1a0b0463b821703160bec624465584e20c5a160c1f5183601ac0268fcd01261a943e986f70d8a193432582cf030607f410c8bdf1fba04b2116c737046605a435081f50c9a192c1168c5b1936305c1608c73059e19541fd83ff204e32ba32ac2c118e6060c0fa8c1700d60134326864b01261a9435387d30f8a1bdc3a482050aea32bc7c983df194e0c74193853d09ab427c65042c183ea305c035804d0c9a192c3278217004205f40c583df188a32bc01583fb0de2024c29b853d0d46329c3e884d4845b08cc0b48655062e100439b81f5009a193432582c102ea300c1169011180a41a404985751f260f7c353904d181e0c7419387c5181a1d2484f422d83ea0134325864f042e08b4010817d175a01a401380930de21a8c29b853d0fa2303c26ac68d18110b062008737009a01ac04986a30fa21a345f582c105f64262160c4010e6e013403580930d4e1f143a48beb184a1aa43da87850d461f443468699046605a4325864f0e9e19b426a849918da084c116821905822f023a7c06b0c96193c6328213045a08641608bbc89ab1cdc26a84e518e207d432a86530c9a08b43a7815f1216051417d8bb0984b0134326864b0c9e0f0c1ef8021063a0c9c10b8c67189630948304beb88021cdc026806b01261aa43da8739046605a4326864b07b62faa612c53d213d2fae326864b17d6318c64a4beb8cda0b3c18146ab8c9a192c32786ab184d1cde11981690d4207d4326864b0c9e026c04e809517fe309c6178c3318462ebc116902d18421aae61582cf0aea126451f42338d4208cc0fa804d0c96193c5f08be717f201ac39b909b0d562fa410b8021184a2ff412d8c810de2027404a909d17d532062fc86030a6e14f45f884750705309611981f517c21a845fc864b0c9e1aac5f48be70426426c39b806b009a17142e0853719021bc4126826d17d51bc67ed81ca8d5708cc3508bf921362f9c39b81f517c201ac026864b04a630945fe85c50b8214dc0e586f10f0e1aac0498c81813a027c5f585d917ed30961198be704a61a845fc909b03ea2f84326864b184a2fd4631c4990aea411a612c737009a19343258f9307be2fc418e83270a7a2fbc1c6836b0e9a1e1c37881ca8d4308cc0b58be70e6e07d45f0806b02da2fb412c8be301360134326864b0d42072c29b8c630b8a2fac5fe853d17e23e4c5fa83fb01261a8c35287d10fa61a6437b8c2517d20b3c2ba820498c7195412f83168e6f) (ReplayFast.packedGroup 6 0x4940a08121200e07d41168bc520220134326864b01261a8c35286a70fa21f4c3e286d70d8a1bdc3a986bb0b6216f47c9867f186630ec61583cf0aea0f4410080770432020c5d7467f824604940a0816b200e07d41168bc5202219340a181450cfe2f8422d84df09c205e233fcbc7175629345f545bd828230a40a1814517b22efc5268fcf176631022d8c1f5045a2f14808804d01261a8c3e886d7200e30845f4873708f7293461b43f18282048480381f5045a2f1480886a118522fc46348c93028a0954181cbbf149a4034620416f8242401c0fa822d178a404402683f10b4e0c0c0b782c111aa095c04986a30fa21b5c23d85b102e230ba2d8c47b045a2f1409083f103ea0c0c0b782c111aa095c80385a72022193432584990b623e4c6158fef17e916c609081f5045a2f148088c291fde2fc223dc1f5045a2f1480890070242169c02683f1060605bc16088d504ae024c35287d30dee19343258141024a11ec2de8ca688f704940a081f5045a2f1480890070242169c02683f1060605bc16088d504ae024c35387c50e921a943e986f70c9a192c24c847b1f2630ac5fa8143028a2f6c5e08a4d1f9e08645cb447b8932419a160d007045a04842d3804d0c96170435082c10bb232a43b28ca50f8a0eac02fc69100bd0c0e11690070242169c5e283f103ea4044026864d0c9605a423d82cf04aa024c2d886a30d4a1f443e987610d8a1bdc1608129001e08141818ca7197a3e4c7eb430383ea08b45e29011009a024c35487b50e72048418145a78c9a192c33f85a7194e421434c467f8c96170435085d9194e0fd465245b1828208b45e2812107e205a423d8255059e07d4808804d0c9a192c04986a30d4a1aa43e887d30f6a1d8437b8739058216c46538cbd0b7b30bc7c98143028a32bc5ee8bc30aea3f3c10c82008b6311ec12a82cf0607126426a866d06051356326864b1f950b060909007045a192c2e086a10b8e17646538c2919520b04652447b8c9a192c6498c9b1f26126464a43f1a0c21264639412183ea08b45e29011009a13542de8121183630146048257012504865d884d5045a2f14326864b0c9e04841f88a3f08f605b46328c9f162215d464a447b8c9a0484325864f07e228fc5218be509aa0d840fa86010bf205bc46a85ad0aa228f21f8c12117ca2ec402683f108f605b461d8c8317d911ee5f285bd09aa07d41168bc5202201340b788d508f6024c12b86bd01562fa223dc3f1177a02ac33f43f197ca16f426a812307e205b435e8bd4824304845f28bb10b7a13540fa822d178a40440268bef17f6024c5dc83610c9a17e4325860308f605bc2d888d497f72f940fa822d178a404402686a30d4a1f443e9868d0d8a04ac00180ab00b20e645fd4bef82422f945d885bd09aa07d41168bc5202201340938bbd01261af45dcc16d0e97319412b8c9e8d7b08b45e281f5009a1934325816f11aa095c5f48c7308ca12645f08c6d0d7a0f7c3da831d064e1d2c1b4838d18cd08ce1198bb917c12ef635387c50d761a8c3e886d717ca2ec40b88bbc8cff2f94326864b17f212645fa83df0cfe0c9c5f74be5976216f426a81f5045a2f14808804d01e605a41198c65193e095c04986a50fa61d4c588902919292c460fa822d178a40442de804d1762135464f8c6504ae024c326864b07be19fc1938c908243049409083f102da13541f888d502d20d841168bc50c9a17e4325860308f62f542d8c25717d231cc2328b110b622c525eac3f102d2401c1168141176216f40fa8bc52022013404986a30d4e1f443e2868d0d762ef40a282ff17c211945e18a4d201a311217fc04d1756293417f8be4977b01343a28be308ca03e21f8c141176216f426a900703ea08b45e29011009a319464f8c2704ae050c0a2809317aa2ef43528a4d1f9e1f4c61e82190d021bdc1f843078cda0c1a5cbc1f5045a2f1480881fd040206046248c450aea2e5a604c4d503ea19343258bad07be19fc1938c0c980705c46104bff808a01f25e9cc2102862f4a5fbc0930d461f4436b817897d72fa45d58be51f9e2ece0c08bb297c3013407c4bcd864e0f7a5d8c1f5045a2f1480885bd009a135435680930d461f4436b902d175a2ec4610873702e208b45e28141028631445e94bb189aa40b45d681f5045a2f1480885bd009a1ab404986a50fa61bdc1678bcd03fa08645d84bcd89aa07d41168bc5202216f402686ad01261a8c3e8868d200e00145e6839900b52ec626a902d175a0b3c0fa822d178a40442de804d0d5a024c35187d10d1a401c5d88399179b01340ed82ff188d2ec60fa822d178a40442de804d09aa1ab404986a50fa61b1435187d10d1a401c0ed805b0006009c0158129183a2f345d84bad845a2f140fa8a3982ea41a460d49f18aea0f4a3a7c14102e11cde1168bc5184207d46028bb7028a05c2356c255200919fe35187d10d1a0134016838d00b116f626a836104cb40b413244d5a00e193432585c10bb213541fb83f307b632b226ad0070c9617042ec85c50a6e08b40fa8bc52022013432685bd09aa31d465b82550726024c35387c50e920f6c1b58323196113562de864b0b8a14dc0fa822d178a0134326839909aa19fc1b5831d06460f7c615467fa0221d243e286a70126095461044d5809a08b45e281f52022192c2e285370b7a0e6435685c10b8e)) (q (ReplayFast.packedGroup 6 0x1eee196837a800f001c5cf479d800e2e723a9c00717351d2e0038b948e93001c5c84747800e2e4a3a2c0071745133e26781fe80af423402b473980d602a40a181288e6f145401147018e321bde3db870082b716442f1415982b619840ac4647807201fa317c62f0c8d1bb61538da48dd3029405683f10d931b240a281431a911b266b581471bc91b1e12786bc8d8b1bb43e286aa8d8739cc0a18df68d7b028413043f180da0b3c1f881288d7705c402fc06d0dba1b643da87d30df61b1402f46b787fa3aec1da8eb88d5b0b2476d86431dbd1aae03686db0df205c40ff86a98282086481c46a785de090234dc051056241e234cc2190101080603682050402060410c90451d0516be02680568b4f051473643f1840a2f2436443cd8cc20c4a17fc2ab100908b60ba8e1305523aaa0bac2b1054e3872093d07502ca1a9c83a864d0c0217e4325822d024e2d1c13885c11686154c2d788d4824f08b40ba907502d21a640b681270932316c6458c7304a60aac7f19078845b41d40b681690c960bfc116869b14710bfe83a864d0c0217e432582fe845b1a64037864b079a12646178c5b18e6169c1298183045a171465a853707e10bfe13885c105fd16be2d48b3a85ff154c46a82ff0b4616ba353c26b1fc91a963e886c28d4701a404c8221006201e22d3c5a718e51a8600f835c8d33013c0288be68d2300841ae467f86ee11da2dec03f1ee516c632585c08b5f16845a045a78aea32f20e5c0510395024e354809289ab01447fe426580a20ac4132447b8cee2d2a1f8c0a30de10f3e20b85e2878f2e9434643038a7e1eec3ce42ff8c9a192c5a58b430b5a2cf2160cc7f02f1099680b80928467094c7ec422d8c9626020fec74703eb1f4c3a9405b809a024c35187d10d1a016c00286f082df09c42f141238126406407c4121a0ba05e204fc2b11009017e102800f0251015682d86f8800f192c0fa8007013a027c02a8c07182a40b44c08bac80ab001c04d822d178a0154326864b184240b4615805f186615d409082f902d21d1424c811b115d0486003809b205a30ac1168bc51842017c61985750c9a192c3278c2702420b3c51f83c914590486003809b205a30ac1168bc51842017c6198575013a308c04481f52022309c35582cf185e05ac5f180ab0242076c60e4121809a00ac0c08a130409017e003809b0c961ba42e04007845a07d4326864b0242001c6078f930d422eb2003c123024207d41168bc520220134326864b0c9e07f40b6816b0466017c00383f11f2605bc13286c50fa61a9404986bd21060b3c5218a3f0d6e16bc6194265825604b405582cf17d905be116812102da08cc0fa8bc52022013433f86990125001e02f81fd02da048c090864d0c96193c0a082c1000e09947c99083059e290c51f85af09aa0f1c514400782820b0402f822d024207f40b6823302d6048c80381f5178a4044026864d0c96024c35186a50fa21f4c34686c50dee1d4c0b782ff1f260c0c055812f059e309c64a8c3913e2001c02c430397da2fd41e789f085ff324c16785bc8583017c116812103fa05b4119816b178a19fc2d8405f845a04840fe816d04662f143508c6907e2324c167805e83fb048c09081f5045a2f1480882c103fa08cc0b488d504ae30845f4902305fe04ac36287d320550bfe1168bc503fa0b04090823311aa095c610814117a605146288bb683fb0b0411690070242169c09181f5178a4044026864d0c96024c35287d30d8a1d4c83a816911aa07f4095801101562fc45f48f9308f507f60fa822d178a404402680930d4a1f4c3a98123200e193432581fd06063e4c17f8011015611ee4f88bf485ff192c32683031f26401c0fe81f5045a2f14808804d01261a9c3e286bb0d4a1f4c3a986a30fa21a3409182ff17c630ac4f880f908b611ea17fc64b0c9a3e4c0a081f5045a2f14808804d01261a9c3e286bb0d4a1f4c3a986a30fa21a340919007028a0bfc5f0845b08f627c45e08a4d201a310a23dc04d063a001c5e7837a86070504090900703ea08b45e2901118522fc40a2830283fb05040fa822d178a40446108be9028a11ec5db416f9866327c5ef82cf043204bc00781fc824f2fe424c8bf482470484116864d0c9605bc0b6816b024608cc09386ad07e23e4c3509083059e1af435b86908d7b2ff41fd8bf48d6f013464143f182d605b409081f5045a2f14808804d18522fc41f880ab0d8d1ab65e28c690d4219fa119c23304aa095c64986a1193d08ce5e28c6518d21a843564127824605bc0b5816d024207d41168bc520220134326864b01261a943e986c50dee0fc47c986a10d32049c094800f015608148098bfc824f05bc09186990d4e1f1435d86a30fa21b5c0b684bf0c9a049c1678233184d1a6635187d10dae08b45e28c0287e32fc46348c9301564222091c16f02d604941f8809100be048c348c6b71865048e1168bc5024219fc0488123024a050480381f5202201340a181450d320fec8168bf517b62f046518a4d1f9e310c10c802b030207f437c87c50d0a1a4435d801500b22f8418e838508b60dea34cc1250c96193c26a83cd078a28b233fd06107f631da02fc121200e07d41168bc52022013432585c10d4217646548c69194a0eac2de86f90f8a017a1f8c16f02d605b41168bc507e219fc356874a8cff05bc0b6816b07e2) (ReplayFast.packedGroup 6 0xa72116c5c30b82143c2c7420184aa0b3c1008d83028a025c35d42019d560b3c12a84cf04020cec6f881131c2608b405586ca86770cec1ad4201859e09540a08143040237c437d8113214208b461a44cf80723aac167825503c2019c741838503020cec1028df10df21bec81a86dd214230d4152822d015a04440b5845b1d7e133c04580a31d7616f41da8eb51d720c7c1b444cf82f2139475e435b83c23a0a19dc18104aa02a401983f10d521f5a0c2c1851d523b247268ee9063211745d940c380660a44061426186560d6a0c2c185099e3b3c72483191ce20cec67c8bc1049a028406380a100fe05040b886df0d161a64130433b9ce23924767824d06761a065db85ab8556235219dc0a10d7e403c34586d704c205c410c8141028a40e46c541a78a12163a063c06b00a200940208043008a16bc6fa8e871db21a3c054817f05221ac43708681018e0cec0d344cf830a060c267821d01322e8a267c1850b56394c6b183190e4602845168e430086060c03684cf04321ef466f86fd1fa2376a37ec0290df91ef60c180a100da133c10c824d207205043de898185561f2e0b48e0a8e4738f42d5c185063216ac0b482428b572cf40c287230b5602840c1806d13021f2c2674b93a0ba05ca4c0cb930142060c0368981099e37bc10c907c8b5702845168ceb0086060c03684cf04323fc42d54a3f947e08ca2d5c0a1049a01447fc81710db61b7c82f868b207a16ac1334bc7876a3c120c3c21f030d2f0e01385ae9783362c5dfc027028a015a5dec27705a12ee60b48cd4976f05a470a41859c8a06147534bb382d238625d8c15700fd2ebe0108358975b1394230817318fe03e25d5c7330bdd1c8e0c281830e462cf25d1c06d099d16ae29b85c70b56170c6924b9f8d3207fa5cec6dd02e12e6e2c785090a2e070a391c0a10e452e5e1928382972b063c0e14b93813a092c10d805497231a2438947c3863e14ec3e1903c96873c5429d8f04967b061451e83188d3b117434e4b3b990e32143314b119e1e11747134a3f8dde1c9416242439b4a11746ab423f8486197c11f470984961c240ff4a3d82d21ede707845d1ce51c8e01c806d0d32133a35bcf751c491a765fa8bf30cc5117615582331fda2352165c15502ae198a0c2ce6d0142061467882cb1b0608740a2802700f2132c34e42cb814228b474180430d6e08647f880a1049605c436d86df0d16099c2e382cb20b62f2a165c38508ba0b2a37ecff100ad1ade125806d04c2133c38580050997416c2d7445d87523af2165c41d1d7501560c0802b03fe01542d742af828600a402b41859cda028418c81851b06051410e824b00da1edc00284ce830f00c40c080790dfa07fa0c2ce6d01421adc7558a3d017e044c75e8e130156061410c9039028205c436c9003099604aa0c2c0ab014228b4125806d04c2133c385870d030a061c80d87230dba03dc07c8179055e1174242868905961c4c14b4a3d9cda02846f88143015205c436c90030256132c0b48e12899702840b886db2036013c07c8ff9099628e60b68ebe8d6f00e4125806d00ce1adc0b48e13009e40043548ff88d6f05b475f83f50d6d28b6036821b0302133a514ca130cc50cae19583290c19284e021823d010127c62d78fe911a91f5e0c0829103fe068c3eac6e30df11f4e0ff87d18df2417c11947cb80821a623a7c74f1f9d1b1636282328f8b02a41f842bfa0be072215bc2b70bfe0afa3e1d03306d51f0632182c88f7f428461a47bd81423fda267c24b099d1ede034901e8de3014437843f184aa0fc23dac3f520611ece12782668f5b0ea47c3405d809a017202cc04d00b104a60358128839301440e4420380da080a0ffc06d03fd04ae035812a825f01ac097436d80a60db21b5c05306d501e6034807887a301bc1e8436980a60da21b8c05306e10dbe029836e825b01ac09641cd80a207320e8c05103a1073e02881ce81f3013c07c40fb809e03ea07ec04f01f901ee034807a840b01b410243d380de0f4a317c60f0c5d1ea63e587bc8f271f2c3c947578faa1d5a342c7c50d091e963e287a48eef1f143bb47238f8a1c8a371c7c50dc51ace3e286b28f171f44825467d8fa219f239fc7d10f651cce39f87328e3b1cfc38e47058e7e1c1236ac73f0da91e063c587808ee31e2c3b8475d8f161d72369c78b0da51e9e3db87ac8f3f1edc3cf475b8f6e1d6a3cac7b70f291a263eb86888f371f5c3d447898fae1e6a39ec73d0f4d1e1e39e87888ef31cf43bc47678e7a1d9a282c7870a091c9e3c387268dcf1e1c37347858f6a1e12392c7b50e491b763da86dc8d031f4c34047418fa61d02370c7d30dc117be3e185ee8f731f042f7478d8f7e17ba344c7b90bdd14163c68504802b1a2400a46858d0a0052340c681002919f633e801480af026c02680569303013404e80290286015a119c0510465235605580f7809e03da457c04500fd14be308852e85431854150458b8c96162a16fc64f05bd114e309845289531934254458f8c96163a255c64d095512b632684ac894f1934253452d8c2214b229ac6110a6914c630885308a67184429944598c26116222ac61308a91146309845088af184c22b458d8c9616322c4c64b0b110a7e30a829e85471854151429d8c2a0a7216ec64f05b912be32684ae824f0f0c093462d8c5a3ea2402c6151efd)))) (q (q (q (ReplayFast.packedGroup 6 0x36c404b8e7680af379404b8d4880ab34343e28ccc800b060c00282cf040a1be482f8233054e1b0a014ce0f0286374a002cdfd028639da001c1a50006392402a80051d9e00a46c5802702e100a60148df51d9e39246368c6b018e05540ab805705f628a474340c79d9e3924063807e80533924767802902e316bc02bc68d201e1a02002c055000606940c28edf1dae3b3c15380051b16009c2d786930e4a18fc164400584b20a9c11b8e87149a0504738805702e2001415f86da846f05fc17d8fdf0391015600181a500aa39247678bb71dbe0aac2d586bf0e4e1f0476d40c384f60a7202ac0031dae061467c81a51d9e0154153825902fe072437787250d59017e05480c280ab07847434003834a061402f800300aa08dc6b180270b5e1a347ff82331302394a11bc0551ca608dc34682fb0b5e390c0128186846f3ffc4c0823280ab01540b4825304862efc11b405584a601543468169030641940ff82190d261b7480782370e9e0abc26a42379c1e0bfc739405585f616bc0128055030f08dc040405582d21a6a001c05f0006069402a8e5b1ac6009c2d7868d1ffe08cc1538e5280ab396c71e82530306394c15382330dd61bbc7f090410dba1a540ff81710b5e08640a0802500f9000e0c281a500be094c0c1806d00a2000c02a8205059e36c401385af0d1a1a3c3498fff0f16413c36e903d1cee051403d817309c21014796841f0bb23ccc29c8f3080ab094c03680510df2410482d905f212a16bc5e5903d005a009c1c283650a6e36dc7bb8dc0800706140d2805f0006094c02a8e77055e37f4020807d0282094c036805102e2015c36d86d7005a416c82f878b1e522f2c81e838506ca14dc7bb8f2a8007094c0c1806d00a20b3c001820502821be48208a4d20b6417c84a82fb0b5e2f2c81e802d070a0d9429b8e9b1eee3a7a02ac219046e015474c405f834a061402f818719be1f2c129806d00a20d6c71e8e53055608cc3778fe11f021b744b780fd02e6131c0b68e6286b705043548d631ca60aac1ad46a984a6060c81c821903fe1be482f82330556394a0c3c1870b4f2ee422e8d0488df2ec4331418788de05a412985a7030e1aa2358c5090a591aa60f0869b9c22117474a45a7828a1eda26acdd30b5637da261c45d1bed11be0b4824304a601b402885a708de383c7fa816d1c5210041fa84c309aa38b2237c25300da11742378e7302da3c4c7f7840107ea3c5c26acb110bb21072261c3fd07ea38941da8b1088df094c036845d1ce605b47898fef07ea0ff45e38b1083471184788405f834a094c0c2805f1cb6337c71e84c31ac61354705846f030605040a48ddb007602b408981e101ce394c721828f054e00c410f81a3058a1c9437244d58562130c6b1835b86b6094c0c1821f0fa5130e71e82530306394c15386c488df061c1adc1e11c850b1e6ed8e53054e078472182331cca0a443778725058e190c73042cb814e03dc35f8fe10465080612981832072086472981ff054e1f4202fc1a504a6061402f812d059634341008ce68597094c0c386b104a6061c0f0835b1cd504b60388253030605040a286c919ce39dc01d82cf040a1be480d86e30d36383c374811303c2039c735828f0062087c0d1405f834a094c0c1806d00a21aa41658d0d19ce0b3c26a805f040a33540b986fb208230fc84a812d098605ac69042cb859636c41ad8d6a859706941298183030a00e4165846f0d6a044c0338f31173e094c03680510df2410482f9095207a14ec795816b076a3cbc1fa8f2c8d6b0b2c77d803904a6060c6fe80a9173e1ad437c446f8596388422e8efa859700e4129818300da014416783f109aa081405280a90df2410482f90950d721aec0898067046640f415282a7168604441da846f05951aee1ad8de48d730d6c70746b58d66030c358c1e11d311aae0c182cf07e2081405486f91bee417c15382328d5306940a086a9198a339c0a18c5119991aa612981830b4e1a7e6d882cf040a1be482f86ed0465169e0a08646859708cc1538f1307ea3c3a0d2ce45034a33c41658d830b4e0254736908d099d176e2ed86628d3313f429244cf812a2f0a097c497025d0b2e0c281a519e2391462a8ea718a639b404d869900063acc267802b00523a0c6f88a4d14260b2a267c09b0b5e1a34349900f0d4a1b740b981691c2602ac5f0812b098228e2001c4cf0d1a16bc001800507e1133e16782550d4a4194267800f04091a660a081431be20104135807c899f0b3c094435b84aa080616786ba834b06147538e451cda06946c1835b012e0514018821f03e701e45ce869e834b06147228ea71cda08047598eab007206940f08e83030207cc044816d1d7e133c0898e131d7a02ac23080f90d7241045cf44cf83c23a0c01c8df1040700cc34c87d683e707847418203099e1aa40c080a900660a4406186af0d6a1a94373873903e6068a267c203099e1aa66f881131c263af40558bad1471133e0c080a901861acc35542038282050c81c8a4d1be2086474181130302384c75e80ab099e024451c80ab08c2139407c86b90d8241043c38203024a134a267c1ff0df2406c07c84611471069601c8ea703c23a0c76084cf0112028c75d85bd1d6a00dc28f8699030207fc3ea81a4899f3a9c1008eb30c8e05040b681691d7e384c0558bad1d790cee07480f10162) (ReplayFast.packedGroup 6 0xeb47a44c418a0e14ba2acc6070bf611da2aac5590bf6155261fc0271fa930f61cb8f0a987730ec71d81471ad130ee0a481431ac130e615882590e9930de0d08526986b16441ec4c2985d630a23a0c5970a591a3e1a287410d1d30ce27e852098630bbc617c26f06352e465c88292985b1ae43844c2b83a23fb407d4c29896a04ec0ae4c27896a198a612cbb310d51ade2cd81bf0d6e0a72611c5070aad161e2c285870aa130860bf825b0395307e25d8450983b00e40334c1b803600847b08454860f0974183496f809e25ba60cc3350c19305e0c88210982b0d4c023853298230cd41ec4c0f8f4e1dfa606c79b0e251cde17287368a3b1c4c38e86890f9e1474322489b90e22174060889a9817193c1728662981310bc31b860c980f0e0c1de4c0589fe1482601c63708e92ff62f285e717712fee32f865d1fa52fe6283852c97eb1d743cb46bb8a5e14b402586ba97e70d241a880228d43005c3504bf189fe148c35cc6b90f312fbe0d9823e80ab015402c4bed80ca07b25f5ced31b5608747764be98bc616442e24be784be08a23dcc7b917cb1dc42224be38ee21ee25efc5970cc52f76032837707792f6e2dc85de97b3377c6ea81451a812f562918bd38f2a1c625e7c275052919fe319867e979312dc2634bc789fe148a5e1c4ff03ee15e25e0c3cb09352ee62238bb7852a2ece38e8772976307dc16b8579175b1e9c3974bab8f2a14825d1c7a70af105d601383f702e91a5616287270d29130e30a84c2899705e426586da973f198418d4b9d808a02020cbc197033218325a1c08105ee01fa0fec3f706460dc40fe83d28cfb01440bf867c8a7b14f41b741238156048a59ec2590d0d2cee04c80a119812c4658884e309da39fa588cf4109d239f2549cf01073e3c6251ec22b1473062c1074a2d807a019a514c56b0ace2a6a509c5610aca157454949818cee1f5e3388aa88fab10dc19841a5885e06923e9c4ff0a491f467af81e687c70f8c1f08d448f970ea41cf8e228f8b15340ec47c3815604a22dac5750b691ef605380ab1a69048e02781228f6f012c011474f8a2218d4306474da03a03f239cc27b05ea0a7a39bc30905060b72391c4b70d951c2627e85228dfb1e243c746fb89fa412237cc4b909e51bb606a829e8dd7037414f46e9896e198a373c4b708a103c621b84a881d703c400b80ea8dcb181c29646e388621142370c5910cc51b7e196837c8d9713cc364c16d06291b163c987aa8d8717ac292435f8b2e178a0d7c50d035e14ba1aac35500360d7a35dc32706ad1ae638e82928d6f182429946b589ae13ca357c77f0eb60fb2356c4b30862114a355c76b0f2214842f484448d5310c422b469f8c6e0aea34ec2710bbd1a6e1a68681885e11522dec34d08b1169e17681bb0545150e20b84f889ab181c297852d00960ca41ab44c7885e114a261c2ed0cc511be176829e88bb1e6c37f4405832a21aa1f8c63702120aea1e0c5a30af50d96284858886b701941e04331827612a218ec34d1f410bee138831a859714342858022858f0ba433142bf81ae114a157c0c1029d0ab63828226848709bc18b42398a1214ba11bc75b0efd080e13b82d6840301bc03681a683ff09ac18941a789fe15f20d2c0e308a5068e21384a0830b01443a690351fc21a1c00581ca82eb0c8c1cc817506d50606287858882eb0f1c02c4171855203da0abc4370962135c25341558b26069a096c21b03021c22095c5170e6d017e2a185490c19015e25d866280670cc4197860c800b0bd414e4003800600140198cf9013639c202acfdf039500ce0028003010e02240d281851ce200cc04b8d8b025a31ac01c805718da11ba019ce711c9201446fa81e10152050c743817f00663b3c02f86af0d4a3ffc33e8739025610ac0bf81c90396140c13c82a7055a2eac16840058006001404d8e3d0006001404d81a5147a000c002809b034a060c0448e77059e081437c905f04660a9c739402986560d5a002c003034a06140028cdf02aa3044609803900aa04b45d8802880ab015472d8ddb1ca605a470582ab0595015602a81559ac6025c71e4055858e08040ab812d1822304c01d802980ae198a002c003034a0614002802900a9031e2178450805300a42d38169025a02240208bb100ae1a74063412d8472055481c40c780822ec402b816d0306387478980ab018e1be40ff82192072055459d40c7a036068c07c405784760202014c02900ab05a412180970f6d00a62d381690306021c04480510f6e028c58881e10d3600a402a8e1d1ba638ac02f80a900661abc7ff867d207a0c7429b853b0d6d015601c8183015611746fb803300aa1be45cf40558306014482f8685207a0c7429b8f75168500a63db80290286130a002c003034a001402a812d018e015c662809719cd015e01d8056825b015400281a5000602240c2812d19ce028c68e81831a1a0b3c10286f920be40f469185370a7234942ec85c2825b0104045808900ae39dc77d80a31e5a1174710811300ce16f47988385076a3ca43e18f2a80af060c04482cf07e2081405286f920be0224119903d054a05d41538537022639cc033811101462d0c1b98f751e1d01560d28183000602240c2812d0d3e00140a08c50800b06940c1800301120614002805500ae1aac6fe8efb03c23a6401c820280af015c05483f1018f)) (q (ReplayFast.packedGroup 6 0x89c37f8729101e201c0b980871b16358c2bf82db1b9208bc6d8408782e600e42c887ab0b2620f42e7806900de01b42ca87ed0342089c37f8729101e201c7d6857300d6023c7248e87010e010c25f8085093e04ec414408f82e600e42c887ab0b2620f42e7806900de01b42ca87ed0342089c37f8729101e201c035857f041a023c7518e4305b63a64117c669109505ce01c85910f56164c41e85cf08ba01a4037806d0b2a1fb40d082270e061d741f586ff1f5a15cc035858102e6356c11784bf0946127c414422f880601a403684f11b22139c3f34173807216042c887ab0b2620f42e7806900de01b42ca87ed0342089c37f8729101e201c7d685730cbe01ac04384bf093e20a42518e3f1f32023e02181c2810f01bc034845d00da1fb411387030eba0fac20186ff0e52203c40386d31f5a01ac27887e7010e1fd441484e7093d021e035806900da1f74042814d008613a474540398f56173c22e806b00de01a403687fb0fd600e40b98dc51b16358c11a80870fda16743fc872f101e201c16d8db10cd6212a043c06900da01bc6c5845d010e023c04682190b3608bc41e8d9b0402098c3d787110eba1d9c1f683eb067e10542718dc2846b00e40b987fb00de01a46e2806900de16640368d8b09d601a4036806f1b16166460b8c6900d6358c11a8dc91b8e14e4610821302c6059437782cd1aae36c485082b1060d13ae7cb8d76846b1664035806900de358c0368d8b0cbe175c7b682db062d05ce2e787ab0ff61fac22e865d00d601bc3f981730fda16743fc86d10e5e1dfc407880709d61f7411a87f510520f740d183270666114440e44eb80d601a40a780c1017e2074252c3db07b210c4198c32708ad05ce01c806d00d201ac32e85cf0ff61eac3f98173046a356c09a83da846b0f6c1ec802106660cc410a41738b2e00e42e787ab0ff61fac22e806f00d201b40b98d91046a100c2ea83eb1b2a1d543cd82010cce210211ac8110072173c3d587fb0fe608d211dc35908a108d6034806d1b1a01ac6ad85970b9e19741ed83d9094a008400f8327065a070c6c38d891ade0e1c11a83bb00ca364c073851f1a7a115c44d4235901a06843f241738b9e1eac3fd87f3042200841ec40398b9e1eac3fd88130fd608d4040803901060504043800100de01b43fe8edd19f239c42d786930dba13ac0b9423588ba021c047808d00de01a403682190b36166411d8235107a3b7476482010f5e098c3ae871107da0fac3b3833f082a138c76d48138b9e1eac3fd87f30102204600d83d88feb197c32e813b0952182c7c547f38fd6117403780690b36166441e82010f5e1d741f5840309e220d403780690b32166c41e82010f5e1d741f584e70fe91fae22e865d00de01a403688430fd6165c41d81a1044e1bfc3818fad0eba0fb41f583390686100c40d84f10fce114421784310fe5203e035806d040513c632e84f08ff71eac2e7845d0cba01ac037806900da12fc3fd88430fd6165c41d81a1044e1bfc3818fad0eba127c1f6882706720d0c371881a8ff71fec407806b00de01b40b38e48901f173c22e87ab097e1fd43fd87fd00d201bc03581671ac51ff6040801904211fee2e787ab08ba12fc3fa806b00d201b41ec83db0042006c25182110102356a3fcc06f00d201b437b875b0f4e089c1f6857d03360ce427d85308fef19c442547f58cba01ac03780690b36166441e82010f5e1d743c083ed093e0ce41a188290dc620723f5c8430b321faa3f9c06f10463d7441347e98342089a3f3c45d0cba01bc034806d106216542c987e9105e068411386ff0e063eb43ae83ed06720d0c40c845100d601bc2118431094220923d5c6770ce61924427445d88ba165c3d5881288bb203c3d5845c855b08040d082ad0f6111763f9806900da204c3f3859103422044113845d04011fce2cc88128fc70a0c15c47ab8ce6205a2e7c7ab192e1ff22bdc06f00da173c2bd47ab8b221fec2cb87f904021ebc3ae806f00d21fcc1f685990fc601b43d887050f56147c11347ab8b2e1fe42c887fb04021eac3c984ff0fe614843d787810cba01ac037833906861fd43fb8450992f19cc40047f7884610c425087f6992b0b9c16e4c938c12155a648c5090b2614ba647c27d05ce0b7a645c31f06d9322602380ee990b3c5479385751da5320e1a187d2990312dc2294c7f8c4e18743118b86912722f44498343113931f62b485630ada2db2629ca99153e16845524a998b52168c54c439198860e423d6cc431a521eb46954c4398a6310a63dca9f067e2b5a63ccb0306862b52547c55b0ad2159c54e4a13952a284c5474c778a7607343778f8101f907260bf8259039131d601d80ad022603a2639c431095131c6289802298df21fc43b82c311a50d162c283d8806f00dc1ce851f06891ade17986b6989712e417b8c4a98db06240ec4c6b84160902118c2d9046107ce04b81f298d301a40378d8298cf119407c4c65813616ba631c09b17253186017814701892e4e5c985ae98bf1dcc38e829898bb0e541d08d0e98b7316c79b83ad1e71316e1d183a51e9531661c68399072e3d0a62bc1a1053231565e9852698a70e5c1cc83931ea1313e129903c989b346c1c48d1498971664331438b9a32344c1c58d2a989308741108ce8988f087c67a4c45824e1e72621cc4307520eac7a54c439e8a) (ReplayFast.packedGroup 6 0x3a56446867311213a2e447847f115105ce7cb817298ab31541494e878cee286a741c47702d611c273fc6190c3a2ca273dc6190c3e286a73bc55d0ace26c2170c83b09720b842794e738c422c82738c3d9095939b64b681a1136539ae192837e9ccb13fc2bb4e6383d628b40f24e618abe2e0a72dcf611901394e3e486449c9b0ddc20b83b88f8f13fc3e34e4980ca0472722ce15053938961a18e24846b135c11a4e4392ea06844dd4e3f897213e271ecaab0ce62a9a715ce2b169938ee7788e9c85c30bac09982e09c5b19cc5934e2b8ce62d22714c4bf09e537d66fa82289c4f188c31289f297cb0d042b48be49c4b0d04533487b884e10a4574487190f621c2705ce0b0525388e0d08c690fa515461bc855098e3144463847c78c3e1f1a710c51303aa155a70ec481163538667b084529c2b06ac0dc8022907b18d40eb851106ea155a41dc64910760bac17d883c9077192441d82eb05f5323e1858c8e9c2719d44694c5986863164641474f88721d3a3e3c27505861a243dc851d0f8e0a4c28f8644972309d41618b909c2312044524e0f976611226e0cdc10e2529961a1834114c9382e5e987d287d308dc1f44be397c61122702c3410f71380e08f815c9147131426488a29bfb13fc2bc4df7834230dc1138df58e0a1e62607cc0f0aed37c62af87089bdf0f2c1f44deb834232da414c8290a4d37a613e8fc29bcf2ccc3388d04977309d42138bb89bcb0cf45db4ddf8836178a6edc04101d9375631384250f71374e31584689b9310e41b983369b8b06ec2984dc3887218326e0cfad093936de19e8f9e9b63141c2984d6f8c6a35ba6cdc597188136562cb85349adf0ddc2ab4d6b8eb61dba571c4271ec929b600c802106ad264e0de85349313122c246888a930f123c57845818b02262c4d28489132916064c48581091e261a4c4c989091a264a3dac8b7111e122444f47ad94da1ed43d68d6a85bb0a2c16e4a6d94da36546b74a6d95c62bd42438a6c9b2b12042468a789b230dec2aa4d83912219c44474d6f951611fc58c4d6b95d2120c5394d698266325a6b1c5c10aa1358614582de9113121424788889aaf222c24388a49a4b2e740b0428b85120a2c0114d21837a14c25efc61117bd3476161887896e318d40eb85070aa52a861bd855685c305b41704a919542159c2b68a9095432dc42b58aa0858f166416346e389661b8a686c50116d934165988675169933e626684c5163121ee161887a877701941dd4cf58ce22372678c4b308621144356832700920d62675c50d035a14ba674c59717f10cd62cb833499cf0c2c16e4cdf84da09225f2cc0517ca1e5a66ac343197933362128b1296ab19e45aa4cab99562372662caab184319d45454b3d8bae2cf2355c3430d551f8e0eb87e2877f01941df49c7938e19c46104cc1882e17825dbcbb7089532f60608c5b0fa5316662c879699772644338898e902714042d68812996f09d41494b4f8dd62d3a65ac3ed17ea1492659c5ff1f5132be201825f0bc11ae635c8c82995b09d41618292995719c446d4ca9884a111a60cc3331831329e4bc867512c1329617282fa9947167c34e4ca180ee0fb22ebc6790bad327e20b85dc993b19c44d746eb8cf21baa64dc71d052d3266564867515c12d4e5bd867516a5325e1728c9585060c2416f47e38c6a1f8a635c40307d531a65e9829698b71e5c3cc871d0ee2316c14b4c6184821a0c1224c5f836e090262dc5ed089131663b8844a8dff1bfc33a8679161d308633a8b60981309bc7db4b4f925e19d448a4b3d937e19d44d24b3b8c8e092254dc32707b12a6613685e295270d0c7ce4a6b865a0f62171c2e302ca0b72121c2ef04851dee3bd81a2858f193c163483185de20c2514c7930fa50cc601180e70661281e2b38569154527de1618a0691ff3ec416b489b913619ec33b8af491372bcc33c8b0a912f225c33986711615225e5868677161d21963248843907620f641e86730ce22d9241ec83b16ce19dc5b4483b8cea19ec33c8b8e906b007c00d80ec906309ac124482f8872008a414c7710f2d0cd619a83270a59209e245848d151120960cd8532852b1f2438a876b052a17b42234823836e14d240ec26b036e092240dc5a30b5a2a6a40cc0c110c91eb6242848f14d50e461c887ac8aff2a4c6834443888615fa40bc7170ef91dee3bd82ae8be317c433141958406065483b481386ce14fa408c3411f3d203654c8aa0900f0b0c5e747fd9256030458547fb8ff619cc3388b888ff727dc5c647f98ce219dc4de47f58faa1fce3398677137d1fb62b28b4e8e9b013c3a647eb98be112a3f3c9970ce226523f2c197042d1f76338892c8fab26f433889ba8f6b1224245847d14fd1ece24288968e23240433888fe8dff2bd43388af68ddb2454375c671122d175e33889a68aff37a470184e91c0d138e3388876888715fc27184ed1622110c6f5457f8afe3cf42728e7a8b9f186430f897e8b031224245898a8aff110c70284e51bcd14f60288b3c89e3165463540a981523182275cc5918b5139e3098c0889470ffc29e445d8aba28a220ac0a30f690d9605087b2860f0bd437642db813a2cea131c2ed0dd508e62ad8708846b12d43ea422f8b2e08e20b9c27d1929023e2c98364810f035439c40398b9e01ac037806900da1eac01c85910b2a164c3f6883d0342))) (q (q (ReplayFast.packedGroup 6 0x39a0bbc0310b5d02a625b8f38814f00c43518c4700f101ee178815e805f025c813812100f6110427080a7005e05ec36d86b3015212dc2798ddd02d63342017c4e1012e01ec0178121172501ee25b84f9012e409c090807103823c0403d81f1004e13847f1817683e32f24670816b10b2332c1d8885680f737745e483851802025c8138f0100e207040908069096e138466481770db61b6436b9003209e331c665802700f601e42798219009a12dc0b584530d5a374419987c3015637fc42d82cd07920f14342878b02fa07c41078df2998f04848138bc91e0201c40e08cc719c205ac42c4cc7824213840138c6290b3333c663846310b1338625b84f299930e146008cc899bb19c433b8b288997065c10741218242409c25b84f309b6059c1c2814509c23004670809719ba009c2654ddd896e33960b384f29993376466483971bb933866708397072a3392670cce1073239a22edc5db0839336e25b849582da13ca248c4630921048604b84e10242125425b9027028a13cc0b38ce10c82336a24ac4b7012e409c0a284f302ce1384220904b092a1ddc36d8178a09b009c02c504b812e048467050498cee2232090c02702420162780c4b71e0213ca823c599128a01dc533504191a640f633988cea06f01dc4365033802e40ca15ac27905a5031615a8318814f029c0625033803e0d62818c021003e40c2062c149005e03140bc5031851a0caa817c2c101ed40b61258266a057136c2795027896e13e42799027205305b418c5027876e4096138841ca047166c29646f1807603b20c2c32d0705004e0c2836b001a004c3785021982212b454d8530a03f165c34e4fe58b263f920ffc2ef03fd407660e81e28d4f166435350198cbe178a80bc0ad022140560608bcea027042408d50118c92252e4a589488d23012c34881c2a01b012c0e150059d92008c065829ea0030a7432f852e8aaf14441bc85569ffb037422a473981c61ce24a5c671129530463038c1109593fe630585ff08e93fde7b084509feb0c3418c4ff385da030a7f8c2ed0376030a7b7c2711b36177c7b7852e9fdf19245a74fed887611da788c04b1e213ec67d8849c806f0f8401b41998426083c0cc85889fd7165428481b70a5d3f96284858a98e712cc63947518ed61d427f1d05d00b13f7e25d8fa29fbb0d343a04fdb84ee1a227ecc07f04913c4e2cb8bf9869a2fe240ec2ef10393aae2c88eaa81ab0bd406a4c7785da0bea15fc4bb057d208e2cd882289e30ba427840f1896203c209cc4b5027106be2cd81ae85cf0b9c7894c3988c631da387c05118710726027870e81f70a9c0e4405d855603ec7f4805c824701ac0914fd78b720f627e8c4b709f13f3601d80669f970bcc0d9829c9f8310a4092849c9f6f14b46758bf29f3303044354f8f85e6198a2eec5c50bb9348614382850a0e20f45f98d2117410e2e275838a9f1b04341be84768203040415e4ae58bfa17fc05e40298b2e33ac3088ae505ee06dc13685350a5e092430086090bf6142c0228ebb00513e1e31a81d715413e0e285834b0a593dfe17882fa9ee72cac555847f161d3a7e13881ec95cb165c6758ae51eda3a7c674834b1d7505d604a81749d3f09c42cb85df1d3e14b47b7c5090b893db62cb835313253a6674c81589ebb18242fd82ba9e5b019c0f44ae59e5a165c1178e9f19d209c47db4a7b94f619c45724e738c3239ca7a0c54b0c193a7e7978597173a12e430882f11d3d3cf62138448838312e40e04f3982d613ca117c5970a121aec1174f3382ce12b2798c6350aad3cbe2cb8b309e5b18442cb8efb166309c46ef4b1399f22c4c5984e9f9d3e421c0af4f2b804604dc6b04dc38c6e370a606c217048d2e6606b81c189e6059c0ac40cf8382033a111c1f7044503c626b80f092ab30342bc40c592aa03123a9cb990ea53bee32782eb1d3d3bae1b38b2a9d970d2c21984569d5716e42c5422f9df608ba754c6110b2e3aaa748c5970a5d3a267688eeb043a369a6cece891d96367410f8e909d133a2410d82211b1d3a266bd821d1d113a6e1ec850b0d7504e609c8ea89b233a6c6c84f2983ee0b42789c27d053d3c4619380229e0b14242cb858f066a0f5a76fcedf12610cce19983d69e0305ac08b4e7398fe39ca067c2f5019d3b7676e89789df714242cb8ef18b1e062c76c4ccd896a10fc09c8e7090f721ec6668aec826b04d425440cf9ede3b240674eed8c6a2e8430640cf819e0a7a774c3251d91355e2cb8ed9042922264448d5681730af405c860c9dbf260c0fb89b69dbb2e340fb8a609db714bc304829c9db3083c2c74ed7819e008a767c94309162502764c27f0502008a5d0c285174112264a2896109122542760c16b02352e861438022910f221c245888a8bcb17942224b1389922c4a15ccba105713afe56583cb166504c607182a2819304c406481589d7b18dc21d82870c193aee25d8f610046034422948ad8c6e3f02452ca3720ee265a06ac0d50545228e45188ad099a229275cc8b5098222aa0fec49903f93ad605880b30c193ace2ca8eab8c96198a713c6191c4d270e13b827513853a8e2048ea29d5310fc2544ea789b213da751c33d09123cea74fc4b90cc53a2e2ca864b09723e22572c8a1112211fc4554a7b9d16227a537ca6f091a120453d4a6f94de121c5724e9b8c66154a74cc163022d) (ReplayFast.packedGroup 6 0x34cc200816b1a9d064e1348d4302e2064c6a7417182d6059c69987bd02e1064e69b818989ca3532029c4e11aa2077412f81fd0e7e013c5d48ba700a614dc2a6800b1aa60224699816902d6350c6a7866d080209442db405383ba07647af8021047e0df41c18f7500ca0ecc0c98681088621a2006c25f009e014c0068d4703da06243e28d510d16354a006c053197e00ac82d804d03fa403c02782691a86093c1258c6d1aa214dc3218d4f07fa1a1c006836a8497097c0f6405383fa403c02781dd1a6e354469c868b1aa6092c69e81911ec6351c02982691a861b1c10c82110b0a352403783f7078d09a60b4816502da34cc3de8c671a9d07f6027868d0dae1c1c3d0802b197e077c0ee8d371a7e34e4050817909c207f47af8d3d0497092c10d86bc83fb35440ef8d3f1a8234dc050868b1aa6077429b81d50a9a152c6a3800b06ca09a48168d43043234f40b4816502da08442c38d331a6a353c2b98d4908ca07f2005c5c70ba6352c21083b71a9a35146b0800a8d170944828402b9aa21a2c69f81db1a7200ac6328d368d1702743458bca809f013c062c1db1fe9013e0628d391aa2350465f802b054a34dc63286930e4a013a393c16902ca2f6469940c5854a077c0628d331aa235043938d3502ca0c62393c8d50d7e1c9c02740c583be0312321c16b02da190c6994735896e115a044c735011234da39acd4304ba190c0ef8d371aa234fc6a085cd01420aa4133870b0e0e406c39a88d5060a34d433689888c87190c69b468b875a3532044c16502da34d46a7806b011210040ef8d511a7e09442e680a112de1a2c133408982da353c20081651a6a32fc04d80890245190e6a18887197e026c3218d39005627c42d78d350d1a059c8078d4f03a203f25ecc8d51a6926260b38d4e910f0aa46a0464383b60c62044ccbf011209741288d431a7e05a40b2816d1a661ef46a781db1a7200ac2d7868d201e15be0e88be08247048c0e8c4611a9903fe0ef8318809f1f046a6400b8742190c2b74009809e0ac4004868701fe417c00781d0801300240058c2a88f30fd423c47b78ce233e21e3c24f0f150dae1cc836b078e2f2a195c32b0f6d10162c285c480b7078469c40558a72016c000800b00a9027e04f8d328727101437a42d985b20bdc1074387870e344c1c98f3a870f0e1c1c68d268f6b1ed44438989091e2262120c59904da0902433cb3d01822d3a235c59102dd01e603c8bd8832711ac236819285d3329c338867912c50b8e17482e290332064450485190d221440608866896b043c6014135896a04d224dc42909350f861f08e0107ca352a1f0c3e707c23522102c2cf040904b6050812c90ef118c07e425580da0952020c04101dd16d602480ee80b7096c02d425784ae16d21b4c01106d1206640c88768d771aec1aa4b918c3e2e426e8c1d703d531ae63585e09b3b109424084468dcb0d3437286e6981f0d3406345bd896e16f240ec59b1039126e1e58c0f0935095612a81c89acb01dc1f747018e02088a61dc5971edd025e61d8096992717fc6494d619a72147c6a24d5f8bf617fc8004d5d8042007c1464d1b804604f46b0424780fe091a120c2f303660902680c671163d280633c8677140133fe338898c99ef19c44de4cef8ce223424d4ce77135215844d54ced8ce22bf266cc3ef17ea149a66bc5eb0525334e09d8c9699a319c453a45219fce1482667c673161d2bd606088f2922b24540608af4999719ec5454cc996ee331e3398b7a9893384c45b40bd82ce02f245ec5611179311e43a81a1117d228e4518eb91171300613b81f705ad015e30982f700ad2ebe0b384a6973700645d74b93836e166c2974a21885e287e31b810908ed217e309864d0966198a42ec4bb1fed215e5e484b710ab012422848539f3a10947d346d985fa09e416846b388522f020a4c50f1d5501e60a48079028e38da254c0af016612a2351c4bb08ad06062dc81808293052403c468f8ce6234a342c259039d19f6016832107ca1a3c1e2444183ee287c1e58a208793087c1f29010878b025402c432383ae07920bdc33f0a41048609081470286359a090cd5f029238e204bc0971a8d02a66eb81451bc1025e6f181451bb101e66b281431ab900be81383c9014e1d4c04b9027024200bc05484e102f61b6c36c904f078a0f2422086850d66217430984b709f213cc36b905b1816059c03c80a7009202fc2618f890646046c42a885110a609dc42b829717361c4c42f872903ee080c5df8cfb19ee0e5467e432390ba12dc3098f890986409c01780a90d66302c024811b01ce00741074177803a039a053c4b7204a13e203ccc0b204a00c403c82190d4601a45c98177014e33646808cff1ed602ac191867d19dd21761e4885c9727386c66983971c2d217625b84f30cbe184c27c86510bb605b418b485780e2367442b8ced072e3a82359c4b709e601c4359485b8ce2230242cc6710cee234242bc395075a312467f4685879212dc34284f28f8719c43bbc67712591a1626d8c00888302a4813811b02420f2425b84f300e21acc42b43c989c2048404b817b0db6416c05484b709f2409c0388385069a0ec4826811b088213840bd86db0eee0e141e484b70a8613cc34286b382ce01ea342c85d10c2159c248c64910c50f2666b8d2b0922346a1e2c4b709e613647bd41f19d6a)) (q (ReplayFast.packedGroup 6 0x64e17b815c8323187430d861f0c32185c58a89fb168222d408481d71ed211dc45683791742018408d418986ee075c2aa418388720de423b417f8a2215420beceff1da60b3c72c417186ee308a097c1d70571048e00f801b01cd013e0278d9f1afe086c6c940fb85ca0c5207cc0f9116e227c23e88a881f303e4708889881f3122c3d940f785e20c52079c387073e3462051c3cb07d21aca050c277034230040fb87e9028e0a5a04fc0c1184a112a049c6151f1d02461a684550c0e1d02046c5fb0bfa0c72045cc91204102260fb86d880bf15ac293405b85e20bec42140558b2a082c2c740538b3606dc620405185e20c5a027c04f1d9a087c749404f84420874746403782ca0562015c2ed1f79004e509845d151e2a9a007c5090a65003604480f88017151c2a7860c801315147a04001801634ec0068d4b0026000469b80091a9e05ac0b681671a66350c69a87bd04b20ac403581c9080e40ba004c00d1a9634dc27483f50026002c69d8051001234cc0b481631a8634d412c806b17ed00260068d4b07ea00041c28013001e351c0058d3b001205946a18259056200ac29b83810dbe116c6a4806f0e9900266a0800b1a7600041c28009197e00dc1268d3f03c234e40bf8d35001a352c69b84e907ea003c6a382ab0b561afc3608fe10f0e073429b83810dbe116c6a4849909a500de69a800d1a960fd40098122801300040068d4b07523532000cd4d001634ec0068d4b00020fd46a7816d1a8605ac69982b11a6e059c3de801309da40ba000c00d1a9634dc0008d4302d205940b68d330f7a353c2748d4d08c203e436087670ef2105433b8492800300346a580130002002469b800b1a76014412c80930dba00ac699816b1a9e13a40bc402b801634ec0068d4b0026002412c8264801300346a58013001634ec035808d1a6a058c0b281671a66350c6a781d10011004e0518d36800314dc0078d47001a352c0058d3b000232fc69b802b076635446a28d4d0a7213b46a98013001e351c0058d3b00a200dc0c2845b009e024c3c28f95092e13742698d4e809f003c6a3832d001634ec12983451a7900de0068d4b001634ec0288d4907c20c8420987650ec61d843a181f50f1600dc1e88253049a34e42b98d3d1a7e062c11582108057003c6a3800d1a96002c69d837d07021b7c00d8325065e116c6a4806700de0f8c0838d330e1e350c0b2816d1a6a12bc6a7849914c50006000800b1a7609640e38d4301121c9a000cd4d1aa20154000804e802701b40378d3d080a3522007c013001a352c0078d331a6e05ac6a784e91a9a13dc1c7845f1116041c53c4013801a352c1f9800f1a66058c69a806b001634ec0288d37014605a46a182590d0e40d40b58d4f070a11e42e38d4d08be0dbc25185370b86354a007cd4d1a6e00346a580a309da0b040058d3b10ee09a4007400d8056004c69f800d197e002c69d8d4100a634cc0b48d4301f6016a029cd4d001a32fc6a0802b002634fc6a8800b1a7603cc155811903c234e40bf81cd1872027c6a3801b207d00ae0068cbf001634ec5d48ba70dde1bcc7c0872521421cec01580531a66350404585ab0556353c69a80f701fa0594052845b08ca350c15b8d4704b20c041c08f71060a0b141668021065e19b4147828d00be354a029c1691a86353437787251aa2002c69d8d41054e1f02015cd51001a32fc0058d3b070a0ed41db8d4d1a8e351429d8c8b08be118c0298d4e802735440068cbf1a6e002c69d824d014202441c283b5076e35346a38d450a760c7c009802b07fa1bcc6a7873b02d60db42318d328123024420e409f8a6e14ec04f40918b8e024204fcf751a8d024669b80a1001634ec1268d4104ce1c2c386901b0dba05e404581891a9d022e0b681711a85014e0b58d32801b3544006809b1a6d0036006800b1a76014c6a3853b0732004c12c8d4304d202267f48bca80a7014c6a4806f001a353402ac00b1a7602246a783ad17961a3482d900f0a7a350c0b481651a6611843de80f880a7002c69d800d00a60e141d88d45005a01546a9804f04a634f42c28a6a809f002c69d80511faa01ac69a816302ca013a02ac25b00a9014e196800b1a761b7c7c2853700a6351401683a500b21a347ff8c4f1a7a0f6428785850aa5014e3dd86df065a106c20e8a6b179230d428786ba801b022c0298d530112353c1fe83f91a8e3524196800d070a1b7c7eb841c801b014c6a9808b0112353c1fe8d47001a1a345e54089801634ec0b5816d1a662eec6a14053811602440058d3b0802353c0b5816d009f027c6a1402b8122002c69d853b07fa073c6a7816b02da34cc007c2b11a8500367ff86a5201e02440058d3b001a14dc62781cb039e34f40be800f005634cc1588d4302da15bc6a7402b82c605ac69a8d4f07f235241968585042e0f7c166812e801b403c832808b001634ec0158d43001a353c0b58bbb1a6500ae0b4816502da34cc3de8d4f17c20fe422d81851a9100360458091001634ec1fc8d49065a027c0b18d3507b20d142b98d3d03060812005c00b1a7e077c65f86430056353c34986dd1a6e026c0c481788017002c0508d36801735040fe873f201e013c006870b0e1a416c3d286dd005632fc0ee8d371aa234e40bc84e10326351c0298219043634f40c88f5f1ec6084429b8d530ae6002c04482510b66) (ReplayFast.packedGroup 6 0x22446708263151212fc121898d150e251c09284291b8237aa159c8f5144e0acc5e48a910b4202fc15a87310da6052e0a5802f029d0ace51388f51502338454484bf150e049421485b2838b410c53a88f5152e07142408a8106aa29a41a182b305f221cc121898d128e030431e8c5685672a4415a872d0e2e40544c6887302ca39420e2c1c505f208c61388318838b29d413c88f50c3e1dac38f82b3038a08c235dc4d70d7508c613882fb06320bbc0f2808304623a244a3476b8e561dac15a8a9115022a4c5344a91823e04940788a86951f19c48214a799efe29da262c443098a133453c4a89896610c4670816719e212b2541c26b203a20c218ec671063929de4c08e3c94cb19c44e94a638ce22a5a202c4050df10c7654b831d155123fe0fb88fe945313fc396872f0f261bdc3d385250fd20f942be4a138c263f7a47fc3cb0852049447f84a0940f04946e0498989f615e23e0ca290e590a86150898a8e4f004c790445f8e4e07a20e8c60703a10a860d08944808b12ec22f80d70ef213cc02281670f81099e13382a08f0b1e144c449f18a4a17ac38749b9884e383a4b7caa714ce22644b78a8a936f109431384fd0f71264e3b88d9c8cdb299c53f8a9d11e6189c27e866c9313332c55347858cee1e12355c6ab1ca525be2078f3a85831c74160456f81820b0c2b74961878606024a1c12500ee053a46cc353182a115a46ac08517fe010c007489994e6389454a488b95ea29ca443c0df1dad21de0df859b1db521ce176831490d30bc418d43d1868213f41e8486180ee08a242bc417105f09c41af46a989661aa23e2c49707ad1f060ae8b4302b11a8e07182f50d461ef6305829e8127166404947b3869a12ba3d2c0bf08b11e2e25b854281431e3c3cc87290e0a1c7405047858cf22a2236ec5c30b15098e06e82630c16114c32e8c810bfe3ea417687850dba2cc442144cb8996163a1a2c16306891e1e3388a488dbb101c80283470db91e1613f82628ef312ec22c444d8c263ad422683968ecf19c45aa45d38b96174c77b476595222dcc5038b888b13162423c4763861a0c523b0c65b06351d465b2882715e51d3633888d88e8701dc000473b92c219c44b14727807e019a387c3830182153a0f9c671154d05160a281f28a73187429c470d8b320f3a379cf6108ad1ba63398b768dc3137422a46df8ce219dc56f443f8c9a10fa36ecf611ff910fe306843d887e10f401140a3899a028a2dacc890b6a14ca231c5092045025e1b38096801b118c00646d789022272363c4c509822a02360c5150a2e137235fcfbf0c891af6246848b12851aee21b84748d67267424089968d63218406088728d4f24bc339892a8d4b2c9c345c673165517367a985cd1de51a1e5c38b8f0ab62dea33dc2f303660a8a07ec889111d025607e80948aa717fc30485528cdb0304212834317c50ebe23f8f9f0ea20eba321c17b09fa3f9a0bdc55f09fa05ea30cc42f08a23ddc510461780ca404a2f7c42f098e288426e832508a10fc62a2816507e116fe00f801b01dd15661be85588b6f049421385b39f620ad22d7c98511de030451b41b5835206d401145ab9f3616d22d0c42f0dcd161e47a856b123915be6128fb48aaf227c43180c110e915462258bb306d5153e5d982968a970cf404f454784d212b22a2c0bb027d14f633d8adc8a73187c30c89f48a3315ac5a844ed8cea2caa274ce270c562872272cb131699137606680db004502d614380b484af0fec12b409d813a2f2a0bfc63302fd134e2a685be878b09bc3534027804e0f12264c6330aad11762cc845c895f164c35841818b220602251c42f10ad124e25b845888fb0bac79540b9850e02e223cc2ef181911c62c88ed888bf12e45cc445d85de337a197c325065e115a221ca77150e13245414397808e3eea1c4c0e701d6012437143878622198a079c0f3070e0e5c1c783891a2103ce079844307460e6c68b44439e6a0ea468740f381e63cda070c0e101a231c220ac0dd098d104e2cc8056880f036c1a7845487a30f44408440582da03da1fcc34708a10fde05f8e0287eb075c15b43f386ee18cc217847087d326e432489b687c7020c00043e18b323e221efc6130dd10f465d5876e878f188c42940f381e63d121dac59b05de09ac62f43838182112a1b8c52317a60daa1b7cb4b024a24b20e3ced51b5a087477740fd81fa2e0c2d68b8881fb168c2d48b7e812b2e1c5c785a117190136034804d012a30fa008c095004e16bc346900f174a01a402683fd18ce11947ea801101fa071c1b8436d8b8616221b5c277052d0d961768cb305390d167fd8114801f164c007432183421e4438a8cd70a450c7e19c80bf1c450c762b4856715550c165328a71067e2aba180c34305610bde31d884285a3170c0e785c4859f048c28c8fa50032039a160c4fd0c4e17ba158c27718a90a9e2ae8c2c84d32ebc09f426780320074074426581821faa12cc0b3105d03fe07f82b684a315e45d682d0849f0bbc2cc885e849b19e4565416f8cba05ba125c16d08e908fe5898b688027004c63e823f0ad615945b5423f98fa08fc5bb413589b204d211fc51b18fa3982102cdf50a4507f616585308323064432240b58612325c05a82ba83a310bc2198f86839f192c37041cd9f6e33ac1658bf31325072e2cc8a9883930bb47f980471f79))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24b403b80c10001028e0518cd10c7a028c2c38d9b037633a40cd8339005219c431f88f504ca2632051c58700a632942c38ce90202366c222827106be2a6c20181bb067200a4264843d014619c44cb8aeb161224044a98a3715de2acc26ac27511fd028e4f289d513de27a405189e2887b366c2cb8ceb19d2012c014843d1f36281479744c98b0e040426444458b0e014c652844482e70c2c0b94445891a26ac2c38d9b033633a419c80290b2e04040dd827106be100c54d89f71f36135450289f50ce218fc2f684450ede1dcc3ad871d196e264446e8d65126527d633889f512fe27344748a1f84ee153a502c4b10a8d27de2c38ce91b3606ec2468339005226624d5cca50b0e366c08081bb04e213224ccc63b0ce219e431f8b3d0dd6027c52444c98c66366c674804b0c220d5c264903103ba1d4a4c9c6710cf228123eecf990182264c38d45878b0e16ce4c0856b0ada422a2c3c63d1332298c63b8ca513323dfc338863f0b66161c3ee8ad10a96294a4ccc1010c7615ac65281c4929f27dc4d5494194aa159451148b19676079a3ebc9410aca253a21fceb501d10d86021804702c10ca62838c23064a2a820c4c43b173104060c4863b107a04042d842bb869a0ca2080c677107a062415d84af02020d343eb8360878f03fc08a4361907a062415d84af0202164c7c1864b19d626642a243298dce0b74219843517590aee1948189020220f45d9828f057633bc1a68065180e142c2198fa0865320f43eb883d1766151215dc101031218dc2178329069a1a6c6078fa10cba12ec3048b73172e092c15d4329820220f40c483291186159444643298c32287c32e8f82820319dc5dd8101031214245c98c91107a03ec51c8ba6820306242578339192206f42c98ceb0a12192c194883d0c2218d40eb8c2306c20c945d08f87087e040445888a7113a23442668481078d2f4e31d8896979712e47d14bbb976620f433888d1170a15944e88aa8976720f40c48baf8b822dc25d5c1f7024a392a194c63b031220f419485b19fe21fd2194c67706510cae1358868865329fc0c48329175620f42d885bb0a8a18f4147889d11a223242d6840501d61ac470443298c6e184432585090b263244257870f172633ac5d68f1106560ca414184ca9757185c0c4883d0b622eac2a287d78aca1f5a5d5c5610ada2a422d8c6110a0e075c5b884c90b623af45d585930b812eb60de81ad00452eae6208ceb037a008a5d4cf6112052e9e2e18fe496b30f640ab4a7f907a0bda16ec5310a6a181c16e49998a0e0d4c53f4751891e1d42481c4dd19010e5e00b835316b23e0c308852d0c0e18042fd83968e1f184432585091d7917b62138425133217b421384250e1e240a57bcaf7090a2baa5ccc6371f19261e2468986943f10bc1be8a1e972f02b4073804716b12dce7c1852d0c0e14343704b598a6a14bc1a982ca8ab3143426e43bf8a1615621adc417077e2e5c1ad47ed8ad61fb25aac3471d752d4625886628cab0b94184865483130c340c44b438ce22a620c4c23103112bd63b3855d15e719c4557c67916b92a4e5498a6295332a5c2b28b6e952715742b58a918ce22a7a0ccc1990b192a2621884b3150b151c05784ac8c1b184c306865308a529fe3098f611dd9034e07280d281c312ec30380e108a5215642a84528bbf19742ef445789460d642d04397872e115a386c26d0e1929e64558481114129a625c8542910305a408d483d84e23fd23eec98d0ad626ba2d9ca750ad62bf21c4c8c10ad6224218ec8ab090a22e20c4c8f30aba159c2a2863b071223cc2b5818906390e2647985670aba0e242a2c67117090e26479856b0c760c741c481d70c6a18ec41e85b30fe90e264798567071219c4594451d815e04fa1c4c63d0e3e23cc2b387e30fba075c17b863f11020a3c0a086351cfe147444e83891162049472b81630a8a0af228ec277084a3e6428e809e8fbb23cc2b3888b0fb9299633c8b58944f0a0c1849073192d1dae33c891283131dac0c4850f0b810406032810103d20cac01180330779281e503886a81a7034c01149d180ca2586082811a81f70c2407d44d98962136427943898962193430986ad071202bc75a850f18210406143810091e719dc845488b85e21d8a3f1c3090fc51ea6338891c8b6709ec01585b3015a0af23b5c1d71add1c7e0eb866d861a19b22a7c4250182153c223466d820a0ada2d9ce151fe50b7632e845085430c2c16e414b84fa3f2a049ca77038a2aac4e88a79184223cc5128aab152a024c0a58a891509052e13c82fd024a41ac39886d3029229fc26684291f6505265e485a1017e052a049c8f304f20bf453985b3150a024c4c5888b1862251415082970e261ca48358bbd023e07bc0fb80f11546052433640938b662a14258864d04f20bf430a82ed0986024c0e790471c4a299c4a28aa303ee13fc36c82510e5e167c37b875b044a32bc1f745b384f21894092842720d61cb439887a90f0213f427f81a3153a258455144418e522ef215ac4271c1e21aa0e2c1c514ee2994161867118ee2632159c5b90d3907163388a6514ee29e451381c52086184c513827911ea12dc15982f9056a2a045e48a910b421ad405f84f3150e12fc83a814b0d9e1b3438b8fad0e52201c24f82d7131a0bb404981cf128e110455242b585660be447a8a97144e) (ReplayFast.packedGroup 6 0x19c431e87f510861fec4bb8b79125a2b7c25b8c0b034201dc52f8d7b03ee42046c742658482028c31d86710c7e18f43fa889712ee2de44968adf0686068413240a3904619dc120804501460bbc13586070ce215162a2855d16f1181e31983770c0e11dc0b48316814724a405182ef0e45250617787c784d60c6a051c677048233dc31e8241020218ec33888970ff6028c5bc8b29084a1f1a411c823115e2072494c63b0482210a48cc11d015a046a303c5fd0c0e358a47bc5fd1c423d82471c275139123861a68d94918f0d3c0238458910f3d841fc80e700460d1c37943f988a60fe426e424198620902245caf7091638720f3d00b03cd06a600c81a91fb121de2808bb08e9b109c5e045dd94d62a6c1de424184821d3402284170bba197427c47eb80ca1ae23a6c2410a96090457a46b984e207b463681ea8c0318cc1bb85ed885e3a0a28fc0df037206ac28f443988723a0a12cc2591d0515be3058e8281bf0bd400282a301be3b2228fc2f5110e3b2414f42419efe0902150c16d02d211ca120cc770481099e13f8266851b17a429242418482366c0228ce906920d4419c8f130b2e09c41e78f97051a18ec31e89990dfd0a3617282a084830a3412080450c761e2c59e428d851a0904022878b0dd50e5e33c88e0851b0a3413a82c30482011431d82710f1619c433c8767138e2b2c4b184ff00ee06846f58b911c161c6438d842306721bdc3ad87a70da61fa41cb857707863afc25989e90d510a3602282410f160a321cbc59f0aea31aa120c241008a18ec13883970dfd0906022824104e218ec59e8397882e406417d424184820e5c08082f30f5209d4161867111ee1ae4494439784821ea40d0874c85e719c4474424184820bcc06082c3202a1c6c3b88679008a18f46ce82c30ce21fac7da839706861d9c59c84171d4d0e5e55c8abf1596135c20b84f685e7030416190150e361dc46ce80450c7a09d41618671176e0ce428f87671c9a2c7a120c241020218f406086711416285c62c89e084830404338893b0342282a0b8c63302e1027e1a18382808b09044c08045048218ec009809f072e0bcc43b4397872e10142b743978ada09042b2804512d6247c04f863b00262df456980771f86182413e827f1b8a250410a863f17fe17b2120c09f1232231c022809f04823dfc1cb4241820209040d9826d1ebe07921cbc8e3013e15bc25b86010b2e3e0c1cb8ec91f85238e04f88e3123306ec74886091f85240e6b583ec91c715942b5804515f224644b28acd06aa0cf403b863f010636823f6c4d719c1027e3f6809f1301231e0228a92813f231c471809f0fda19c42cb84b7072e33ac7b08f8312062242471c7ed151d231e463855d11c5231e0228a910fdb15b43f68565008a15123f6c6010ade159404f8597096e0e5c6758f611f06240c0228671118d1806022856b1685027e04f87ed1301027e04f8045020215ac2b685650fda2dac4d88a0d160218442cd81b717260b0c13a848d0a6a180419c8a6511d62f2c48f48eb81822eda3f6c09f0b320114604409f8fda027c4c048e3808a2d0a3f6c045013e15b42b28544813f329404f47d785ca0c2c18b460d81061d0a2b7c565008a2bca04fc09f1302027c080863b038a01142a5c5c5203d027e31e809f0aca011433889b4813f15942b68045013e15140228671005215ac54c409f8aca15b40228545008a18343f685650ad6027c3eb8a3311f22bfc0fb8213155a020c4f1409f8ce209d4161854b0b2e3a6c47189230586027c3ee856f067a2aec0ab8ab491c723ac51580c11bc9152e48c8a4b0a962b323f6c565020227144f388e304ee03044ec833d0c7e2eda306ca8f008a15944c380450fda18342b2856d008a00a453247ed8aca01143f6867913451fb6022860d0aca15b408087ed14ca0b0c80f859f0cf22bc45ab8a4512ba243c0fb809f0182201c19c87190e821e9c4c447ed8cf227fa306c6790fd90116022860d130127a625680bf023e053a4f2ca890d5918363068045151d0d7e20e8e3e814719c450d4045814601144f2835e86df0dbc52f49e5883a3f424f1c0771b1d26ae1a5827f01a50d7e02282f6868b12ec17880d702c20d140ae4045808a0d7c05184b70b32184c7c48cdb20e90d7e1af80530089254e78383991a0d240660e81ec91bb13742634045808a183626a80a28b0f07dc03b8d8a89ab08c4670428b89b63382022c045031b19c405bc679117101160518045031a02dc146418d9b3633a41a985971f060b941458f9719cd02de31d8029014619c46cd81bb19d2040405b8a9b031a19e44e38de70dd62cf456589631492135458d428d8202264a0c6c43109663ccc25340b79b36141c319842f0b0e18340c6828d016e3fe4118c16d0461161e2cb8f83019a2eb21c4c3791d0501162c380a30ce20d7c02283888b0f18f431f86710ad625a41388ca50426020c744435f8ad61d9a051c58700a6028c1af8bd28bdb07dc6c2435f86be161c0dd858701460d7c6d882ed0a0e0a741518d5f00923ba46b144c981d60002222c33d04c90d7e31e80a313020d7c0cd80a30c7615b43fa8671108618fc2228265080a24b2222c33d15bd0d7e05189810b0e36c4051856d06be36c419c81010c761fd433888430c7e286c13a8bb7017e10f65ce81c086bf15b42d58bff0c761fd4338897715be)) (q (ReplayFast.packedGroup 6 0xc3d6890104ce162c1ce8b110ada1462133cea51e76372c1e48ee083670bb43e340d981b205e663b817903da06ec41183551d2a06cc1c0841d01e506ce411862d05da11bc1aa8a77083a208c3168a7b05da11bc0bc81eb01e615341d58513112505e6411808905da05e47f9826703662014151800f0676006c1bd82ab03b207a2155c62d14f60e2c049417984e2208c51b828f037629340ed864914f605e400987271c623b1440d82ab0d2905e604488230c9209ac1388a3705da05e420e831502da13da0bcc6db0842076c2878a7b149a06ac0dc81bb0c2a0a3c1c8835502f215fc162827d05ce1524074801f1b210b161d5820f12ca0b141ce8d2687cf3c7478183e71b55162e2088add16163a8c5b245498a920e02095c5c30256162a36dc88d0cee223a1d5cf431e760eac689408998ee0222349ce811cba36f45df8d148a931eec1bd8549188a00ca267ca8f19890b1616282ab0f9638ba0bcc4cf19e5016604d81790db6416c0138059005a3602267ceb7073e3b0a162ca3f058a1c9434984cf1b0e0e7c6c640898112209a464ca6f16462c1c23f8aa2904f19243fd41e5904e2322044c2ed0c2a07940448a2d1f220a8c30285ff0c1200ec21f4089811207941768553149206cc0dd8354949318ec53d9049148b0e041c549659a563d0c1cf84211ea11f9633b867112ed079604482ed104603647c880c304fe154c3f281d903c91f9617680d90546201408980450c760a3c0ef826b042624043f287ac9203240479040d985da2302044c2ed0c9203647c880c3100a0a8c3048089067629ec00d8049007614c4049837b0715022617680d90c92022476d865d062a1254421408981121f96439816d083a13da044c08901b23e4417682a31046201408986490f5a0c6c2ff86050c16185414781df0fca0bd400989019c623b14155896481b306ec324890101b128de176811104f6233206cca7b01b2223a480c2ed104623060f0831a910317042aa481b9a56133c6e746c791020c52262c27b0c6a0ae206cc0d9119d110e26284430d8e2a322baccfb1a5a15d468f40cb98a6032a0bcc09b02f12046024804b05451ade6918cfd0aea34c2345c4eb1899174661e8d088b9b19cc5704589945a019c07282a2890722dc24188a88a2717347ac8ef50ba23d42288c6090a22144c139c0d3053d022604482730c9229ea139c64914ee09cc324882905da11bc06cc0d9113d09ce32488ce81b303642128be5037f19cc46040d98ce622aa065c81b155102263248a7710e60bb418d85c10c9202240658273199e11fc59589070b46204406c807f156e36b40df807712ad09ce176831b10e6192404480cb0b82097c79185a3199e24bc5958811017e03640df89008197225c2c4847f0d15022643982ed06361704324892b164e2c2c5c78811084a11fc31180bf0196036441484470ede1da43ca86f70e5209cc0448b76837f01fc17686b70b3606fc53688051819240621284470ede1bdc4808805033619cc570886112f12406223876f0dee19cc57089791dba01dc1124589912e16245f28cc68b131094345435783ee2542044cc7105da0c6c5c7825f06ae25d40448ff301f6066c1118a5c811325d450c80891bd229721abc6b70b3606fc1ab8327115e29b4402858884e70d0448087d304e6066c7c84a3388122b72480c4ff1c09233614e829f008e3df2414c095120120461518165149a01e2406c341105220420d9c1b30545102e4068aa4875f158c205833d075d209e33988cc8ea3209c3a84a2b8c6e042435d47518ea229c2273c2cb1742139a4f1c43113c60c9c256482589f62092511c19b044d285e2f48448941b12cc60749ff8c9a309a4fbcafd09022c7a4facae7090e29c24f4c0771b9d0a260cd8bf0840f0a2410382e293cf059c0ae49e3886239c24e4c4b7181d25360f786d8913b07dc2d68dfc8d631ac444e49018b763c8a2b7c5ff0ade0dcc764461d9f9a0e361c68d08877f141c1df41c58c760712274c61d09d11af63b38b528913007c66640df8d7a1222067c0cf01bd1af676786bd091e2532237c507037637142d381b380920cea088d01702220a04237414b8cf603940a5826b0366402448049c58b320f7a4d8c1691ff1078e6288248836706cc03381e293470f6454446d78cee1b5a1aec04906b924060d9890117dd154e63b8552933324a437348a1891a22824c4c67114f1261e31d8671112e120459447518c761d422a9c85905da0c6c43981690236077c0f08f9105eb17042a9413185ea04c24b5c671087310e4540848114e91d3e13d863503ae0af430a810d0e9e385221cc487091a2baa1bcc379087125967718f21147e3b121bbc4f901f109061bb86331c4209024aec2ed0c1610d42198e4492530d3c1a380d31cb5174e0db826b03d917362e985cc84b3136c37c40458cee01120d2c4bb034909062b78f9108de06e412c408181023a62022c9290482101402240a38dc627941a383d8808b011405188a780ca208e44088728fa3047448c80ee8ed701dc6d346d78dae229a120c24119dd181e32387d084cb19dc3b540a384ca028c120863b10860aec02240a38cee028c12081010c760bdc338863f0c7a1fd444b8977143624b456f9015018201dc38d86d30ee2053c6ce8fb5023e2ca40788b4a84cb19dc13286130146090431d80830b3a) (ReplayFast.packedGroup 6 0x1a7a14ec1d305710a6e27e8540850333c44f2427d84fa082c171423f804208fa13fc1e11bbd09ee06380fc84c70f6454242618a1e3bc212dc427160d094e27e853f0dfa148a120cb0706ae28d211fc51508e108562c28214845b2a7c555855d152d084658585a3161d06ee196836c837306e40dd8afa83cb16e464f41d991de28c403b893e83770cf41a08ace83730cfc1a08ab08257104409540d981b21a1a0d5c55b119d05ce3268b508297107427c4131803e12cc1ea854681d3156c4b640e3883e0ee2016c003114e00b206cc5450ac2159c5b7405d841e1b72016c2ed05f60bb407180030c2a00b42d3867b00560a8c14f82e7035606e430285ff0ade07647d4805d0262167433184b101b1017601682ed01c60a8c0dc861500560b9c14f86050262000c2ff8fa9035607642b78ec90502182c02e80d990b20c5417c817280bb0f54502402d81c61014016814b05360bb402e88cd061a016202ec0e3029606ac0ec40598626076c15b402d81c610140a582ed1182052c0dc80e30356076407480af191e00b2026c6391d6900b6176831b029606e407181ab03b203a4057801f05da036414d88cd0376000c0ed8a3d045a1b241088649014a007c27083850d96170c32e83d70d42163460381e508b600b4022903d0d0d00b634986b7190a224c02c802d009a01742d28e34845b038c32484d90006090407182ed062a1b2c17c865d07ae05cc116858d0aa5084625884a883b3000c25b892912ba11420a5c0030c2a3e4430480e30c1609fc40282ed018626642ff8605026210fc0318fa902960c5417c84d910b205ce43180e5116621f444f85b7110505867328d0d0aed052e17680c3000609040ec413190d209ac07b8bcb02ca2fea093c631108504561a383730779038e17682fb10c9035664c86710499033e33a8b5a81970d0c58540878686227a019cb13047e13942608b2a800f0f2c45940058ce20c72001c25b000a000c176800704c60c6c0f0840505463e4463a84db1ff1001e516806700760a8a002c127080a000c0028127010e00cc3188006806731dc0028ff1000a072413d80030c6e049c39c861504c23fcc043851f0e9e370c01985150c5e16ec3da801304ce032a002c127080a049c00280cf05da000c2fa800301aa06ec0ec40d58c660e22002c2ed063609c400280d501c6049c18380030c5e1ed40b940e3800a035414d827d0bfe000c1768fa90296041c08a40d5824e0bb425d80e30d4620440c38160800b09c4093800505da000c09880d5100a18bc0a5c5ff0c16024c3da8e830842094c0a5412785da049c108829c8313007c0c4429d85da0c6a108c21104b6000c1768615053a404c31b827b1fe60bb446681db0579084663b82ed06360bfc12d81bb05ea0d54439830b00060bfc0dd862f0126107410842ff90e6096c0018f9109b626c217ac2ed0c2a0a7625b82c484e707dc47641278c0a0a7432685f90c96180c00182730f3a1d4c0ed812684b7096c317800284b731dc42141d99f2207a413f81d884a72044774404d990a094c0268d6d1ab2026c17f425384b6094c77341a58cf2275a003c1a50f6a001a162c5db09f10aae3f28fc884e73e4c741405980b239ba108c21102960eb41d083a71a21099e1c584eb18ba1a2a0b9c41906aa05ca108c14b04220e8c1cd8d28842334541d48f3e8367114432e85328007192463b8179000506c650e8675140505e6202884282e7052c4c0841912dd052e1d5814b073a0e7c695414b9a4e0e947a8412b954e299c2078a8a8017298c54a40038006098c176858900060bb4005864b0256164413883df1bbd04ae001864904c6216482041118ba23c82079cc97061201fe0b182b68017000c176814b001612dc03f8f910546181426180f313563a7c2ce407f98ee000c17680f3009606c40a58003001603cc02584b700fe16742618749005e1d2a079c0030016257437340e5915222cc26688d281b3293418d400b80060bb40058ff31f222014151827f01ca05e406c832513560d94049841b072103660058f910006036430584510cba2cc206cc2ed0006002c7c882a30296181406c89ab089e167426140d98296002c7c8827f100a0854304860b1fe6000c131836508a203f420c865d0a66024c07987bb03d20eac26989650eca0e942ba400b98ee000c131800b0c9203f40dd84190026099c69582731cd6310a005c00305da18b40dc81ab0832002c0bc832507221e12005c0030296098c31680fd083204440d581b9000e0bb430a80d9053607ac4ae851102f206cc0058336822306ac0dc81bb0c5a098c176828f03b60844262811102f2240417a812b064a0e4436d412b8eca185444087bb0a9215d40b98093074a0eaa07ec12b01f906c60d8834b02f1052e0018263029509ce07e85bb01973d64065840a84cf1b8c133812b1489099e07e844309be3d5a0d9c6e307b505e676482728257222424140d98f7a1152044c4b71f11000e176828f011205e406c8f91100a0a8c140827f007631d417d86490366000c133820f0255099e32e859306361b2c00981df041e1eb4480400382f20bb406c8f9100061eec18d81df1925000e0bc81b320720bb406c82a30c2a3e4430480890c9617fc3248ff3100a0bec63a827f0502182c2b9828f099619742c9831b0a8e09a4049835503be083c36584df0842))) (q (q (ReplayFast.packedGroup 6 0x2442132c189033633d4338835308b20e5c13a82a70cf2099412b890e88b306240cd88e904ea0a4c0c484b703361c643ca852706720cfc3738459086a011c073841111e90d4e1a9853f858623a21a9c189033614fc4748275196e2fc438c88fb0f2a0d4a29fc18903361bac4748275054e32dc33b87190f2a149c1a1835f11f2079447e453d92323222298cc511819126e266849a8a3f0d0c224440d9fb6108c640430591be03044ea42298b222f6a0c4c18900a608a43b342b384e22fb2114c1890c7608a42ae8671108601140c4859105662aba14dc02d137a26d412bc591056508a611481890c760936618884284530624338824d0ce20624182863b108618ec2e382710cf22d3c4b181a100ee22e45f68a8d067e30dc6fb8cd90f1e1e5c3cc840d0f121d74382871d07da08a4656902d13261c2c383832320be1cfc5ae823304ae186c14d44cb8cf2269a1d4c02d0bad0c1631d802d167a0626265805303120ea44e888f30752132c0c4851f0a6214f44a083048a7b2504041430580a60d5433886770dbe1f9449683050a6914c60c485308a6b068403b8d728a630ea47f987f885a312dc3098271082e330480c82d08a5f09c4297451f9fa2147c4b044cb90b2062641e83a881df132c809818900c203ba297c41717d23302191c2710645144e18681fe8753139402983a90a2610442d943a989ca0ea428985239fa23384760851f80ca107228cc02d19ed0ea601683a909ca014c28f83a90a320b0c27289410cee27ac4ee88e5126e0d0c06081a118b630da28fc677129d146627284428753139402988f309ca110c4a086770ce22c3456f892d12ee0d0c1d4451389ca21621dec67107791446229885508a240cc0734131886204c2287c4b313c513e62cb86e489d3116c274424b885e092a275c02d1729139e0d08a2889cb09c4269c319063612563308494898b19c44c8448b8ce2206220fc0f91e410f1e44b82f5851e0d0c29387990e3a32dc1e3841f0531028e25b843101460f7c17a84ea8907184c325859501110f1e83b829901f616ba1dcc3430bca1aaa1d4c0c118ad0d7e1a1833f14e90d4e1a18526868b357460c42dd885e1b8213dc4b70c32134a0c6c8ab090e22420b8c4251fb5025e1df8e9080a7014c18680f7012d0346338848a812f025c16e8c3b10b2014c04b80d11876185c084c677130d0346272826b01060ea461d86710cee1f9436f89e91259029e0eb8170812f0f1c1358097014e18ec014835f00a60ee425d8345111209ec263835301a2120c16586510a5d029e08480a70319120e1a9834b09cd10fe13888428757279435686e3064e268a084c0a705ee025c05380530212366c26286190cc21d8a053c109014e0f1a084c0970756025c016805312d6042426585ab0a610c5e1778309062d0f1e31d8c3b108630ec18d86610295025e04b888b00a50b1625c82f11fa5025e1628096862319c431d84f8858b32446cd8baf00a5025e2728097014e120a04bc4e504d6120c2728097078e0c441d486110a6a32e432e82c4878f0c5432f8534812f025c287802d010619c43f286770dbe10fc03b892c812f139401685ab00a6144418883c702c6014c01685ab0996143c04180968a231d8c02940979cd616ac3388677170a2ca43bb80971551143e13884e489f319dc3fa8897052a24b2275c3df0d5113967fa805289a72f24251842f02462e6407342838612085a03fc28305ca0c2439b8c1700fd042608483be8997042408c44c58ce212a633c8a8f090e2c6a106c2e506121cdc1068d1a894b0bc44ff447d86a20d2423e405380a6120e31d8c3b1085014e202805288e309ac803429581822ff414a864488df12c435a4421a05213ca1efc1231345014e1ef859b10620ed4029826b0c0d0f7e61d82f707be19dc677841180ca10442104443805a1fe221fc0eb0d620002210c0650d8d107e06088e888233b0416f43df88220f7c31d8bd3091a29da208c3df005a19dc3388b0d15be24b450d89bd15520cf413a82c311d5103e6b58ca087bf30ec31d88430cee0f7c16e8c91081e1b7c041863b0ce229dc3f287fb0c8224b45a5848700ee0f2c59485a1179a3692207c6ad0dc62a6c2058a8887bf18ec42183df0dbd102e172872287bf0ea401686771cf6102c64882dd07be310432f8722881719c432283eb94360b0c4de43df87be1fb473d87c90f9a1e7c1f58905125a23c448f881312490fae1ef87ed0c7619c453b87e50fea286c5948b8500ee102c161836717fe39ac6d143df9cf618ec33887e50ff61b7c3fa8b4b125a286c03b82c3079619143e4875707be0faa205c715096e1e9440343df88063f421e4c10702350ef631d8c6e877319dc3a843ab8ce2228444843a9992201120f2c59103c90e9645983cb11290e8e33b8ac6830f010c0c343a188323c621cfc3cb19690e6e09288b287230f0c0aa438b8cf22b0a1c4c677149d0db61b689f30c4e283a1b6c6290c562c821b2c4b71d950d5e4ab8077156d0cee29e8ac8865b12bc02242ff8c4e0bfa18eceeb15550c1e785861d1e050bfe1b3825285eb12948198a0485bb0d3416e41b983722262176c1d300b90b9e03b8cd88197032c56e40a9824202a400042e38a4a1f4c27e8b7e85bf1984279407f80fe0b7a151c4390ce60a8a15ecb2509022c22151c9f50902123453e429f82da) (ReplayFast.packedGroup 6 0x19dc1d1411d907a0472106c40500ca0f1a08ec11d11e6029a0fac83d10b2029a0dfcdb7067a103a078c4b70bdd029e09381bf0c5e1014191827b05760bfc053820d01e20f44297855701d638ac04180010d4e02547e48077145e04940fa427b907a1014317832904f60f442ab80eb0d4e0f8c7e48077075f173456e4323823a049c0df862f080a246c4d6828b15f603044b383af159e01dc22f871f064603ac822800088bf18bc08e83d1117d0ebe3178546837f20f40df41f5931e28bc56a894915b209dc43b41bf824e07d40df89d106a30aec44583038c62155c075845f12f224bc3068ae085930d444364059992e0c24172816300b106fe0fa8631023a2ddc4e8811d037d07d609382a50a8a18c416480fb0e4207d42a4861106520e2c1d7830307a7192c2c98bca875f18c41c5832901f60ebc5538975164e26ec4958b8f17062b745858a5d0c460d9c19e847f1b6e09dc4298dd50ede133426885010a061d6c1e98ca0875f19cc5558b2b170e2c3c570831d075d0c0e04a854d012a2e3c55589bf16562e1c5878a61171a0c7463f8563084a09dc28083028a9b39cc3398975164e26ec5c18b891616297428081f7084a09dc5d1878c8a9318c42a3c11d19911516318845f11a5139e3088c0b0b2601fa22fc63120790d4644a80eb0aae020c3a188628123165c7ee80911f06156205cc4af069a02e2106c4af19221c3c1a48bac825f18d4690812e8173184432584af192214242c98351069206b40e6820d00ba18d40eb80b8841b03e464b820d026e117a10ac2130b0608546ab43298c6a2dc40eb85c109ce0ca42574541843e3b1a293cc5b0a4d14fe49380c1160d14f658180c1124114664a880c111ad139e186810f056d0cbe091832e823b20f408e44db824a1bd2265c5cd01951316530867314b90bfe31b8a2681d303a44ba411d8c620bfc08e904088bf03ac2ab84df0066381a1f5cc6904710926091837e848b0914124818b05050666289830d0332197c18a41998b8606641eb80210a2a01721f3c65f0635073e0e788428573182c15c42ff824e0f9c38f83d1107a0bfa1e8c02d0c2e101407742ff87ce1c7c4a0863113a2047401682ff0a36004c3fa8a7707a206841f5880d1c590bfe28d8013161e2c0c5858a730b520bfa050c1a101410bfe581899512a20bfc57443d1928a255c1e8896c88b326ec2ad89b2881b11fc6ea43f789fa0dc21f5caab16562e1c2af880c85ff068417f43e78716049a1c1c0131ea9049e41e8126825704ac5b28a33154d033e0678b86863b0c745c340f18c6e03c40b186ba823b0474162c83d10b1047601682c514fe0e2c1c18661063606240f0811c878f062408ec53d02390e8e44b892d1652287c52f438b896e0e0e210866d020a17ca1bac04703850d7e0b1811a86a719544214333907a210a162c40505890a1614281d311590c160fb84e7180100ee22f81e91e5a00ec39a429d850a0a72169cb5510b9098638a872b04c10b167bf82f683770dd40dd429b8bf217c2132c3390925098643583f70de908b6116863b10860994135826080a305b4028426580be12e467282c484c321a402f422d9efe017a090c67707d5027e5f3831880bf146c016812100be027c2ae81a5008a095c1c5409f8242017c04f81a58cf20e8a04fc121013e017c0c4819b034a09d416182a70716095c33c8bf115890696090805f03490486090805f0dbe15ac11641218242017c36f4121813e017c0c4819b04c204841618c31194a237c4ed8935138202860508bc68243098404f805f0312066c09082750ce22fc456d426184ae027c02f8189033609841618ca513b2270430d84fd0e120dc43c780bf081a0c12130c09f00be06240cd812104ea0a9c3388ad6824319c44f0409f898a017e02f863f00be157431d809f1086011412b8af2813f0994090805f0ad6159c0228189033618ec1168671143632dc38d87710c7a027c44b8483208a1dac3f2422d808a18ec12b83970ce208b2090c05f0aba159c02286710535017e338826504c204841618993058606240cd8e870586250449d80770c7609c417d8ca50cbe0f3c049833f00be33643cb864108061dc41c18fd113dd04862eb87f904e206240cd897f12820bec6528319208a24cc32f898505f201dc1e78279131a0cfc02f8cd90f1e1e5c32084030e521dc47e882d3132e1a4408f812108950986338826503120d4c130863b1086066c33c863b132609d41538bf116ba095c4e342f584ee238a130c2f506be12dc0c4819b0cee18ec50d8275196e0a9c5f88719170a1fec3ca84830a4e1c8c19c865f05ca1144371833304c10d7e1af82f487732e6c806435f928206240cd835f0772095c82283c704ea32dc5f8871912e61e5461b833f0f162a921e3c93b00ee36aa1dcca1104ea32dc5f8871917021e541cb8c7b0a4d0d7e153827704ea32944e642f58312066c31d83c705ea27bc13a82a717e22c1412b8b0886a719c4265867706a60d7c4c6878b0a310d7e0c4819b067e017c3ca87cd0b9e19142438ce109b626721a9c189033626f41a9870d082e411434883e686a726341af835300be1e5c3ca87710f9a0ee4322861f12f50e5e2c88271079d0d4e4c6848d132d099633882650ace1574022892304ae24b2132ccf50ce214fc3388cf506a606240cd8459072e09d41328bf10cf2)) (q (ReplayFast.packedGroup 6 0x36c42dd40b591ce03044f640ab8182149a052c4591359027600c8176811f125c26f4013861a07fc04e8013062a0c6432f8271020a023a009c02d0c96004a04ec1ff107a0c5432f810f011f03ec15b8f5d07ea0bb2045c519126100360068e9080fb192453b4079955219240f9404385fa094201bc1f712aa21aa013c87f0cea21e2008c011045a18d425d802708a208b40e8878b024d009e11681d70572146c309822d01c2075c798802709762152013c32506b23bb41d9874480230404116400d801a018c0238043147204cc0ac400d8c22165c0068efb1471003603e86110a360e140a0818b00f2192c257850906922fcc052808b20fa0ec41db8a39059a11f409b8169061e0a8401b816d01923ad409c83d7001a1764047400d8b8e08a431c8c6d0c76004400685710f461cf480186970252228c727809d19c500364518ef91a5e38cc7a682db0019004601385711e96373c6958f571d8a004471840278f461e8480181291cbe399c0138e0c811701f403c84af0316022c23e8a3d042a1782045c07903160b640b78ea880fb01f425c8a390c9e0bac5ef836100c501f603e807880ff0df4133407d8b222cc203cc83b2101018e0c5802d0385017651c815480b30304092836b102e068a019c1a1006500ee0d08698806700b44be402f90da07dc441402988723dca013d00f174a11941fe836918cd004e0538013005203cc0178385024e0aec05a80f90202009c02981e110d200ea013c0a71d5e0a940f581e91a1228f476982331ffe1a3401381871b5500be0148013014e00cc02c805d005e101401d405d987609c451681ea805f004c0198053145a029c01480330202004c0798059096e047419480531d5e0a940f58d09147a3b4c1198fff0d1a222c0418dab004e00bc2498249060d00be0178e7480b3029c31880330202085a01dc0eb05a100ce014825500b2029c318805d006628b401d405d94f6101407585571bf1016631880fd107a18c405380b88067004c014825501e618c40538199096e04740f581e904e206f4194888b00fa1a9c019812300b20dfc1ef85bb012a0f746858eb11e4e36b47868f170a7605d2019c4b70c22095405387350a5600ca02cc5090b26017446c817680670e1c15b816300f100a600981d303ae00a40ef81dd0066018c0298059024e215c43481a9060501660298c910c62029c15d834d11c23d845cf86f303fa02ac057808a8067077464881df03ae307440e8c171922207403f8631014e014c61d85bb012a3b540e38fc71db900a60098631014e016401485d3018a03ac0198101080a107a019c63104f620f401940c58576049a014c059002618c405380c514f603ac20280290a2600cc080841e806710140eb8631014e00cc4148cd30a12164c17640c58026076c0628052842f03f479041db9116004c0cc84b7023a139c7b5863100b2075c7fa827103b632441ef851d042d066631880a701fa3cbc05cc12b074101660eb8013014e06642e9821f017204046fd888b014e0404428805303b6016451c904517d502e605c80f990ae0d4205cc631014e03e441e80b91051087e009819903a60d3414e8053037a076c10f429d869a1aa425782bb03ae18c4053829d04e202aa14ec1d303da06f410fcb9f0de506660098631014e066453d8df9064618c453d81d703a6029c2ab840500520a8c4148cd30a12164c289805c8333074c0098199096e087c14e8052843f222c0098199096e04742738f6b03ae0d941bf8631014e0b0413881db1922020c2dd80951a163c9c74b8f0d1b5a3b541cc821f12890b060098199096e074c0f6829d837a38620ccc631014e03f4356838a8027049c009830d056e0c540b582de802706640938013053a1014075429d83ae18c4053829d0612101416082d1891626246fc42c18aae231444f8883117e21d4454842504ee0b04435429d814e0b44080829d04e21b5c790429d9f560a741e786d685a307fc07b8631014e155c7fa81db050637b214ecfab079e040407b80a7062106660938013096e101414e819904aa215407380ad0745066617f812700260c340eb81d3080a0a7409181ff06ea301c1a780e7031202bc64b8f6b09b2325c16884050c62066410b429d896e320424985fd086a0d3c14e888687470c3415b438b80660c8e0808f2085ff077c7fa42a389be228c78f403389be00cc78f4283988e21b212ac5fd057102ae2dd84df006602547924013861a004a04dc7c30d4d004e1418631014e0a940ff80fb06320c54138866109e6059c0b583f5056e03fc0098f6b1cea342472c82a31dfe387c769809b0156095200bc01d002e070a151c3810b863c2c1ff8f26850718c407e80a7050620f43934283861a029c0eb8ead0c6a0a743f18537054a3bf41fa83190d0a058c135820f0dde395c3df8ed0814f00b4053427b880a03e210bc0950b763f2435384c50ff62eac715420d8916155a0fac123183506be54e847f1605029e4a080a6816b166c7f581cd035e2e4c2fd80b48353166c177826b076a20740ff81a9115e118c141411d8b3606dc30883b515062f147c440b5876a02d410b40ef896e2ea47b0834b08a1029e0fa8127014e101430b82850e3e03c407740a7824e07d4053811d041a20f413d420d8576083213dc88b024e07d4053811d07160a8c029819b01f60e2c31d85b10ce2) (ReplayFast.packedGroup 6 0x32a203cc32f06f501ce2ad855f00f10016048807308160344243809100e60014670816b02da0c6408d806503c203fc02981c481a3032411680731a02055466e40c9800a04144b0830d01fd024606480d700e600b40688481008a08b405380fb080a0244338818903362f1c3cc871d114903460168b630192034406bc67113ed03460398045045a029c07d8671080a28ec359827703bd032603981550211024633882bc80e70344039822d0ece032424280050cee19c406b809116cd035e064848703a5032633c8671163501ce33884a90c76271c087863b000a19e40168075014e032405f80d70312066c14c87190f2a01145e381630e261ca433b83ab0356203c0d78091105a24340398b2c835f244c597883300e5058e0d280911581043e31d8352819300140b181af0cf206ac064810f0ce2011404181892102029c1388beb12c5043e016867900ea09dc33b86ad0c762c5c4898b5f165e257c47f81a4819319e4338867716ce06bc177859904de043c06441df851206220d7c005057e12ec17881ae82c70c2464b8a2702c60d7c2fe82b703be0f34229418d82aa1fea002c677000a19c44c4818d0f16234207ec0fd118622ec0fcc5670099012e02584ea83e708b450141e98cea06aa0eec649110619c444241db8c92360a05ccd95017106960d2833a8113184c04441398c3604e20ebc06504fd06ee28a81ba83a726040aa8a8e829f06dc029407d829e01f40aa80a7139e19d44e9414f8c9201f4161814782aa3312005c64900150266339807880eb175c32489a480e70f2c092886b0e321c4c38d87a71f5a1ca43698f65093e080c0a785e9085610b40fc81fb00ea01cc2bb840114b500d60d084ff04ee07dc83b81951c161c6438980350dee1e9c39487e9044615e42be8bbd0132051c1f2825d07f640ea0e8c277034241dc38c87130f4e1ca45e186691e5100362c886110a1200342528f04838f19c450541bf84d60c5a0d7cf6702b906ae3c38649148d06a61ab8906806700cc49c419985320a5c053827510f9062e053822c830f1ce411641778a123f720bac34d065905be271864910e905a607d822c81670d3425b85bd008e02ca0acc3a5119505560aa84f302af198417d4155905e09c42778420816b02d44be41398c42189c59541338a1614ca098c895206e218a019c033141104a632d85f71f1502ee311842517c5019e00184b71f8a130a003c0070c92029c45b8d1d005a21ba01fc0a7045a21c2013c4bb181d00260538027000f04c420284910c9204c444a86490262001c6188133119d001e09880070c9221b2003c131080a01dc01680830c9204a425b8139119e05540038543117e09c403b888f067e00240338a2d007e35ca004c02d03da0ee409385a11b7a330c1cc837b1b69001e1388405005a01dc0988083025212dc30980a70b2e407c27c8f6d19d6302c7c1820f1ec2008c44180671cc61d2435c800904ae33a47eb80bb1196143c003858682ab09c4202802d026204a443a819b05220a0c47081ed1f9a000209cc649026504de382886082671a3c098c02d014e0ef2094c5570991049e010801b038502964d480a4823b12e40c4404383ee09e4021410f8d06062207ec0fd117a22fa07ec55d035503e679984de816703ac07380b308a1033e38090768193091418940c58ffa26ea026c0c918620134067409f97920c7c2d0404d805a01345b68e6d018a283c4d9827501fa04a407c809f167e23142088280813f03f44b68921005a26cc0628a0f04ea01345b68e6d15aa03e425b80770252295c092811d19c22c8425f8429093a3ecc3bf82f90dee027a07ccb030a7a31e414b8c5b0e3614943b88a16809b00b44d980fd124225b40628611024e04c40998b7f0c96142407c8c0b096e2b5446a853d00ee013207cc13316fe142409880f9167e049c590842901fa24840628a0f005a26cc13a896d14ae049456a88d500ee04dc67084bf021e3eca09bcb3f1242295c092842913662c0c29e82af00021b3c366851d0b6a1db47d680ad1f6a12742308d548267049c59080f9167e0314507802d136609d407e892112da04cc52b88ff15a904ce4b68131024e2c8407e892101f22cfc3088c0b096e2b5458183cb037e23142088a9c8263165c064412781f22cfc56a812714ae04a65c382e50ce60bec5c1412792da03f44908077005a26cc0628a0f024a047425b8b03055e1b34394906b170d047607e8921024a031450784f3170e12fc17e906b0b6e1cc458186d3029103e625886b5018a25b407e802d136603e430885930a1219344908ad511aa01dc08e853d009b000402685b4823b03f406280f90c2212c42c98c0b0a12193409886ad0dc618e42268c90821f0bf45c340f981f212c401689b301fa24844b68ad500ee03241d5853d021e055c21b8083066a098c000410f96060314507802d136609d407e892116420db42128543153a06bc19e854f0f72066c27d8e9081f312c432682e501f103f620280ce81f32f7c06440f38c220f4a070c1ef07221282062c013014e038452b8b7f005a0c344d980f301f225b40fb80c51daa20f42dd40f9861a090c06440f396fe0254079824312d903ce2cf8b8701c2295c05381f701e641dc3898669088103ce0d0901f16d9031618680c517060384121821281c31954064cb83018b19cc5c340b9801e)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc4368283060a07746148159196a10f43bc8086806b001c15a402f80d200bc0318041005a05bc01a878f0e52015c0ee81ff06560be443185570dea028c1cd405780d200bc177802d0c9e015c2ab89c52081015e32780350f1e3eb444a8069017e00bc02088cb097207040c98c29047a047c459805715c6227a034c19b005a05bc01a87990e3a066201ac063117e0104465819b0fa600bc44a833f111e1c34820402f8082232c03188bf033600b40b7886d00d207740178277006a066471187190dee1e9c3f481a707ca225201ac06903ba21b403188bf09c20104465802d02de1f6c01a4069805a05bc43680630082232c45f84ff03361f6c03580bf00d2155c44a813104ca32d4356815880d700b40b7868f119e018c32a887d04ea010443688bf0336232c0cc8e230e321e5444a8c83067e227c3c5888e806b00ac01a40698056138417081dd006b001c01a406382aa4102020c8d3207a31240aa88bf005a22544698257009a09c41cb801303b621f40bd878f0e5201040cd828309e20f144a681dc8083055445f8895005a010445984b104ae01341cb81db11a6188427e816f002621f413a855f067e1484211859100c607741b88f7f0a22155a031c02d02de0b9442f889f084a02ac454823510c5010600988d302aa1644325802d02de21f4312827504ae01341cb8895117e00b40ed86430846109c44f8a13096e144201cc98f11b601dc498402b8072030c03480390056011405e80410ce2211a015c0bd015e030c058803900d601b4325859101fa08b40b480a70ce2202c0ca88011fe6072401584c300c6028205ec0c3007202f40cd80390ce23fcc07e80e3100103f601c867101862102071c0390ce206844a087f081871eac01c80e30fed02860508038816302bc01c80c30ce200b440080a700d601b432a82711016203c0ca872d033621a438b8c3b0fc23e6405888210342093c3f840c38186038e0aa80390ce20282061c039017b08b4058c069007102be01c86710cee212a050c679107101be00983e880d319c4420406380d601b425c851d1862018c723406782aa05dc25e4041978e1b1410040398c9202bc07187df00722114020883f02aa212406187ef00ce207c05e806b00d201b415786d10dee1e9c2bd822480cf038c3ef80c30fde00e442280af008220fc30880b100d601bc034806d096e019c60587ff1012300439786f70eb61e9c0508227104a15f2061c041107e184405880af00d601bc17781731056030c3c08103093e207c073c4bf19c1030e0578041107e05544248039108a01bc03687af01f901060588039108a02bc10087b10f5e1ccc02087ef05de030c0818809103e193c044404181ce02f201cc0bd01c61f7c02087ef00d201b4147803902160b94404880f0e5e1bdc3ad87e9107e0284511800e821701043f7810b0c96038c3ef80af00d601bc034866302e612dc415877b103d042e034806d0c2a195c309865b0c221ffc40f883f02061c0c3f4404181c61f7c057806900da0bbc2418595103e040c39880c31012082c08581730c2a04a45da87ff027a01040608bd082171f7c035806f00d220ac0d187830daa0abc13e87fe81870bbc07180af00d601a403682cd101e0b5416b87ff05f209e430a880302e6030c015851d062629341158d5a8207038c3ef80af00d601bc03486d30f020abc0d187ff105618540b940fd8782213a073c06900da0ab2071c405015d02f601687fe815f192405740b1805a00e2057c84f0cea20da050c33900de328440a4011814218ec5a7818b016219c4057863b0cf2210c0088b5c816302bc0c385d70c760684153867904ea09dc0f980fb035502be016822d0202029c31d80fb0ce2175c0d086790dfe1e1c1808aca814319e4338814100be0404053863b005a01d40d088430caa09c40d5827701420a9c4e3822916b9027611687668047180417786130c5e02f40118483039d008e05e84c7005a008c071834f0212039c05780b10a2618bc081822d069a0ce423882ef0c260b3c2878eb5013a339c16381ef012a03f43cd8dfd0ff503f6116804d0f1e03f204ec09d017e0134085819b0a62166408a80fd81fa30ca08ac0950ff61e3c3cd815902c1042e17187990e3a0a6c2cc84c506d61fd205ec0e3068e042c05e81b482171974289810901c60d3c17782471ebe09ac45840bd81c6113c25b862f085e04542ff8843039602f40858f78822b210c0e583b1021611da084c471082618bc14588428207038c1a6862f05161af205ec16b0179038e063826b173d008e032811501c6008c063806505de19741358681019a0b740da820703cd038e01186e30206038c13680230d021b8c08182ef0d820b746e480c70cba3ee4084858518c1042601186e30206038c2ef80c68207008408140e380460b7401183730b42038a081c5950a2e082408d40239f72008c3248103096e210c457845c820740ac0ef86490486210a011c471068e10bc203861303f6063c01184dd0206042408b41fb83f6040c0668ae502ce11cc1d9811683f70d1c0da41df85420ecc1e441c58cfe05ac1f94105820a039a0d7c2930fa9058e317884282370f5c2c7410f852601d2086c42f02ce12d2084c3b31fd904160868637087611d40868287053d03fe319837881af389c2748b2a81a30344091837c81a317b4075409188fe) (ReplayFast.packedGroup 6 0x66c0028539018501b608582f70112043c08a806c822f042c17b4115821e06f40444111821618ec0bc410f80a60222085c0890213165c0aa8b3081d7022401680eb01e305542eb82c3132503ae016867102410276670816b0231022611680891efe23ca044c08901d6002c04e8109090e19c400180890312049c0cd80eb045a002c0788457163d04260c49045045a04241618671123a25a43b58ad0821308b40e34089845a18ec35e867100d602247458045045a23cc0358e8b16ea0bbc2cc8173189600441ed8ad1079632c2044c06b05de03ac116800b021219c45058b75058623cc2cc81730022062456883db03360f2c0788c870111042603582ef01d608b400584831d6604740cd867101e3282c48e8afd15a20b0c246844481d7000c1168c9c81cb04444a98395075a340a008c649002101a62d183e880c714242c98a3902350046072806916923dfc008405f8682002a008c64901ca00441778c2f1c5500460318b4912b200b44cf805f014e03ec0088a411a0a055459b801303a22d12031c05f0ce6018a073c12f0651017e034864901ce03ac5a4805f166903ae07380eb0c9203c40728b371a0a19244848aed13f209d4084894112b206840558343157904264848aed01820424005855f068201341388229168a388c4a089588213242457680c10e1a25640d082970e321c6c3ca8771157a040e1a1828d0a3d03c607284d501e103f625b842081e3192468240ed97ea3592073c64901ca2d2432480e681d700b432480e5133d039e0aa8d0481cb19c400840e38ab607e2070c211160d01ae035876081330aa46e9403f807e001a035c60f04e2210c32c865b0d95002e324806b13020264005806b045a026403580e10ce230c44a340e181421f24080802d014e002c1908cfe8133074c035409384be1f5a035caab013232940358c31128901ae512802d131601ac04980e101c6002a049c1470125038e55581d100262a8a070c155099d03265bb87d514ba390c1fb40c38c8a1f24017c7150cee18ec01740bda0ee06aa051c07513fa028c0d5402f805e1fe205dcbad00ca2462058c62702e102be4c981b081470b0c35f40a18c7620f4421883d01f619dc08080a70ce20b140508a2b080a0fc41b78e58814320f433b8101014e39fc0648644810f184c0c7804b06ea1152015c1550dfd0056015801480fb2b644a481f7145d01ee781838d1e1501c63948fad024a0384101406b814e262c03e809280cf019c5ef40698ce6004201ac67900690046008807a80c701c4008c011005a2682008c06b150e028c043895b00d2242c0318b3900be00440d081010cee2d2c05082990e321e543848bc7168207945a340a180d62a1c060878b15dd01a6034808712b601ac54380110cee29a45a5408780d62a1c33b867916961c34599406b80f600b44d080a300d6021c05040a3814e0b0c4fd40a183221f2438a802d1342028465b907713f6290c32a847a814300b44d0819b00a62ce40d0894112b5021e2b680450aca2d2c12b8b4080d722d4035807b8c922d32035c06b16721234247848715de2ccc58a8053094601b60d680ee80d722d4036864900d501b603680718c622d32036c48d091e121c5778b33162a0a14078406b845a2d32034cb3900c719e4599815508f5015e10e82211d0900260048007058600b40b7403180620512020cb45124e29647e08b22806b01d44e1810e805f0bd40d740259256249c2d1892e800f31240168025000e0b24031802d0082009402b84b700d2001c0988159112a00bc46588bf050613fc65a8d771f9e0992003c04100ae0564459802510c600bc00380350b324102034c3dd0042007c00d8433066100d625b86130112302c84381dd024a1d1c609864707ba008423c4007800e018c45f400780ae22cc44f8427004a00b42ab889510c613840b783430a3e00d43b981dd0e3a001c0df901510f9015e012802d0c9a12c434788cf02aa015c141824f07c21c342ab80eb06aa06e45eb40578d1e233c0aa88bf005a05bc0128863112a01044658cd5113e3294051402580c6225445f802500ae0cfc447878b2081015e0128057086204d202bc0250082232c45f84ff09720bc444a802d1166056402b815f00e232d41f682830eaa04247d688a901ca3d6a02bc04102b222cc0128057117e225401788cb005a047c0a980690efa1dfc3c9875b0f4e1f4c6028def1cca0a0c2e5845d119d01a602081591166039c24f402580ae02fc45f84b9112a0104465889f06860094038807b023e01a44598f3d1f5e2b8a034c4b9004a01c403d88bf112a227c1a1802d00ae20d405f8041119613fc0b7813b11a6077413b80bb16b222a2012c057005a20d41ae88bf112a227c1a180bf0282138402080690912376c37880ed1ace330c0128c6280d3225402088b302b2240c79e40578082232c45f84ff09720bc444a81c102ba01c408f805700d601b444f8343010e22cc0ac8068810f0774469846f112a227c016816f04ee12e445484250c461ee47ed83770eaa100c1f7406d85e212e40ae811f038201c40848265115201b4127904080db010446588951166056421483ed046e3d92035c2f10972057408f81c100e2225402088cb0c9e30a4459815900d2227c209904080d30d0c3578ae280af0bc425c815d023e07040388041119622fc27f8895005a)) (q (ReplayFast.packedGroup 6 0x9452c8971005a0fa40118091034200bc4e3892704ee2e34053803f142a00d4008812520d61cb438b8297017e027429f4035800a008c048802d004a29644b883e9034200bc4e387fb05f6197c13883cf00162b6419f846f07562c1c29f88c90aa100be20289c680470014011818d16c1009665287fa8047001433a8b8c801b157c0054001800a00b4138800d04d600bc0008091034210fc0708405004a00143fd8cd5099632f2000c00504e210fc003841101c2008c135802f005a101401a8025171e199c334808315ba01dc000800b0b560cf46d7816d1b7500d63398005087e09c40708023005a09ac0178b8d080a00942e4808315c201dc00085bf07b2371c1e584d90021001e0028006805f00144ba89710b4625e2013c0050d49008e0028271012a00b4006826b017e0304012800705e2008c0de81e10101008e6208db10cba3492006c005137e01a43ea400988620042002c00d000a008c00480fb007a0aec41d4009800a003400480fb00790026011800d001201bc1c2814f00a61ecc1a68175208a009c0328f031b561774684867d1e29009e0138023001a00b402980b305ed009e011800505ca193c00681550caa407c2cb883b007a217c5fc80670b89008e037863b0d7a0014006811b0caa1e2c01e4005800a29fc002840501421f2438a802d0312066c08b8005080a00340c484b712c207842104005801a00f400282bb00de1e2c4794005801a00f401180f1000a00343d98053210205d40048c0f004e283434d865d011a020c28e81cd0ce236ac05681d9049605f2002c0090a72003401e80f102ea1ecc00286450f921c54029819b005a00d2011c06f0c76053c01180510d79008e289800d007a008c29c806f029e00b400481890336016402280050c8a1f2433c80a30e1a00ba02cc00d00de053c31d84830d7900364a0863b00b21bfc044805300b2003402e80050ce20bdc05b859703ae0f2202ec671001a12340058089095e0d240298059017602da006c08900ba014c0cd80eb04ea187c02c8009195a1c74338867905ee1f3c3228045065a003419c88eb122d0176044805900ba02843e48715005a002433c82f70caa02f461d405d93260166338805d008a016407b808902aa03ac01680090cee03ec0298a1b1cf6066c0d681bd196e1c743e78645091a001400588d104b20194077405d80b203dc044815501d600242c9805d0cee033c03c80fb018212c450d8bb90021033e0aa867701e624b202ec08901ee0554246800b00a612bc1a486770176234202cc67701120404029819b02aa03ac0048a1b12ee0bd452f8cad0e261ca402c8b8b1e52033c17c825f06310166044815514be014c0cd80f701d6002402e83c301e624b402c87dd002211bc594410181120554075800901421f2438a867714be41dc0cd805281ef02240aa8bd2811301bc676806f01ee0224078810114d223ca07bc10101e212e4075800900de02843e4812105e203dc7bf82f904c20e22090cd69020303c409080eb00de0024080808902460a54022839711e5048e03787a882030484075806f0012040414a87a882430484246800b005a062400b8c891c910486037885a81d700b431d87f500de03ac1d4411b80de23ca05ec19b0179045e00481dd20ee05ba03fc07f001503c631d806f0d7902f605e807481d705540754009805a18ec00482c30fea002416180f102aa175a078c009058601bc075c671022d0026053806f038e03c405380eb0c7600240328053037a06b408d814101de2802078c0a701e1046e08d8121024503be07787d08247029c17941218236029c2028f7f1401046e31d82c30236101459e411b858633d2037c22d0a2619c4090822d01421f2408080a7005a046c190806e823700b408d822d0caa02843e48715014e24cc49f90771efe066c0c44121823609c4116810101421f243c88bc7033621a40c4411b82361f9208ec4a70021046e1168101014e02843e48321088504666398010822f00b44d74115867a002a088c08b04823b7c06082730a7d014637c826b00a1043e23f800a82171f0479440c386720d045ee800a81231af4202810f022229445bd891b022a2bec06080910022049421380c3021619ac50340c396f619cc5bb80910022045457d891b0d7a044452880a705f6282433082fd1c5216da048cb7b0dd21af4258864d018602442378b1c8123259c48d810f022a2bec06086bd0222294413b8b7b022e029c504854304e2002c23f80910a9e1da43948acf03720d5404186d900ee086c6cb41179236043c08a8afb01821af40888a511f321c6c3b885430122002a08acb7b0dd2135435e411196f619cc6528b76821f00b44d6410b81820e4a072c1a1053101ae0358344809701ac02540c380d60f8203dc06b206101e60358c0a80db01ac0cb406380d6063a01ec10b05ee043c04481ad0112043c031803d01de018c516810e80c701ac088810f01d600b4044806d00f2192c2848117018606f4031807b03e1018e0358089021e01e408b84b7005a044403680c3036e164c60586ad00c5030e091836480f7002c7c280e480f3042c31d8843096e0114036811101d600b406185a1001601e403d40c380d6043c075806d008a323404481bd022200b4005852901862f2467081f108da0392061c06b021e022425b852b181600b407580450216) (ReplayFast.packedGroup 6 0x56026809109fa0014016802f1282005403980a501c603a44e88149008a09d431482970e321c4c3ca86890076108c19c86e7019500564a0802d009a0244002801500a203ac064814905ca1c24202831b0f32045c12f813680a300b402687f5000a02444a084fd00a2027415540519282024427e8005014e101404c803300a20094054805d0126081204cc941000a09d433983eb0342038200ac4fd129604840588cbb013a029c1f582750245002e06b813b01c2028c0408279084a001c002802d0822014c08784470a9e1da43b981a1033e067439487750d121c742348467179e03d40c1800b0132005479485048153014403b8122813b06845ea80e480bb0244019837100b901be339813080d301a403b806e805f192400340058c9202a404e811d005a25040a180bf005e040406280230fea00140aa827101220c641f384ff05f200d425f8ca31bfa09443d385e70fb219ba062c11d005a32ac04e814d002602d417e8279006a12fc33985b7018a05cc0aa825702520244026810f00be26da017c11d005a02a40a180bf013a2504045814d0182010413b809b02aa09c40488319173e017c0d082f90216008c0098257016a013408c8625007e1bec0178427023d050e02980c1007902fe016809d023a32940a140a9813a02a413888968153027444b811d013a25040aa83190e22053405f808306aa05140b280a8829b00b408e809d017e1924724820c828719cc062412d8e9a008a08fc17309e5047637c80bf09720bc44f3409d817e192404e8006819f3c6c24c8e54807300e4067834f0839033e01c80cf069a1072067c091019e05f4096811c819f047c01c80cf023a04841d88091096e100c19c802d11ee1f5422980bf128203ac0a48143022e35943ac871706d6102c0334143857e001a08fc039083903e607c811a823b210c01cc23119c200e420d411b82e2047206cc15f025d00e6067834f076200e41698e2103aa17e42aa85d5142500e61a68c31019e0d3c1d888f7005a02441a38417067203640b8803904ae2a6a06cc7c50302008c27f8b3d169e0ba406a807703420e7a067c6490236047c0a180cf01b1046e0678649009a100c08d81090231046e01680531862038419c834d0166024401d87970eba35947bf803c81db03b401d40cf8c92013408f8403067219d40a6834d0236024407180cf186200b403a873b00761e5c3ae8d651efe1bb20a6c11f0835050e1a68418823f047c0a0c649025b1044003411f8c9204640aa841c82330134006809081ef1edc04684c1014100e60bb8167023900d60a084f701ee1fd420180351956055420b8053012232ec01c808302d635943af86d502a2053405f811f02320d540544119823e2f2408c8129024a1334080830b1b6503de27b87f502aa02442e38141007232ec02980351956100c20b808302d635943ac87550f261db4394879b19c21f9c1aa8daf1b760c2c1868667020203dc6df8bc320d61b642ec81431b2e04b4081400b86c6002a0c5c38f001506261d3800a830f0e74005418386ce002a0bec569001505ee24b83dc827f125c09f4011895600420bbc4ad002105d61ea801082e7135c008417189660042082c4b100210126024810480571924015416f8c66060a0a0cc310fe9015e0a080571b12086c6cc405780ae15020b5c33f001505a613b827500b901fe603807e82833a146ba821d1d1d03c662d8f3d0a4a1dcc2f58c9a816332ec0d0894a807f05a427e81a101e202c411c8525019605ac0d0851b09fa05a407880b104721494065845b0a6e09dc147835b007e0a4c38c87a701020e5c44e80228163189c22d82770f1e02c434481410962150c44b40f188b613f429b851b04ee002c0a283551be2157c1b3840d0f1e0ac41b88729014e101407887110702020483581431cf105a622d85370342146c10c828f02d2002c0a283550f5a0d9c74e8f37024e0dfa0b4c1a102d21bfc0b5c4fd0a6e146c14780b10e2641dc05387eb007d05a627e81a511360d0c058878f00750586204800a822319d40b04005800a04420b0c00512290246002809082bf001427640c9800a032203ec00500f900e60028038816b001405a40d7800a035a019c0050065057600281a88117001404540c5800a0312026c0050099056600283ae82a7001418e40e9800a03a20a7c005098905260028e42828f00143fe412b800a04aa065c0050195051600281b88283001443d4095800a025209ec0051db904ee002884c826b00145744131800a2c9a097c005163104a6002899a824700144ef4121800a2b7208dc0051591045e002892a820300144c140f7800a25f2078c00513d903be002895081d700144ba40e1800a25e2067c00516c902f60028a02816f00145c740b3800a2b82051c00514c102860028b2a811b00145b44089800a2872040c005161d01be0028a2e80d3001449e4067800a297202ec005139501660028a3480a700144df4051800a24e2022c0051431010600288ec807b00144974035800a24c2017c005120d009600288e680472504012802f007a00441d58005004a29644b8802d07d2008c04881a1005e00d483b871b0ee21c643ca8b070a7e040c56c403d800a00b41f48971004602440d0802514b200d483b871b0da61c4c7d6802f138e249c5c68497024a41643358041093a052412d4035800a))) (q (q (ReplayFast.packedGroup 6 0x1442088114802300042e38896801b00042e38178800b0ba45a7807701a90006000827109a600dc002803500220244018819b001a029c03080330e321c6c37f87950ee2040c06a400d815e003432f803e801b00440488001000a30c40cd8031006a001c01b800d04ae008c27f81690d3a00ac2cf808d0e76010c0d5400d809a1fac00686ff00722d3a015c037000a00b40008c310022024401a8031033615cc27f869d0b3e00ac14b8675003900fe17d8000806f329400040118002165c008815700f10046000901f0b3e001c0028155005a30c401a8031033600fc0118011009a140441e816900560a5c045801d0082010c05a402b80461c643d38579006e0ba2008c0070e3e00046188007007e33a454d8339000a00ac1388155005a00d4018819b02d22e7c18c816502da004443389b9052d00fe12b80130fd608ba01acf7f000100c6000802d04e22cf47bf831905f205b401a4005805a000461882711876024401880450fce03bc09a81a1008e0014652831900b20be413b836b0e261ca4794803f0091011e37f80458062000400382b3008e1eb4022404789ca0002018c001000e3dfc1598c3b04e2011c018805f05f6125418c405f8122017c01680011862160406f8fef034232f4055802304ae0462023c001186200ec7bf802d01221f9c077871100b2068437f8271000a0bec18c836b0cc213cc17c871302e61ca426d40318002001c7bf82b3187602441388c3100be011400282fb08961984279876901060d5425f81731f5a39f474e8db91c76109c018849c808b000400382b31876024402f8f7f005a219c0168b3d00e62d3c62d89f0806f04f40fb81e8801f1ca4213812500e20262000c02d1282001c42180010bd617a43ea8047000a225c090800f03360a5c38d87710892045472484050b7e02ea007c00f009a14046488022801f310432e865f0d95000607587d5008e210c0028063033600ec0338001014e004c0738023012a00da000c02f01d61f5405b8121112e01142028083022e024c03b800f1922019401181ed0002010a007c1150b56003c6d880b9012a36fa031c7d500c609dc13a806701f60112031c121112e03ac3ea80471086001405b82970e261c6c7d686d300c604c401d801900ce109c4a18fdb01361994079812c80c710943118688808f210c0028897024202440658941005a1f540a4804718b61b0a028c0c100a1018683b80410531015e13481768093013412b8022808f0d0c14b8c5b0e361dc4081403980be02aa019c28f02220072012c1151ac900760a180808033041408f40038c5e00740488049000605f42178019067205ac2288157024100663178057003a0244024800302fa00642178039008a00cc0448061008e048c0128023015213fc65a83c3079619d408d8173017900e63178063004600b4217801d00ae01243178003023218cc3258087012205f40308083008e1f54090814901d6045c29a8077007235e40c48d7a808f0074024862f000604642dc818102fe1f140b8804680c7015c317801d01220124001817d00d203ac1388007173e018a034c62f003a02440168049000605f403487d504ea027c421406980c200b400e8049085e09c45cf851100c70074024862f00060464023816f005a015c06384c70772044c0f64061803a01243178003023212ec07f804680af18bc1778c310e46210a001c941005e000c25b85a100ae007402484150771000e0b18057000600741388127173e011a02bc05700c6100c3178fd11085015e317800300c6100c00e80911fa201cc74f802f1f7218bc618903900c6100c7e88003003a0244024827100c22cf406a82e9169e05ac03b85351af637dc1ac818b03de0c9402b40038092000a031c049000601a4024841d00c63ee4317801d01220124618828b012f0ba406a8073169e05ac1734073967a210c0d0806d98620ba2034c0630c5e007404880491f7201a42d08681018e037406d865d0cc201b40428b4f05d22cf406a816b0a6901b67dc826b03c501a60248003067218bc7dc801d01223f445a7806905d22cf406a81a105cd01a6317824c808f00740248072803b18bc023801d0092011c5e48f2e808f18bc0038047018e0d2c0668bad00da01a4024809680db18bc02480470296210a034c10700c718bc0034047809210bc32e84bb089e011c0d981330bf6143428384dd01a60342023c063015a113c32e8047059614b2031c049077e018c31784b71085018e2278740809310bc0e2862f00920064025c7eb000d012631781631392180400a401d9792210a00cc6310032001c5108013003a0d347bb8b710b8205542cb82711876075c6e8401d8b420cca00cc02d0c5e012c00e8019085e012432985130976021431b806300da05c425b86610e6e04fc034404b8092144c3298637085e0274093804b05ba001a04ec10d0092144c25d8083013901a604882e9169e0294034409d809212ec25b8b4f009212dc0518091013a02960d08b3c8147144c174409d8092144c0b8866100d3027464a80a700d235c204ec0a7024a3902024c62f00923ee40034049898e027402480c6813b031c5108325050a237204ccc010045010602080c100b1024e0908117028e1d0c075407d879601f202dc40500b501ce21788550475017620c812b019e3c3a028c425089100ee172830b0629) (ReplayFast.packedGroup 5 0x1bb40d0849b00ee002465a83c301f1003e01180d502d6004c33a8053001e00f2009c0750dda003e0d08d6517ea1f4a006cca500da002c0028f7f04ae09c40168c31042600040418ddf009e005c0938c35001e002400d400b800200147898f2e800b00440098c3105d20014006854b002500160098f7f005a013400680110026000400c8091000604e40118073167a00142d680150096024402681190015005633a80a70caa07440d54005802630c40088005001a023400a8083000e1fac15980a70caa420409e8d84802b004c00880d5012230c4016811902c2025a009c8430023000401784d50a4500360008003001a1ecc008802f06b60052008c84304e200340ad84030002192c0098a1318621ecc0488011009a00b400180d5167a0ba45a780ed067201fc032800680271644421400d80220134000800306fe004c2c985910232005400640198002000c06c40138002004c01785231086004e1388001021203f404880010232192c509846b186200b42018096802300bc0088515000210cc0108013068e0fe419b865d02ae06ea009c0110a2a0004219800300260e0419b40138002192c01680030032004c391863905ca01ea00cc001005e10cc15f8011003e000c00c80a701f6006c047813f00ba30c411f401b82e2015a00cc001069600bc21982bf0022145400d80210c9600b4001863900f60154042900d003205c407c4019805a0244000800301ee023c03980051af90046000802d064e004402d81f48023000421983270dce007400181850776000421983270dce00740018175011e03dc0088c3108c604ac1c14011864e00042198c1f0dce00740018175011e03dc0c2801b0c96013401680850032029c31c806b004a04ac7a380111b9900961388591173e01e200ec9410806192c01680011086164450983350122007408c8096803b00b419a801b0042070c000864b0b22284c19382b303e9006600080031e1236a4008c18302b9003e0118001000605ec07b808f1e9e01f4772400d883204ac7a48153030601ba005c18304a50006016800b0fe60002005c0010b8e002c01d814e80170004339802f001a0a3c2e38843112e026c00e89410556002c008800f012200540d080c301e1003e00786cd128602ca008c00b0002171c421867312820aac006828f003a026c44b827701420504014854f1f6a06843b4800f0121002e00085c71086004433989410556029c044800d051e007404d8897059a041400c81410142002c0148425097e111c27a876f08061d6c01280b280230004339802f001a0a3c2e389410022210c04d801d05563e6438d86d30ee205644a18019004e)) (q (ReplayFast.packedGroup 1 0x7ac5cf8017118e07544434003800a095c138800d1efe008c016800b012201b40078403030e178c2f0865d0b3e035427f80010006058403a808d025e) (ReplayFast.packedGroup 0 0x6490022210c1388f7f000a000c0058001186200b40038bed00ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28496 : (runProg 6 (evenMask 217) (s28496,get4 s28496 0) p28496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2883 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h79 h80 h84 h92 h96 h102 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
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
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28496 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4311 u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1047,Z5491,Z1047,Z1047⟩,⟨(R u7 Z1997 7),Z6240,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z7158,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4823 u12 12),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u121 Z1271 121),(R Z5679 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,(R Z6536 u92 92),Z2245,Z2245⟩,⟨Z3319,(R (R Z7466 u80 80) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z522,(R Z5020 u127 127),Z522,Z522⟩,⟨(R (R Z1574 u15 15) u32 32),Z5780,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 Z2518 57),Z6833,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3531,(R (R Z7744 u92 92) u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z817 1),Z5336,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1816 u67 67) u103 103),(R Z5865 u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2755,Z6963,Z2755,Z2755⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4587 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,Z5524,Z1088,Z1088⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6304 u80 80),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u57 Z3029 57),Z7259,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4867 u12 12) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1339,Z5702,Z1339,Z1339⟩,⟨(R (R Z2320 u46 46) u61 61),Z6620,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3378,(R Z7550 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z605,Z5049,Z605,Z605⟩,⟨(R u1 Z1666 1),Z5809,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6871,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3582,(R (R (R Z7764 u92 92) u108 108) u116 116),Z3582,Z3582⟩⟩,⟨⟨Z882,(R Z5396 u127 127),Z882,Z882⟩,⟨Z1832,Z6020,Z1832,Z1832⟩,⟨Z2826,(R Z6993 u92 92),Z2826,Z2826⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4691 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1124,Z5564,Z1124,Z1124⟩,⟨Z2136,Z6376,Z2136,Z2136⟩,⟨(R u64 Z3090 64),(R Z7310 u92 92),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z459,(R (R Z4893 u12 12) u127 127),Z459,Z459⟩,⟨Z1393,(R Z5732 u102 102),Z1393,Z1393⟩,⟨Z2402,(R Z6716 u80 80),Z2402,Z2402⟩,⟨Z3430,(R Z7621 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z652,Z5248,Z652,Z652⟩,⟨Z1726,(R Z5831 u127 127),Z1726,Z1726⟩,⟨Z2635,(R Z6891 u92 92),Z2635,Z2635⟩,⟨Z3633,(R Z7812 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z910,(R Z5420 u102 102),Z910,Z910⟩,⟨(R (R Z1870 u108 108) u116 116),Z6080,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R (R Z2875 u87 87) u103 103) u127 127),Z7016,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R (R Z2875 u87 87) u103 103) u127 127)⟩,Z3840⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4748 u12 12),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5586 u127 127),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2196,Z6452,Z2196,Z2196⟩,⟨(R u126 Z3209 126),(R Z7384 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z484,Z4959,Z484,Z484⟩,⟨Z1497,(R (R Z5752 u102 102) u127 127),Z1497,Z1497⟩,⟨Z2454,(R Z6775 u108 108),Z2454,Z2454⟩,⟨Z3489,(R Z7678 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R Z704 u80 80),Z5296,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨Z2671,Z6925,Z2671,Z2671⟩,Z3689⟩,⟨⟨(R u84 Z1008 84),(R (R Z5463 u102 102) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z6172,Z1925,Z1925⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7074 u80 80),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4415,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1056,Z5497,Z1056,Z1056⟩,⟨Z2041,(R Z6256 u92 92),Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R Z7169 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4840 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),Z5690,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R (R Z6556 u92 92) u108 108),Z2253,Z2253⟩,⟨Z3325,(R Z7508 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z529,Z5034,Z529,Z529⟩,⟨(R u96 Z1580 96),(R Z5785 u127 127),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u121 Z2538 121),(R (R Z6846 u92 92) u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3546,(R Z7751 u92 92),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z840 65),Z5356,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5869,Z1820,Z1820⟩,⟨Z2766,Z6975,Z2766,Z2766⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5534 u102 102),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2095 57),(R Z6324 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),Z7280,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4874 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1347,(R Z5706 u127 127),Z1347,Z1347⟩,⟨Z2344,(R Z6648 u116 116),Z2344,Z2344⟩,⟨Z3386,Z7582,Z3386,Z3386⟩⟩,⟨⟨(R Z620 u15 15),(R Z5053 u127 127),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1694 65),(R Z5815 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z6876 u116 116),Z2596,Z2596⟩,⟨Z3589,Z7770,Z3589,Z3589⟩⟩,⟨⟨(R u84 Z891 84),Z5403,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,Z6032,Z1836,Z1836⟩,⟨Z2830,(R Z6998 u92 92),Z2830,Z2830⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4723,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R Z5571 u127 127),Z1128,Z1128⟩,⟨(R (R Z2161 u46 46) u58 58),Z6400,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),Z7337,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z467,(R Z4898 u12 12),Z467,Z467⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),(R Z5736 u102 102),(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2407,Z6732,Z2407,Z2407⟩,⟨Z3446,Z7637,Z3446,Z3446⟩⟩,⟨⟨Z663,(R Z5266 u102 102),Z663,Z663⟩,⟨Z1741,Z5835,Z1741,Z1741⟩,⟨Z2656,Z6895,Z2656,Z2656⟩,⟨Z3645,(R Z7825 u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z938 u20 20),Z5428,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1876,Z6108,Z1876,Z1876⟩,⟨(R u64 Z2883 64),Z7026,(R u64 Z2883 64),(R u64 Z2883 64)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4774 u12 12),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1208 u20 20) u32 32),(R (R Z5662 u102 102) u127 127),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨Z2212,Z6468,Z2212,Z2212⟩,⟨(R u64 Z3220 64),(R (R Z7393 u108 108) u116 116),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z488,(R Z4965 u127 127),Z488,Z488⟩,⟨(R u126 Z1535 126),Z5759,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2463,Z6794,Z2463,Z2463⟩,⟨Z3498,(R Z7691 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5302 u127 127),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1787,(R Z5852 u127 127),Z1787,Z1787⟩,⟨Z2678,(R Z6939 u80 80),Z2678,Z2678⟩,Z3707⟩,⟨⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5469,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6188,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R (R Z7078 u80 80) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4539 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5502 u127 127),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2047,Z6270,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7209,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4848 u12 12) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1302,Z5694,Z1302,Z1302⟩,⟨(R Z2264 u12 12),Z6572,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3353,(R Z7518 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z543 u67 67),Z5038,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u96 Z1634 96),Z5792,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2547 121),Z6858,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3551,(R (R Z7755 u92 92) u108 108),Z3551,Z3551⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5372 u102 102) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1824,Z5956,Z1824,Z1824⟩,⟨(R u126 Z2800 126),Z6979,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4659,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1107,(R (R Z5541 u102 102) u127 127),Z1107,Z1107⟩,⟨(R u121 Z2115 121),(R (R Z6344 u80 80) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),(R (R Z7288 u108 108) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4880 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5715 u102 102),Z1358,Z1358⟩,⟨(R u126 Z2377 126),(R Z6668 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,(R Z7596 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z626 79),Z5206,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1701 65),Z5821,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2610 u116 116),(R Z6883 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3595,(R Z7785 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z899,Z5409,Z899,Z899⟩,⟨Z1845,Z6048,Z1845,Z1845⟩,⟨Z2840,Z7003,Z2840,Z2840⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4734 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5575,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2183 u108 108),Z6424,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3197 126),(R Z7354 u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z473,(R (R Z4902 u12 12) u127 127),Z473,Z473⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5742 u102 102) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2418,Z6748,Z2418,Z2418⟩,⟨Z3455,(R (R Z7648 u92 92) u108 108),Z3455,Z3455⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5275,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1754,Z5840,Z1754,Z1754⟩,⟨(R Z2660 u116 116),(R Z6899 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3653,(R (R Z7844 u108 108) u116 116),Z3653,Z3653⟩⟩,⟨⟨Z943,Z5452,Z943,Z943⟩,⟨Z1894,Z6122,Z1894,Z1894⟩,⟨Z2888,Z7046,Z2888,Z2888⟩,Z3866⟩⟩,⟨⟨⟨Z247,(R Z4793 u12 12),Z247,Z247⟩,⟨(R u96 (R u84 Z1226 84) 96),Z5669,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R Z2236 u108 108),(R Z6480 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7428 u80 80),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z492,Z4999,Z492,Z492⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5769,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6812,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3505,(R Z7708 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z779 u12 12) u15 15) u32 32),Z5308,(R (R (R Z779 u12 12) u15 15) u32 32),(R (R (R Z779 u12 12) u15 15) u32 32)⟩,⟨Z1791,Z5857,Z1791,Z1791⟩,⟨(R Z2692 u20 20),(R Z6949 u92 92),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3713⟩,⟨⟨Z1024,Z5474,Z1024,Z1024⟩,⟨(R u7 Z1981 7),Z6208,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2949 121),Z7101,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4563,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5506,Z1076,Z1076⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6288 u116 116),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u57 Z3019 57),Z7242,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4861 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5698,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2310,(R Z6588 u108 108),Z2310,Z2310⟩,⟨Z3372,Z7533,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z595 u80 80) u92 92) u108 108),Z5042,(R (R (R Z595 u80 80) u92 92) u108 108),(R (R (R Z595 u80 80) u92 92) u108 108)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),Z5800,(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128)⟩,⟨Z2556,(R Z6865 u108 108),Z2556,Z2556⟩,⟨Z3568,(R (R Z7759 u92 92) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z856 65),Z5382,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,⟨(R u126 Z2813 126),Z6985,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4671 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1116,Z5552,Z1116,Z1116⟩,⟨(R u121 Z2123 121),Z6360,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3069 u127 127),(R Z7299 u80 80),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4888 u12 12) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1389 u92 92),(R (R Z5724 u102 102) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2390 126),(R (R Z6696 u108 108) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,Z7612,Z3424,Z3424⟩⟩,⟨⟨Z632,Z5220,Z632,Z632⟩,⟨Z1712,(R Z5827 u127 127),Z1712,Z1712⟩,⟨Z2620,Z6887,Z2620,Z2620⟩,⟨Z3610,(R Z7801 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u84 Z904 84),(R Z5414 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1865 u108 108) u116 116),Z6060,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2852,(R Z7012 u108 108),Z2852,Z2852⟩,Z3833⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4742 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),Z5582,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2188 u108 108),(R Z6436 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3205 126),(R (R Z7360 u92 92) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z480,(R Z4936 u127 127),Z480,Z480⟩,⟨Z1475,(R Z5748 u102 102),Z1475,Z1475⟩,⟨(R u79 Z2431 79),Z6768,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3470,Z7661,Z3470,Z3470⟩⟩,⟨⟨(R Z699 u80 80),Z5290,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1761 u102 102),Z5844,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2664 u116 116),(R Z6915 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3674,(R (R Z7851 u108 108) u116 116),Z3674,Z3674⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5459 u102 102),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u103 103),Z6144,(R (R (R Z1920 u69 69) u102 102) u103 103),(R (R (R Z1920 u69 69) u102 102) u103 103)⟩,⟨Z2914,Z7061,Z2914,Z2914⟩,Z3884⟩⟩,⟨⟨⟨Z268,(R Z4806 u12 12),Z268,Z268⟩,⟨(R u57 Z1248 57),Z5673,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2240 u108 108),Z6500,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7461 u80 80),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z5016,(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1553,Z5774,Z1553,Z1553⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),Z6823,(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,⟨Z3521,(R Z7730 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z783 u12 12) u15 15) u32 32),(R Z5312 u127 127),(R (R (R Z783 u12 12) u15 15) u32 32),(R (R (R Z783 u12 12) u15 15) u32 32)⟩,⟨Z1805,(R Z5861 u127 127),Z1805,Z1805⟩,⟨(R (R Z2741 u54 54) u61 61),Z6954,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3732⟩,⟨⟨Z1038,Z5486,Z1038,Z1038⟩,⟨(R u7 Z1992 7),Z6224,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R (R Z7133 u92 92) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4363,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,Z5492,Z1048,Z1048⟩,⟨Z2030,Z6244,Z2030,Z2030⟩,⟨(R u121 Z2959 121),(R Z7163 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4824 u12 12),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u121 Z1274 121),Z5680,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2247,(R Z6544 u92 92),Z2247,Z2247⟩,⟨Z3320,Z7495,Z3320,Z3320⟩⟩,⟨⟨Z523,Z5021,Z523,Z523⟩,⟨(R (R Z1577 u15 15) u32 32),Z5781,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u57 Z2521 57),(R Z6841 u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3533,(R (R Z7746 u92 92) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R u1 Z823 1),Z5338,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5866,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2758,Z6965,Z2758,Z2758⟩,Z3741⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4607,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5529,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2083,(R Z6308 u80 80),Z2083,Z2083⟩,⟨(R u57 Z3030 57),(R Z7268 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4868 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1340 u92 92),Z5703,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2336,Z6632,Z2336,Z2336⟩,⟨Z3382,Z7556,Z3382,Z3382⟩⟩,⟨⟨Z606,(R Z5050 u127 127),Z606,Z606⟩,⟨(R u1 Z1672 1),Z5812,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6872 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3583,(R (R Z7765 u92 92) u108 108),Z3583,Z3583⟩⟩,⟨⟨(R Z885 u20 20),Z5398,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1833,(R Z6024 u116 116),Z1833,Z1833⟩,⟨Z2827,(R Z6994 u92 92),Z2827,Z2827⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4711,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1125,(R Z5565 u127 127),Z1125,Z1125⟩,⟨Z2151,Z6380,Z2151,Z2151⟩,⟨Z3091,Z7314,Z3091,Z3091⟩⟩,⟨⟨(R Z461 u12 12),(R Z4895 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1398,(R Z5733 u102 102),Z1398,Z1398⟩,⟨Z2403,Z6723,Z2403,Z2403⟩,⟨Z3441,(R Z7623 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z653,Z5251,Z653,Z653⟩,⟨Z1729,Z5832,Z1729,Z1729⟩,⟨Z2651,Z6892,Z2651,Z2651⟩,⟨Z3635,(R (R Z7813 u108 108) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z915,Z5424,Z915,Z915⟩,⟨Z1871,Z6092,Z1871,Z1871⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R Z7023 u108 108),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z3841⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4749 u12 12),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1205 u20 20),(R Z5655 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2198,(R Z6456 u92 92),Z2198,Z2198⟩,⟨(R (R u126 Z3210 126) u128 128),Z7385,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z485,Z4961,Z485,Z485⟩,⟨Z1498,Z5754,Z1498,Z1498⟩,⟨Z2459,Z6776,Z2459,Z2459⟩,⟨Z3491,(R (R Z7683 u108 108) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5297 u127 127),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1767,(R Z5849 u127 127),Z1767,Z1767⟩,⟨Z2672,Z6926,Z2672,Z2672⟩,Z3690⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z5464,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1928,(R Z6176 u80 80),Z1928,Z1928⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7075 u80 80),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4419 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1058,(R Z5498 u127 127),Z1058,Z1058⟩,⟨Z2042,Z6260,Z2042,Z2042⟩,⟨(R u121 Z2963 121),Z7182,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4842 u12 12),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1280 121),Z5691,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R Z6560 u92 92),Z2254,Z2254⟩,⟨Z3326,Z7509,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z532 79),(R Z5035 u127 127),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5786,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u121 Z2541 121),(R Z6847 u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3547,(R (R Z7752 u92 92) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z843 65),Z5361,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R Z5870 u127 127),Z1821,Z1821⟩,⟨Z2767,Z6976,Z2767,Z2767⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4643,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1103,(R Z5537 u102 102),Z1103,Z1103⟩,⟨(R u57 Z2100 57),(R Z6328 u80 80),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3034 57),(R Z7281 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4875 u12 12) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1349,(R Z5707 u127 127),Z1349,Z1349⟩,⟨Z2345,Z6652,Z2345,Z2345⟩,⟨Z3388,(R Z7591 u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z621 u15 15),Z5054,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1695 65),(R Z5816 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2605,(R (R Z6879 u108 108) u116 116),Z2605,Z2605⟩,⟨Z3591,Z7776,Z3591,Z3591⟩⟩,⟨⟨(R u84 Z892 84),Z5405,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1837,Z6036,Z1837,Z1837⟩,⟨Z2831,(R (R Z6999 u92 92) u116 116),Z2831,Z2831⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4727 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z5572,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6404,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7342,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z469,(R Z4899 u12 12),Z469,Z469⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R Z5737 u102 102) u127 127),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2412,Z6741,Z2412,Z2412⟩,⟨Z3447,(R Z7639 u108 108),Z3447,Z3447⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5267 u102 102) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1746,(R Z5836 u127 127),Z1746,Z1746⟩,⟨Z2657,Z6896,Z2657,Z2657⟩,⟨Z3647,(R (R Z7828 u108 108) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z940 u20 20),Z5429,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1879,(R Z6112 u80 80),Z1879,Z1879⟩,⟨Z2884,(R Z7027 u108 108),Z2884,Z2884⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4780 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z5663,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2226,Z6470,Z2226,Z2226⟩,⟨(R u64 Z3221 64),(R Z7405 u80 80),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z489,Z4974,Z489,Z489⟩,⟨(R u126 Z1536 126),(R Z5760 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u64 Z2464 64),Z6800,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3500,(R (R Z7693 u92 92) u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5304,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1788,Z5854,Z1788,Z1788⟩,⟨Z2680,(R Z6940 u80 80),Z2680,Z2680⟩,Z3708⟩,⟨⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5470,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6192,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7079 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4543 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5503,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2052,Z6272,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7221,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z4856 u12 12) u102 102),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5695,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2267 u12 12),Z6576,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3355,(R Z7520 u116 116),Z3355,Z3355⟩⟩,⟨⟨Z574,Z5039,Z574,Z574⟩,⟨(R (R u96 (R Z1654 u92 92) 96) u128 128),Z5794,(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R u96 (R Z1654 u92 92) 96) u128 128)⟩,⟨(R u121 Z2548 121),(R Z6859 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3563,(R Z7756 u92 92),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z851 65),Z5375,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,Z5968,Z1825,Z1825⟩,⟨(R u126 Z2803 126),(R Z6980 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4661,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1108,Z5546,Z1108,Z1108⟩,⟨(R u121 Z2117 121),(R Z6348 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3058 121),(R Z7290 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4881 u12 12),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1363,(R (R Z5716 u102 102) u127 127),Z1363,Z1363⟩,⟨(R u126 Z2380 126),Z6672,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z7599,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z628 79),(R Z5207 u127 127),(R u79 Z628 79),(R u79 Z628 79)⟩,⟨(R u65 Z1703 65),(R Z5822 u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6884,Z2611,Z2611⟩,⟨Z3596,Z7786,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z901 84),Z5410,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1848,Z6052,Z1848,Z1848⟩,⟨Z2848,Z7006,Z2848,Z2848⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4735 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5576 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u108 108),Z6426,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3198 126),(R Z7356 u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z476,(R (R Z4903 u12 12) u127 127),Z476,Z476⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5744 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2423 u15 15),Z6753,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3456,(R (R Z7650 u92 92) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z683,(R Z5276 u127 127),Z683,Z683⟩,⟨Z1758,Z5841,Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z6900,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3663,(R Z7845 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u84 Z945 84),(R Z5453 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,Z6124,Z1897,Z1897⟩,⟨Z2897,Z7047,Z2897,Z2897⟩,Z3868⟩⟩,⟨⟨⟨Z262,(R Z4796 u12 12),Z262,Z262⟩,⟨Z1235,Z5670,Z1235,Z1235⟩,⟨(R Z2237 u108 108),Z6484,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z7447 u80 80) u92 92),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z493,Z5000,Z493,Z493⟩,⟨(R u126 Z1544 126),Z5771,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),(R Z6814 u108 108),(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨Z3506,(R Z7723 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5309 u127 127),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1793,Z5858,Z1793,Z1793⟩,⟨Z2719,Z6951,Z2719,Z2719⟩,Z3715⟩,⟨⟨Z1025,Z5479,Z1025,Z1025⟩,⟨(R u7 Z1984 7),Z6210,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2950 121),Z7111,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4271 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4575,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R Z5507 u127 127),Z1077,Z1077⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6292,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z3020 57),(R Z7244 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4862 u12 12),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,Z5699,Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),Z6592,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3373,Z7540,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z597 u80 80) u92 92) u108 108),Z5045,(R (R (R Z597 u80 80) u92 92) u108 108),(R (R (R Z597 u80 80) u92 92) u108 108)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R Z5801 u127 127),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128)⟩,⟨Z2560,(R Z6867 u116 116),Z2560,Z2560⟩,⟨Z3569,(R Z7760 u92 92),Z3569,Z3569⟩⟩,⟨⟨Z864,Z5388,Z864,Z864⟩,⟨Z1829,Z5988,Z1829,Z1829⟩,⟨(R u126 Z2816 126),Z6986,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4679,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1118,(R Z5558 u127 127),Z1118,Z1118⟩,⟨(R u121 Z2125 121),(R Z6364 u92 92),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3071,(R Z7300 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z430 65),(R Z4889 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1390 u92 92),(R Z5727 u102 102),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2393 126),(R Z6704 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z7618,Z3425,Z3425⟩⟩,⟨⟨Z635,(R Z5221 u127 127),Z635,Z635⟩,⟨Z1720,Z5828,Z1720,Z1720⟩,⟨Z2623,Z6888,Z2623,Z2623⟩,⟨Z3611,(R Z7808 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u84 Z905 84),Z5415,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1867 u116 116),(R Z6064 u92 92),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2872 u103 103) u127 127),Z7013,(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,Z3835⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4743 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1148 7),(R Z5583 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨(R u126 Z3206 126),Z7364,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z481,Z4950,Z481,Z481⟩,⟨Z1487,(R (R Z5749 u102 102) u127 127),Z1487,Z1487⟩,⟨(R u79 Z2434 79),(R Z6769 u92 92),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3471,(R Z7674 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R Z700 u80 80),(R Z5291 u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1762,Z5845,Z1762,Z1762⟩,⟨Z2667,Z6920,Z2667,Z2667⟩,Z3675⟩,⟨⟨(R u84 Z997 84),(R Z5460 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1921 u69 69) u102 102) u103 103),Z6148,(R (R (R Z1921 u69 69) u102 102) u103 103),(R (R (R Z1921 u69 69) u102 102) u103 103)⟩,⟨Z2920,Z7062,Z2920,Z2920⟩,(R Z4041 u12 12)⟩⟩,⟨⟨⟨Z269,(R Z4807 u12 12),Z269,Z269⟩,⟨(R u121 Z1265 121),Z5676,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z6512,Z2241,Z2241⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7463 u80 80),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z517 u12 12),Z5017,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1564,Z5777,Z1564,Z1564⟩,⟨Z2507,(R Z6825 u108 108),Z2507,Z2507⟩,⟨Z3522,(R Z7735 u92 92),Z3522,Z3522⟩⟩,⟨⟨(R (R Z784 u12 12) u32 32),Z5317,(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z5862 u127 127),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6955 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3733⟩,⟨⟨Z1041,(R Z5487 u127 127),Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R Z6228 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R (R Z7135 u92 92) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4367 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R Z5493 u127 127),Z1049,Z1049⟩,⟨Z2032,Z6248,Z2032,Z2032⟩,⟨(R u121 Z2960 121),Z7164,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4825 u12 12) u127 127),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u121 Z1276 121),Z5685,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2248,(R Z6546 u92 92),Z2248,Z2248⟩,⟨Z3321,Z7505,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z525 79),Z5026,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z5782 u127 127),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨Z2530,(R Z6842 u92 92),Z2530,Z2530⟩,⟨Z3534,(R Z7748 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z828 1),(R Z5339 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,(R Z5867 u127 127),Z1818,Z1818⟩,⟨Z2761,(R Z6972 u92 92),Z2761,Z2761⟩,Z3754⟩⟩,⟨⟨⟨Z35,Z4623,Z35,Z35⟩,⟨(R (R Z1100 u30 30) u54 54),Z5530,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R (R Z6312 u80 80) u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3031 57),Z7272,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,(R Z4869 u12 12),Z387,Z387⟩,⟨Z1341,(R Z5704 u127 127),Z1341,Z1341⟩,⟨Z2339,Z6636,Z2339,Z2339⟩,⟨Z3384,(R Z7557 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z609,Z5051,Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z5813 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6873,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3585,(R Z7767 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R Z887 u20 20),Z5401,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,Z6028,Z1834,Z1834⟩,⟨Z2828,(R Z6995 u92 92),Z2828,Z2828⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1126,Z5567,Z1126,Z1126⟩,⟨(R (R Z2157 u46 46) u58 58),Z6392,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z7326,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4896 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),(R Z5734 u102 102),(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2404,Z6725,Z2404,Z2404⟩,⟨Z3443,(R (R Z7628 u108 108) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z654,Z5256,Z654,Z654⟩,⟨Z1735,Z5833,Z1735,Z1735⟩,⟨Z2652,Z6893,Z2652,Z2652⟩,⟨Z3642,(R Z7823 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z917,Z5426,Z917,Z917⟩,⟨Z1873,Z6100,Z1873,Z1873⟩,⟨(R (R (R Z2877 u87 87) u103 103) u127 127),Z7024,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R (R Z2877 u87 87) u103 103) u127 127)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4750 u12 12) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1206 u32 32),(R Z5660 u102 102),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2207,Z6460,Z2207,Z2207⟩,⟨(R u64 Z3217 64),(R Z7386 u116 116),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z486,Z4963,Z486,Z486⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5757,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2461,(R Z6777 u116 116),Z2461,Z2461⟩,⟨Z3493,(R Z7685 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5298,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1771,Z5850,Z1771,Z1771⟩,⟨Z2674,(R (R Z6936 u80 80) u92 92),Z2674,Z2674⟩,Z3691⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5465,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1931,Z6180,Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R Z7076 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4491,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1067,Z5500,Z1067,Z1067⟩,⟨Z2043,Z6264,Z2043,Z2043⟩,⟨(R u121 Z2964 121),(R Z7184 u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4846 u12 12),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1282,(R Z5692 u127 127),Z1282,Z1282⟩,⟨Z2256,(R (R Z6564 u92 92) u116 116),Z2256,Z2256⟩,⟨Z3351,(R Z7510 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z535,Z5036,Z535,Z535⟩,⟨(R u96 (R u79 Z1585 79) 96),(R Z5787 u127 127),(R u96 (R u79 Z1585 79) 96),(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u121 Z2542 121),Z6850,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3548,(R Z7753 u92 92),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z845 65),(R Z5362 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5871 u127 127),Z1822,Z1822⟩,⟨Z2769,Z6977,Z2769,Z2769⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4649,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1105,(R Z5538 u102 102),Z1105,Z1105⟩,⟨(R u57 Z2102 57),(R Z6332 u80 80),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z7282,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4876 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1350,(R Z5712 u102 102),Z1350,Z1350⟩,⟨Z2346,Z6656,Z2346,Z2346⟩,⟨Z3390,(R (R Z7593 u92 92) u108 108),Z3390,Z3390⟩⟩,⟨⟨(R Z623 u15 15),(R Z5055 u127 127),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1698 65),Z5817,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),(R Z6880 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3593,Z7782,Z3593,Z3593⟩⟩,⟨⟨(R u84 Z894 84),Z5406,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1838,Z6040,Z1838,Z1838⟩,⟨Z2836,(R Z7000 u92 92),Z2836,Z2836⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4729 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z5573,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,Z6408,Z2171,Z2171⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7347,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z470,(R (R Z4900 u12 12) u127 127),Z470,Z470⟩,⟨Z1447,(R Z5738 u102 102),Z1447,Z1447⟩,⟨Z2413,Z6742,Z2413,Z2413⟩,⟨Z3451,(R Z7641 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5270,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1752,(R Z5837 u127 127),Z1752,Z1752⟩,⟨Z2658,(R Z6897 u108 108),Z2658,Z2658⟩,⟨Z3649,(R Z7830 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R Z941 u20 20),(R Z5430 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1885,Z6116,Z1885,Z1885⟩,⟨Z2885,Z7028,Z2885,Z2885⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4782 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1221 84),Z5665,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2232,Z6472,Z2232,Z2232⟩,⟨Z3231,(R Z7417 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z490,Z4977,Z490,Z490⟩,⟨(R u126 (R u96 Z1539 96) 126),Z5766,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2472,(R Z6804 u116 116),Z2472,Z2472⟩,⟨Z3501,(R (R Z7695 u92 92) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5305,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1789,Z5855,Z1789,Z1789⟩,⟨Z2683,(R (R Z6944 u80 80) u116 116),Z2683,Z2683⟩,Z3710⟩,⟨⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5471,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6200,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7085 u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4547 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1074 u69 69),Z5504,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2055,Z6276,Z2055,Z2055⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7232,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4857 u12 12) u102 102),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5696,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2268 u12 12),Z6580,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z3357,(R Z7525 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z5040,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R Z5795 u127 127),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128)⟩,⟨(R u121 Z2550 121),(R Z6861 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3564,(R (R Z7757 u92 92) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z853 65),Z5380,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1826,(R Z5972 u80 80),Z1826,Z1826⟩,⟨(R u126 Z2807 126),Z6981,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4663,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1112,Z5549,Z1112,Z1112⟩,⟨(R u121 Z2119 121),Z6352,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z7292 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4882 u12 12) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,(R Z5720 u102 102),Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6680,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3418,Z7606,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z629 79),(R Z5211 u102 102),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1704 65),Z5825,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),Z6885,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3606,Z7798,Z3606,Z3606⟩⟩,⟨⟨(R u84 Z902 84),(R Z5411 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1851,Z6054,Z1851,Z1851⟩,⟨Z2849,Z7009,Z2849,Z2849⟩,Z3823⟩⟩,⟨⟨⟨Z141,(R Z4737 u12 12),Z141,Z141⟩,⟨(R u7 Z1143 7),Z5578,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2186 u108 108),Z6428,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3199 126),(R Z7357 u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z478,Z4929,Z478,Z478⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5745 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2425 u15 15),Z6758,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3458,(R Z7651 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z695,Z5277,Z695,Z695⟩,⟨(R Z1759 u102 102),(R Z5842 u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2662 u116 116),Z6901,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3671,(R Z7846 u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u84 Z947 84),(R Z5454 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1914,Z6136,Z1914,Z1914⟩,⟨Z2907,(R Z7058 u92 92),Z2907,Z2907⟩,Z3875⟩⟩,⟨⟨⟨Z265,(R Z4797 u12 12),Z265,Z265⟩,⟨(R u57 Z1239 57),(R Z5671 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2238 u108 108),(R Z6488 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R (R Z7451 u80 80) u92 92) u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z509,(R Z5001 u127 127),Z509,Z509⟩,⟨(R u126 Z1545 126),Z5772,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6818,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3517,(R (R Z7728 u108 108) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z781 u12 12) u15 15) u32 32),Z5310,(R (R (R Z781 u12 12) u15 15) u32 32),(R (R (R Z781 u12 12) u15 15) u32 32)⟩,⟨Z1794,(R Z5859 u127 127),Z1794,Z1794⟩,⟨Z2735,Z6952,Z2735,Z2735⟩,Z3716⟩,⟨⟨Z1027,(R Z5480 u127 127),Z1027,Z1027⟩,⟨(R u7 Z1986 7),Z6212,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2952 121),Z7112,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4579,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5508 u127 127),Z1079,Z1079⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z6296 u80 80),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z3021 57),(R Z7251 u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4865 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1336 u92 92),Z5700,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6596 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3375,(R Z7542 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z598 u80 80) u92 92) u108 108),(R Z5046 u127 127),(R (R (R Z598 u80 80) u92 92) u108 108),(R (R (R Z598 u80 80) u92 92) u108 108)⟩,⟨Z1659,Z5805,Z1659,Z1659⟩,⟨Z2563,Z6869,Z2563,Z2563⟩,⟨Z3570,(R (R Z7761 u92 92) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z869,(R Z5389 u127 127),Z869,Z869⟩,⟨Z1830,Z6008,Z1830,Z1830⟩,⟨(R Z2821 u102 102),(R Z6988 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4683,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1121,Z5561,Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z6368,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3088 64),(R Z7301 u80 80),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z436,(R Z4891 u12 12),Z436,Z436⟩,⟨(R Z1391 u92 92),(R Z5730 u102 102),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R Z2396 u102 102),Z6708,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3427,(R Z7619 u108 108),Z3427,Z3427⟩⟩,⟨⟨Z644,Z5233,Z644,Z644⟩,⟨Z1723,Z5829,Z1723,Z1723⟩,⟨Z2632,Z6889,Z2632,Z2632⟩,⟨Z3613,Z7809,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z906 84),(R Z5416 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6068,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2873 u87 87) u127 127),(R Z7014 u116 116),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4745 u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1149 7),Z5584,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2193,(R Z6444 u116 116),Z2193,Z2193⟩,⟨(R u126 Z3207 126),(R Z7375 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z482,(R Z4951 u127 127),Z482,Z482⟩,⟨Z1495,(R Z5750 u102 102),Z1495,Z1495⟩,⟨(R u79 Z2440 79),Z6772,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3472,Z7675,Z3472,Z3472⟩⟩,⟨⟨(R Z701 u80 80),Z5293,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5846 u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2668,(R Z6922 u92 92),Z2668,Z2668⟩,Z3677⟩,⟨⟨(R u84 Z999 84),(R Z5461 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1922 u69 69) u102 102),Z6160,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7064 u108 108),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩,Z4111⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z4811 u12 12),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1268 121),Z5677,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6524,Z2243,Z2243⟩,⟨Z3317,(R (R Z7464 u80 80) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z5018,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1566,(R Z5778 u127 127),Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R Z6827 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R (R Z7737 u92 92) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z811,Z5325,Z811,Z811⟩,⟨(R (R Z1814 u67 67) u103 103),Z5863,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6956,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3737⟩,⟨⟨Z1044,Z5488,Z1044,Z1044⟩,⟨(R u7 Z1995 7),Z6232,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z7139,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4411,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,Z5496,Z1054,Z1054⟩,⟨Z2035,Z6252,Z2035,Z2035⟩,⟨(R u121 Z2961 121),(R Z7167 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4839 u12 12),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1277 121),(R Z5686 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,(R Z6548 u92 92),Z2250,Z2250⟩,⟨Z3322,Z7506,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z526 79),Z5027,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1579 u15 15),Z5784,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 Z2535 121),(R (R Z6844 u92 92) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3545,(R (R Z7750 u92 92) u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u1 Z830 1),Z5353,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1819,(R Z5868 u127 127),Z1819,Z1819⟩,⟨Z2764,Z6974,Z2764,Z2764⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5531 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z6316 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7278,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4873 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1346,Z5705,Z1346,Z1346⟩,⟨Z2342,Z6644,Z2342,Z2342⟩,⟨Z3385,Z7572,Z3385,Z3385⟩⟩,⟨⟨Z618,Z5052,Z618,Z618⟩,⟨(R u65 Z1692 65),Z5814,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6874 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3586,(R (R Z7768 u92 92) u116 116),Z3586,Z3586⟩⟩,⟨⟨(R Z888 u20 20),(R Z5402 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1835,Z6030,Z1835,Z1835⟩,⟨Z2829,(R (R Z6997 u92 92) u108 108),Z2829,Z2829⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4719 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1127,Z5570,Z1127,Z1127⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6396 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z7333 u92 92),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4897 u12 12) u127 127),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5735 u102 102),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2406,Z6731,Z2406,Z2406⟩,⟨Z3445,Z7636,Z3445,Z3445⟩⟩,⟨⟨Z657,(R Z5257 u127 127),Z657,Z657⟩,⟨Z1740,(R Z5834 u127 127),Z1740,Z1740⟩,⟨Z2655,Z6894,Z2655,Z2655⟩,⟨Z3644,Z7824,Z3644,Z3644⟩⟩,⟨⟨Z935,Z5427,Z935,Z935⟩,⟨Z1874,Z6104,Z1874,Z1874⟩,⟨Z2878,(R Z7025 u116 116),Z2878,Z2878⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4768 u12 12),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5661 u102 102),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2210,Z6464,Z2210,Z2210⟩,⟨(R u64 Z3219 64),(R Z7392 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z487,Z4964,Z487,Z487⟩,⟨(R u126 Z1533 126),Z5758,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u64 Z2462 64),(R Z6787 u80 80),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3495,(R Z7687 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5301,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1773,(R Z5851 u127 127),Z1773,Z1773⟩,⟨Z2677,(R Z6938 u80 80),Z2677,Z2677⟩,Z3696⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5468,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,Z6184,Z1937,Z1937⟩,⟨(R u57 Z2941 57),(R Z7077 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4531 u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5501,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2044,Z6268,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7196 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4847 u12 12),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1288,Z5693,Z1288,Z1288⟩,⟨Z2259,(R Z6568 u92 92),Z2259,Z2259⟩,⟨Z3352,Z7515,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z538 79),Z5037,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u79 Z1591 79),(R Z5788 u127 127),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 Z2544 121),Z6856,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3550,(R Z7754 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z847 65),(R Z5371 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,(R Z5872 u127 127),Z1823,Z1823⟩,⟨Z2770,(R Z6978 u108 108),Z2770,Z2770⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,(R Z5540 u102 102),Z1106,Z1106⟩,⟨(R u121 Z2112 121),(R Z6340 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3047 121),(R Z7283 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4879 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1351,(R Z5714 u102 102),Z1351,Z1351⟩,⟨Z2347,Z6664,Z2347,Z2347⟩,⟨Z3412,(R (R Z7595 u92 92) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z625 u15 15),(R Z5056 u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1700 65),Z5820,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),(R Z6881 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3594,Z7784,Z3594,Z3594⟩⟩,⟨⟨Z897,(R Z5407 u127 127),Z897,Z897⟩,⟨Z1839,(R Z6044 u80 80),Z1839,Z1839⟩,⟨Z2839,Z7001,Z2839,Z2839⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4731 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z5574,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2180,Z6416,Z2180,Z2180⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7350,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z472,(R Z4901 u12 12),Z472,Z472⟩,⟨Z1461,(R Z5741 u102 102),Z1461,Z1461⟩,⟨Z2415,(R Z6744 u108 108),Z2415,Z2415⟩,⟨Z3454,(R Z7646 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5272,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1753,Z5838,Z1753,Z1753⟩,⟨Z2659,Z6898,Z2659,Z2659⟩,⟨Z3651,(R Z7840 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R Z942 u20 20),Z5447,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1888,Z6120,Z1888,Z1888⟩,⟨(R u64 Z2887 64),(R (R Z7032 u108 108) u116 116),(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4792 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1223 96),Z5668,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2233,Z6476,Z2233,Z2233⟩,⟨(R Z3237 u61 61),(R (R Z7421 u80 80) u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z491,(R Z4978 u127 127),Z491,Z491⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5767 u127 127),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2482,Z6807,Z2482,Z2482⟩,⟨Z3503,(R Z7696 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5307,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1790,(R Z5856 u127 127),Z1790,Z1790⟩,⟨(R Z2690 u20 20),Z6947,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3712⟩,⟨⟨Z1023,(R Z5472 u127 127),Z1023,Z1023⟩,⟨(R (R Z1950 u46 46) u54 54),Z6204,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7089,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4551 u102 102) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1075 u69 69) u87 87),(R Z5505 u127 127),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2073,Z6284,Z2073,Z2073⟩,⟨Z3018,Z7241,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z336 7),(R Z4859 u12 12),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5697 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2295,Z6584,Z2295,Z2295⟩,⟨Z3359,(R Z7530 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5041 u127 127),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5799,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u121 Z2551 121),Z6864,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3566,(R Z7758 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z854 65),(R Z5381 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5976,Z1827,Z1827⟩,⟨(R u126 Z2809 126),Z6984,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4667,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R Z5550 u127 127),Z1114,Z1114⟩,⟨(R u121 Z2121 121),Z6356,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3060 121),(R (R Z7297 u80 80) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4887 u12 12),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1388 u92 92),(R Z5723 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2386 126),(R Z6684 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,(R Z7608 u108 108),Z3422,Z3422⟩⟩,⟨⟨Z631,Z5219,Z631,Z631⟩,⟨Z1706,Z5826,Z1706,Z1706⟩,⟨Z2613,(R Z6886 u80 80),Z2613,Z2613⟩,⟨Z3609,(R Z7799 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u84 Z903 84),Z5413,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1857,Z6056,Z1857,Z1857⟩,⟨Z2850,Z7010,Z2850,Z2850⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4739 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1145 7),Z5579,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2187,Z6432,Z2187,Z2187⟩,⟨(R u126 Z3204 126),(R (R Z7358 u92 92) u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z479,Z4935,Z479,Z479⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5746 u102 102) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2428,(R Z6762 u116 116),Z2428,Z2428⟩,⟨Z3469,Z7654,Z3469,Z3469⟩⟩,⟨⟨Z696,Z5283,Z696,Z696⟩,⟨(R Z1760 u102 102),Z5843,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2663 u116 116),Z6911,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3672,(R (R Z7849 u108 108) u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u84 Z952 84),(R Z5457 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z6138,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨Z2908,Z7060,Z2908,Z2908⟩,Z3881⟩⟩,⟨⟨⟨Z267,(R (R Z4798 u12 12) u127 127),Z267,Z267⟩,⟨(R u57 Z1242 57),Z5672,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2239 u108 108),Z6492,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7455 u80 80),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R Z5011 u102 102) u127 127),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨(R u126 Z1546 126),(R Z5773 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z6822,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨Z3519,(R Z7729 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z5311 u127 127),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1799,Z5860,Z1799,Z1799⟩,⟨(R (R Z2740 u54 54) u61 61),Z6953,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3727⟩,⟨⟨Z1032,Z5484,Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z6216,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2953 121),(R Z7131 u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4583,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5521 u102 102),Z1082,Z1082⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),(R Z6300 u80 80),(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨(R u57 Z3022 57),(R (R Z7255 u92 92) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4866 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1337 u92 92),(R Z5701 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6600,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3376,Z7546,Z3376,Z3376⟩⟩,⟨⟨Z599,Z5048,Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5806 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6870 u108 108),Z2576,Z2576⟩,⟨Z3574,(R (R Z7763 u92 92) u108 108),Z3574,Z3574⟩⟩,⟨⟨Z881,Z5395,Z881,Z881⟩,⟨Z1831,(R Z6016 u108 108),Z1831,Z1831⟩,⟨Z2825,(R Z6990 u116 116),Z2825,Z2825⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4687,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1123,Z5562,Z1123,Z1123⟩,⟨(R u121 Z2128 121),Z6372,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3089 64),Z7308,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z440,(R Z4892 u12 12),Z440,Z440⟩,⟨(R Z1392 u92 92),(R (R Z5731 u102 102) u127 127),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3428,Z7620,Z3428,Z3428⟩⟩,⟨⟨(R Z650 u69 69),(R Z5234 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1724,Z5830,Z1724,Z1724⟩,⟨Z2634,Z6890,Z2634,Z2634⟩,⟨Z3620,(R Z7810 u116 116),Z3620,Z3620⟩⟩,⟨⟨Z908,(R Z5417 u127 127),Z908,Z908⟩,⟨(R (R Z1869 u108 108) u116 116),Z6076,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z2874 u87 87) u103 103),Z7015,(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,Z3839⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4747 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1182,(R Z5585 u127 127),Z1182,Z1182⟩,⟨Z2194,Z6448,Z2194,Z2194⟩,⟨(R u126 Z3208 126),(R Z7379 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z483,(R Z4955 u102 102),Z483,Z483⟩,⟨Z1496,(R (R Z5751 u102 102) u127 127),Z1496,Z1496⟩,⟨(R (R Z2448 u103 103) u127 127),Z6773,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3473,(R Z7676 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R Z702 u80 80),Z5295,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1764 u102 102),Z5847,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2669,Z6924,Z2669,Z2669⟩,Z3679⟩,⟨⟨(R u84 Z1002 84),(R Z5462 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6168,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7072 u80 80) u92 92),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4115⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4812 u12 12) u127 127),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨(R u121 Z1270 121),Z5678,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,Z6532,Z2244,Z2244⟩,⟨Z3318,(R Z7465 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z519 u15 15),Z5019,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1568,Z5779,Z1568,Z1568⟩,⟨(R u57 Z2512 57),Z6832,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R (R Z7739 u92 92) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z814 1),(R Z5326 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u67 67),Z5864,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2749,(R Z6957 u116 116),Z2749,Z2749⟩,Z3738⟩,⟨⟨Z1046,Z5489,Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R Z6236 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),Z7152,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28496 ok28496)
