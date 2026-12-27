import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s17090 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7527091336166825705524) (lf 155653) (lf 155653)) (node (lf 44535120453701) (lf 8486511200076538052698) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121147479) (lf 7969786164642314584102) (lf 8121147479) (lf 8121147479)) (lf 14630469704)) (node (node (lf 10404368998033204142098) (lf 1008906378532159542) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1761367) (lf 7010510420318724866056) (lf 1761367) (lf 1761367)) (node (lf 3293467) (lf 891820485338775620) (lf 3293467) (lf 3293467)) (lf 981877083783626780)) (node (node (lf 97318121824421) (lf 136347495497792) (lf 97318121824421) (lf 97318121824421)) (node (lf 105784551419033653416149022) (lf 87965896540172) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342697) (lf 1144026463994478620)) (node (node (lf 105015642742935) (lf 1080989262411497544) (lf 105015642742935) (lf 105015642742935)) (node (lf 57731273498697) (lf 855766399552307222) (lf 57731273498697) (lf 57731273498697)) (lf 136350717116456) (lf 1144006672785080360))) (node (node (node (lf 79791760605864921497911300) (lf 1008905279020466228) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57730333810761) (lf 9150666049822886068324) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781943) (lf 96761989693482) (lf 16577781943) (lf 16577781943)) (lf 119860995244116)) (node (node (lf 6375596055) (lf 8043744286519220420662) (lf 6375596055) (lf 6375596055)) (node (lf 9076798002144061472918) (lf 7231916385199915925512) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211569) (lf 1071975465952804952) (lf 3211569) (lf 3211569)) (lf 981883680853491740)) (node (node (lf 1417261) (lf 981902372551442496) (lf 1417261) (lf 1417261)) (node (lf 123709958062288) (lf 96764002959372) (lf 123709958062288) (lf 123709958062288)) (lf 3506547) (lf 1144034160575987740)) (node (node (lf 1405158271735988264) (lf 9150593979034708475980) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 66527500509225) (lf 855780690384781338) (lf 66527500509225) (lf 66527500509225)) (lf 12080185396) (lf 9371900844932887904296))) (node (node (node (lf 1812111379) (lf 8265060178308352278580) (lf 1812111379) (lf 1812111379)) (node (lf 5302214727) (lf 666607513386516488) (lf 5302214727) (lf 5302214727)) (node (lf 140204243271870) (lf 7969849220534656024624) (lf 140204243271870) (lf 140204243271870)) (lf 126458467762266)) (node (node (lf 125905692598437) (lf 9371981917422762115126) (lf 125905692598437) (lf 125905692598437)) (node (lf 136904298930391) (lf 882780300735184904) (lf 136904298930391) (lf 136904298930391)) (lf 3195205) (lf 1144014369366392860)) (node (node (lf 4228243495) (lf 1053968763756265536) (lf 4228243495) (lf 4228243495)) (node (lf 13134550210374361710628) (lf 972858889278275604) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3473791) (lf 9371720700947792756776)) (node (node (lf 140200551866551) (lf 9150566961834990714964) (lf 140200551866551) (lf 140200551866551)) (node (lf 110621361574202983892762670) (lf 8191093047033168429088) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 119858981978166) (lf 6715425585324827770924))) (node (node (node (lf 10134659209) (lf 8412553067204515938358) (lf 10134659209) (lf 10134659209)) (node (lf 5839167571) (lf 74769609474056) (lf 5839167571) (lf 5839167571)) (node (lf 3293453) (lf 882809987549134910) (lf 3293453) (lf 3293453)) (lf 131956831289446)) (node (node (lf 126456052383911) (lf 8043744288718243676218) (lf 126456052383911) (lf 126456052383911)) (node (lf 794715) (lf 855765297221763084) (lf 794715) (lf 794715)) (lf 3211615) (lf 128649974513692)) (node (node (lf 131953275011240) (lf 1117009263874179144) (lf 131953275011240) (lf 131953275011240)) (node (lf 108203214782563297027211302) (lf 720658405899059222) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 16107044892) (lf 8264961092519480180776)) (node (node (lf 97926090784102505085681668) (lf 9371999948313946046548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175186096) (lf 747687705076613156) (lf 16175186096) (lf 16175186096)) (lf 139650460008506) (lf 954857684640268332)))) (node (node (node (node (lf 548899) (lf 8264961099116549947444) (lf 548899) (lf 548899)) (node (lf 48933703852103) (lf 8634112174264247173210) (lf 48933703852103) (lf 48933703852103)) (node (lf 8523800631) (lf 7231979452087373643814) (lf 8523800631) (lf 8523800631)) (lf 15704342600)) (node (node (lf 2214830107) (lf 8043699250522946633782) (lf 2214830107) (lf 2214830107)) (node (lf 52232641372183) (lf 7674593206973476683784) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309861) (lf 108858631077958) (lf 3309861) (lf 3309861)) (lf 837764092583575580)) (node (node (lf 96768366002340) (lf 1008918473160097856) (lf 96768366002340) (lf 96768366002340)) (node (lf 140202833862875) (lf 972867685371379724) (lf 140202833862875) (lf 140202833862875)) (lf 3457387) (lf 1026937269984591900)) (node (node (lf 1107986125593821334) (lf 1117019159478976584) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 62129454243881) (lf 747685501624123418) (lf 62129454243881) (lf 62129454243881)) (lf 11543248940) (lf 1080956277062434856))) (node (node (node (lf 9887652997286160605188) (lf 1116991671687970868) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 99135754527527676485877828) (lf 9150666053121420951658) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1693419988264484952) (lf 891817184522125354) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 131955623329876)) (node (node (lf 10625756950164884652048) (lf 9371909859828724056118) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48934106603593) (lf 7969786148149640167432) (lf 48934106603593) (lf 48934106603593)) (lf 3391797) (lf 100059853537308)) (node (node (lf 26941055082509) (lf 1117010363385823296) (lf 26941055082509) (lf 26941055082509)) (node (lf 1859683) (lf 104460584468492) (lf 1859683) (lf 1859683)) (lf 3424633) (lf 1080989262411497500)) (node (node (lf 1414162721943142426) (lf 9150666036628746534988) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1630363545429098570) (lf 891817184522125338) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 119858847760436) (lf 8265123222106065813544))) (node (node (node (lf 10182836931262867980292) (lf 8265096207105371308084) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449731143) (lf 666607518621007880) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 7674728336952530599984) (lf 3252619) (lf 3252619)) (lf 139652607492186)) (node (node (lf 125356406538405) (lf 954865381221597242) (lf 125356406538405) (lf 125356406538405)) (node (lf 15101272277) (lf 8191246156226359771144) (lf 15101272277) (lf 15101272277)) (lf 3293511) (lf 1026922976333217820)) (node (node (lf 35737416605737) (lf 1144042956669141056) (lf 35737416605737) (lf 35737416605737)) (node (lf 15369781412) (lf 720657307058569236) (lf 15369781412) (lf 15369781412)) (lf 11543085084) (lf 7822230227550390878248)) (node (node (lf 17047216310) (lf 9150593983432754987092) (lf 17047216310) (lf 17047216310)) (node (lf 140203773485287) (lf 7969786161343779700768) (lf 140203773485287) (lf 140203773485287)) (lf 128655075131446) (lf 819749694476828716))) (node (node (node (lf 14563860617) (lf 918834384642506806) (lf 14563860617) (lf 14563860617)) (node (lf 14698602707) (lf 74771756957704) (lf 14698602707) (lf 14698602707)) (node (lf 3260687) (lf 8191246185913173721150) (lf 3260687) (lf 3260687)) (lf 136355146301546)) (node (node (lf 3288670247) (lf 9150620990736868098106) (lf 3288670247) (lf 3288670247)) (node (lf 794709) (lf 1071938082556772364) (lf 794709) (lf 794709)) (lf 3342687) (lf 112155286896668)) (node (node (lf 12550856883) (lf 1026938369496236104) (lf 12550856883) (lf 12550856883)) (node (lf 135805726941383) (lf 7969714098252183502870) (lf 135805726941383) (lf 135805726941383)) (lf 98967321215016) (lf 7822257249148155150376)) (node (node (lf 15302492357) (lf 8412697199984778100822) (lf 15302492357) (lf 15302492357)) (node (lf 811059) (lf 7010555471708161441828) (lf 811059) (lf 811059)) (lf 14362001472) (lf 8265096202707324796972)))) (node (node (node (node (lf 2483134469) (lf 9371765743541136310324) (lf 2483134469) (lf 2483134469)) (node (lf 48933166964745) (lf 9371972933313251541088) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114800375) (lf 891803990651093030) (lf 17114800375) (lf 17114800375)) (lf 116561923440716)) (node (node (lf 2214846491) (lf 8043735279319965663286) (lf 2214846491) (lf 2214846491)) (node (lf 119311441748167) (lf 8781397851398063046664) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309863) (lf 8191327255104513048646) (lf 3309863) (lf 3309863)) (lf 981879282806915100)) (node (node (lf 32438747504683) (lf 981901273039798336) (lf 32438747504683) (lf 32438747504683)) (node (lf 1144037465621479638) (lf 96760244813836) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3375473) (lf 1144030862041055260)) (node (node (lf 8120623157) (lf 1117024657037197384) (lf 8120623157) (lf 8120623157)) (node (lf 66528037642341) (lf 972865486348091418) (lf 66528037642341) (lf 66528037642341)) (lf 119858310889516) (lf 8855355982071061905448))) (node (node (node (lf 1140957193) (lf 981883680853655604) (lf 1140957193) (lf 1140957193)) (node (lf 12175256455500821782594) (lf 675614712372756488) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 2089087) (lf 108858631045162) (lf 2089087) (lf 2089087)) (lf 123159664394326)) (node (node (lf 2885984291) (lf 9150566945342316298294) (lf 2885984291) (lf 2885984291)) (node (lf 66526426882121) (lf 7305766411889671651336) (lf 66526426882121) (lf 66526426882121)) (lf 3277113) (lf 963870381587218460)) (node (node (lf 11812577444) (lf 1117012562409111616) (lf 11812577444) (lf 11812577444)) (node (lf 15504023779) (lf 130849266532364) (lf 15504023779) (lf 15504023779)) (lf 3539321) (lf 1080990361923141660)) (node (node (lf 1482925) (lf 8634040113371674230868) (lf 1482925) (lf 1482925)) (node (lf 1949931) (lf 1071961172301299738) (lf 1949931) (lf 1949931)) (lf 128654940913716) (lf 8855473075661373751336))) (node (node (node (lf 10256632915856606773254) (lf 8265123228703135580212) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 62128917192781) (lf 7010438362724686807048) (lf 62128917192781) (lf 62128917192781)) (node (lf 3547567) (lf 936845486496284720) (lf 3547567) (lf 3547567)) (lf 136354475212896)) (node (node (lf 88858040197222780681601030) (lf 1116994970222854202) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1794139) (lf 999873890375778312) (lf 1794139) (lf 1794139)) (lf 3195211) (lf 4832362524)) (node (node (lf 62126769446953) (lf 1035940071326974024) (lf 62126769446953) (lf 62126769446953)) (node (lf 61029942616135) (lf 8781370836397368541204) (lf 61029942616135) (lf 61029942616135)) (lf 13690830876) (lf 8633886966795087544360)) (node (node (lf 1441187619047604256) (lf 9150611997831264501844) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 139654084813030) (lf 7674728328156437577760) (lf 139654084813030) (lf 139654084813030)) (lf 12482773050) (lf 9371765739143089799212))) (node (node (node (lf 14563942537) (lf 1008906378532094006) (lf 14563942537) (lf 14563942537)) (node (lf 5704818709) (lf 7231844327605877866504) (lf 5704818709) (lf 5704818709)) (node (lf 3162391) (lf 8191327250706466537534) (lf 3162391) (lf 3162391)) (lf 139654620758136)) (node (node (lf 7046766631) (lf 112155286896704) (lf 7046766631) (lf 7046766631)) (node (lf 696349) (lf 2818785292) (lf 696349) (lf 696349)) (lf 3424613) (lf 125351037042716)) (node (node (lf 12148056213) (lf 1144031961552699464) (lf 12148056213) (lf 12148056213)) (node (lf 1108016365720846534) (lf 855766396733571094) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 11274879016) (lf 954855485616947240)) (node (node (lf 98530627489893313900199942) (lf 8412724221582542372950) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 7305766427282834440228) (lf 2023603) (lf 2023603)) (lf 15435874368) (lf 9371900847131911159852)))) (node (node (node (node (lf 319495) (lf 918833285130879028) (lf 319495) (lf 319495)) (node (lf 44535120437257) (lf 9372063005305799114848) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114783975) (lf 8191327237512327004198) (lf 17114783975) (lf 17114783975)) (lf 126457528238156)) (node (node (lf 2080595991) (lf 8634031089679745056822) (lf 2080595991) (lf 2080595991)) (node (lf 122609976533143) (lf 74771757088776) (lf 122609976533143) (lf 122609976533143)) (node (lf 3309867) (lf 1071978764487606346) (lf 3309867) (lf 3309867)) (lf 98960341893148)) (node (node (lf 58827831861283) (lf 1053958868151468096) (lf 58827831861283) (lf 58827831861283)) (node (lf 1843297) (lf 118753161723916) (lf 1843297) (lf 1843297)) (lf 3482023) (lf 1026940568519524380)) (node (node (lf 4362510377) (lf 9150539935839179931724) (lf 4362510377) (lf 4362510377)) (node (lf 57731139051561) (lf 96760244813850) (lf 57731139051561) (lf 57731139051561)) (lf 139649520484396) (lf 8265096200508301541416))) (node (node (node (lf 2214731785) (lf 1116991671688036404) (lf 2214731785) (lf 2214731785)) (node (lf 13960323268) (lf 855758700151930888) (lf 13960323268) (lf 13960323268)) (node (lf 140204310388959) (lf 122052770775082) (lf 140204310388959) (lf 140204310388959)) (lf 136353804124246)) (node (node (lf 55528894308389) (lf 9371954895824997842998) (lf 55528894308389) (lf 55528894308389)) (node (lf 66526963769417) (lf 7305793433487435923464) (lf 66526963769417) (lf 66526963769417)) (lf 3522875) (lf 1035927976698888220)) (node (node (lf 7449485359) (lf 1117015860944044096) (lf 7449485359) (lf 7449485359)) (node (lf 1876069) (lf 747678904554307604) (lf 1876069) (lf 1876069)) (lf 3359103) (lf 1117021358502264860)) (node (node (lf 69823350956087) (lf 8265123246295321624660) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826572574827) (lf 130849266286618) (lf 69826572574827) (lf 69826572574827)) (lf 102266795671606) (lf 9371999924124690235432))) (node (node (node (lf 84023517546408279781031942) (lf 9150639001836842729524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15034097868) (lf 8191029983444245594120) (lf 15034097868) (lf 15034097868)) (node (lf 3326217) (lf 1071953475720249392) (lf 3326217) (lf 3326217)) (lf 131956697071716)) (node (node (lf 127005875314855) (lf 8486457139288823463994) (lf 127005875314855) (lf 127005875314855)) (node (lf 14899962066) (lf 972852293282758664) (lf 14899962066) (lf 14899962066)) (lf 3391829) (lf 119852807749660)) (node (node (lf 132503030833321) (lf 1008922871206674504) (lf 132503030833321) (lf 132503030833321)) (node (lf 108203214782563847118798918) (lf 7969849205141493235732) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 15033171996) (lf 819747495990444072)) (node (node (lf 46734412161093) (lf 9150621005030519259220) (lf 46734412161093) (lf 46734412161093)) (node (lf 1657386792662138928) (lf 972865487422292000) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 126456320278586) (lf 954857684640202796))) (node (node (node (lf 118757994446984) (lf 1116992771199598646) (lf 118757994446984) (lf 118757994446984)) (node (lf 118761551708356) (lf 738665108498317320) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293463) (lf 8781650082664010203198) (lf 3293463) (lf 3293463)) (lf 92363272028188)) (node (node (lf 3288670217) (lf 123151745351744) (lf 3288670217) (lf 3288670217)) (node (lf 69825498701915) (lf 130849265893388) (lf 69825498701915) (lf 69825498701915)) (lf 3408231) (lf 981896874993221660)) (node (node (lf 4228309015) (lf 1026943867054456904) (lf 4228309015) (lf 4228309015)) (node (lf 1108016365720617126) (lf 792716004769005590) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 125355600674856) (lf 1035920280117575720)) (node (node (lf 1884359) (lf 9150666042126304673878) (lf 1884359) (lf 1884359)) (node (lf 135255098540210) (lf 1071946878650482724) (lf 135255098540210) (lf 135255098540210)) (lf 17046683712) (lf 9150620983040286703660))))) (node (node (node (node (node (lf 286725) (lf 7822239241346715402292) (lf 286725) (lf 286725)) (node (lf 48933166964805) (lf 8634085152666482901082) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147447) (lf 8191147093527231856678) (lf 8121147447) (lf 8121147447)) (lf 15033172040)) (node (node (lf 10404369013426501148690) (lf 1026920777310076982) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 48934106587159) (lf 7231871349203642138632) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326235) (lf 7969930296323065118788) (lf 3326235) (lf 3326235)) (lf 1008898681950502940)) (node (node (lf 92919941079177) (lf 139646433034304) (lf 92919941079177) (lf 92919941079177)) (node (lf 105785658228184424395685918) (lf 972865486348091404) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3359083) (lf 963886874261880860)) (node (node (lf 855784546461073558) (lf 1117018059967332424) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 57731273498665) (lf 8191327228716233981974) (lf 57731273498665) (lf 57731273498665)) (lf 139649252048936) (lf 954855485617012776))) (node (node (node (lf 1376393) (lf 1026919677798383668) (lf 1376393) (lf 1376393)) (node (lf 48933703852041) (lf 9150639029324633423974) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577650871) (lf 972874282441244714) (lf 16577650871) (lf 16577650871)) (lf 123159530176596)) (node (node (lf 6375858207) (lf 8486466144289054965814) (lf 6375858207) (lf 6375858207)) (node (lf 9076798001593970114710) (lf 7305703361494888349704) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244337) (lf 1008905279020367900)) (node (node (lf 26941055131685) (lf 1008923970718318656) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709958062240) (lf 1071953475719790604) (lf 123709958062240) (lf 123709958062240)) (lf 3252619) (lf 1026943867054456860)) (node (node (lf 34638576050203) (lf 8486529206778466173004) (lf 34638576050203) (lf 34638576050203)) (node (lf 108807751488355205353373736) (lf 972874282441244698) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 112162266251316) (lf 8043744278822639026216))) (node (node (node (lf 1812127763) (lf 9150503893848021368884) (lf 1812127763) (lf 1812127763)) (node (lf 6375989323) (lf 5903624711100845686792) (lf 6375989323) (lf 6375989323)) (node (lf 140204243140798) (lf 855780693203468336) (lf 140204243140798) (lf 140204243140798)) (lf 128657491050586)) (node (node (lf 125906229469349) (lf 9150639002936354357302) (lf 125906229469349) (lf 125906229469349)) (node (lf 15101272279) (lf 891787497976676360) (lf 15101272279) (lf 15101272279)) (lf 3162439) (lf 102258876825628)) (node (node (lf 7449468967) (lf 1117019159478976576) (lf 7449468967) (lf 7449468967)) (node (lf 1603338648727093284) (lf 81370839990292) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3506559) (lf 6715425583125804515368)) (node (node (lf 12819316918) (lf 9371927890719907987540) (lf 12819316918) (lf 12819316918)) (node (lf 132507192090855) (lf 7969741125347505913888) (lf 132507192090855) (lf 132507192090855)) (lf 123157516910646) (lf 810742495222071340))) (node (node (node (lf 14563860629) (lf 8633913996089433210934) (lf 14563860629) (lf 14563860629)) (node (lf 6107619411) (lf 855758700152045576) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 8781532989073698357310) (lf 3162383) (lf 3162383)) (lf 136354877866086)) (node (node (lf 15436529831) (lf 8265123232001670463546) (lf 15436529831) (lf 15436529831)) (node (lf 745557) (lf 81368826675212) (lf 745557) (lf 745557)) (lf 3244383) (lf 131948912050204)) (node (node (lf 3959857203) (lf 1144030862041055304) (lf 3959857203) (lf 3959857203)) (node (lf 131407143526599) (lf 855766396733440022) (lf 131407143526599) (lf 131407143526599)) (lf 16643981340) (lf 8855256902879259574312)) (node (node (lf 125908377247941) (lf 9150666041026793046100) (lf 125908377247941) (lf 125908377247941)) (node (lf 16174940336) (lf 855774093314965540) (lf 16174940336) (lf 16174940336)) (lf 589888) (lf 1008900880974020652)))) (node (node (node (node (lf 9518817198302440767492) (lf 8412535051706494795828) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 57729796874311) (lf 9150666044325327929434) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798679) (lf 855775193632063526) (lf 7986798679) (lf 7986798679)) (lf 16107044936)) (node (node (lf 15944730714125) (lf 8265060179407863906358) (lf 15944730714125) (lf 15944730714125)) (node (lf 103367511432038939215151174) (lf 7969741112153366380552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162407) (lf 1071965570347909190) (lf 3162407) (lf 3162407)) (lf 94562295316508)) (node (node (lf 92919873962120) (lf 1026932871938015296) (lf 92919873962120) (lf 92919873962120)) (node (lf 140202833862871) (lf 90166933094412) (lf 140202833862871) (lf 140202833862871)) (lf 3539307) (lf 1035944469373550620)) (node (node (lf 1107989974220062870) (lf 1144040757645852744) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66527500755017) (lf 87963749056538) (lf 66527500755017) (lf 66527500755017)) (lf 11543314476) (lf 1116985074618269736))) (node (node (node (lf 9887797121270329483268) (lf 1144013269854847028) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 99135754527527676485861384) (lf 9372063010803357253738) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2040054) (lf 104458571202602) (lf 2040054) (lf 2040054)) (lf 136353669906516)) (node (node (lf 10625756967207516225552) (lf 8265123229802647207990) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 66526426882133) (lf 792708308187611144) (lf 66526426882133) (lf 66526426882133)) (lf 3522871) (lf 100060390408220)) (node (node (lf 1351106279510458404) (lf 1144031961552699456) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6913040483) (lf 1071961172301299724) (lf 6913040483) (lf 6913040483)) (lf 3449251) (lf 1117018059967332380)) (node (node (lf 12752216242) (lf 8043744303011894837332) (lf 12752216242) (lf 12752216242)) (node (lf 1630363545429098538) (lf 972881979022753818) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 123157382692916) (lf 9150566937645734903848))) (node (node (node (lf 14295670933) (lf 9150539922645040398388) (lf 14295670933) (lf 14295670933)) (node (lf 1712209) (lf 675614712641273864) (lf 1712209) (lf 1712209)) (node (lf 3293443) (lf 7674737344151785357360) (lf 3293443) (lf 3293443)) (lf 125359358771296)) (node (node (lf 125356406571173) (lf 1026922976333267002) (lf 125356406571173) (lf 125356406571173)) (node (lf 16711885013) (lf 891787499989942280) (lf 16711885013) (lf 16711885013)) (lf 3342663) (lf 1035930175722176540)) (node (node (lf 62125695672361) (lf 1117024657037197376) (lf 62125695672361) (lf 62125695672361)) (node (lf 125909249589412) (lf 7010483405318030360596) (lf 125909249589412) (lf 125909249589412)) (lf 12214255644) (lf 7896017203845363302440)) (node (node (lf 4362592305) (lf 8486529211176512684116) (lf 4362592305) (lf 4362592305)) (node (lf 1144046262788374758) (lf 7969849211738563002400) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 131953610063926) (lf 7822239236948668891180))) (node (node (node (lf 10805747849) (lf 954863182198341686) (lf 10805747849) (lf 10805747849)) (node (lf 119861130461395) (lf 972852292208508936) (lf 119861130461395) (lf 119861130461395)) (node (lf 3293455) (lf 891817186803892286) (lf 3293455) (lf 3293455)) (lf 139653681234026)) (node (node (lf 26940786663433) (lf 9150639005135377612858) (lf 26940786663433) (lf 26940786663433)) (node (lf 794701) (lf 82465117093900) (lf 794701) (lf 794701)) (lf 3514795) (lf 116553870278684)) (node (node (lf 102266796671155) (lf 1053959967663112264) (lf 102266796671155) (lf 102266796671155)) (node (lf 135805726941351) (lf 720658410730946582) (lf 135805726941351) (lf 135805726941351)) (lf 100066832859176) (lf 9150422822457658785832)) (node (node (lf 15302557893) (lf 8486484176279750525014) (lf 15302557893) (lf 15302557893)) (node (lf 1666396739890462770) (lf 7969786163542802956324) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 14630469696) (lf 8412670155297269645356)))) (node (node (node (node (lf 4630814725) (lf 837768491032854580) (lf 4630814725) (lf 4630814725)) (node (lf 57729259986953) (lf 9150621011627589025888) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130791) (lf 891803992664358950) (lf 16712130791) (lf 16712130791)) (lf 119860458373196)) (node (node (lf 2214846487) (lf 8265096208204882935862) (lf 2214846487) (lf 2214846487)) (node (lf 122610110881991) (lf 792708304429465608) (lf 122610110881991) (lf 122610110881991)) (node (lf 3326247) (lf 972886378143219782) (lf 3326247) (lf 3326247)) (lf 1116987273641295900)) (node (node (lf 32438613270563) (lf 1008922871206674496) (lf 32438613270563) (lf 32438613270563)) (node (lf 139653010940122) (lf 104457765732364) (lf 139653010940122) (lf 139653010940122)) (lf 3408241) (lf 1080981565829988380)) (node (node (lf 4362526761) (lf 1144046255204073544) (lf 4362526761) (lf 4362526761)) (node (lf 62129454227529) (lf 87967909806106) (lf 62129454227529) (lf 62129454227529)) (lf 126455380754476) (lf 9150503887250951602216))) (node (node (node (lf 2214731789) (lf 1008905279020531764) (lf 2214731789) (lf 2214731789)) (node (lf 12175328519692063694914) (lf 74768535617544) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1720444884563640414) (lf 1071965570347876394) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 125358687682646)) (node (node (lf 2886000675) (lf 9371927874227233570870) (lf 2886000675) (lf 2886000675)) (node (lf 53332287332425) (lf 855758700957646856) (lf 53332287332425) (lf 53332287332425)) (lf 3359035) (lf 981884780365135900)) (node (node (lf 3288719403) (lf 1026943867054456896) (lf 3288719403) (lf 3288719403)) (node (lf 15772459235) (lf 675621309711040532) (lf 15772459235) (lf 15772459235)) (lf 3187075) (lf 1117019159478976540)) (node (node (lf 1564735) (lf 8855401042256591503444) (lf 1564735) (lf 1564735)) (node (lf 1925346) (lf 972886377069330458) (lf 1925346) (lf 1925346)) (lf 131953475846196) (lf 9150620980841263448104))) (node (node (node (lf 10256777031044682629126) (lf 9150566944242804670516) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62128917192777) (lf 7231799291609604079624) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 8191327243009885143088) (lf 3178761) (lf 3178761)) (lf 139653010145376)) (node (node (lf 88859811084653856798556166) (lf 9150503897146556252218) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521051) (lf 7969930263337716285448) (lf 6107521051) (lf 6107521051)) (lf 3244363) (lf 112155286831132)) (node (node (lf 91880723694654925561987088) (lf 1117004865827602504) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 61029942616103) (lf 6494001592850987663380) (lf 61029942616103) (lf 61029942616103)) (lf 14227767324) (lf 9150395800859894513704)) (node (node (lf 4765294659) (lf 9371972926716181774420) (lf 4765294659) (lf 4765294659)) (node (lf 139654017663206) (lf 7674737335355692335136) (lf 139654017663206) (lf 139654017663206)) (lf 12482838586) (lf 837764092986343468))) (node (node (node (lf 87970997764232) (lf 1026920777310011446) (lf 87970997764232) (lf 87970997764232)) (node (lf 12544182333624451366932) (lf 7305631303900850290696) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211543) (lf 972881980096708670) (lf 3211543) (lf 3211543)) (lf 774711497837576220)) (node (node (lf 57727112241161) (lf 116553870278720) (lf 57727112241161) (lf 57727112241161)) (node (lf 630813) (lf 104457765601292) (lf 630813) (lf 630813)) (lf 3457381) (lf 131948912115740)) (node (node (lf 99517749035156) (lf 1008926169741606984) (lf 99517749035156) (lf 99517749035156)) (node (lf 1108016365720846502) (lf 972859988790034454) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 112161460944936) (lf 963862685005905960)) (node (node (lf 98531217785703672605851654) (lf 8486511197877514797142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 8191246171619522560036) (lf 1859795) (lf 1859795)) (lf 15704342592) (lf 8265123224305089069100)))) (node (node (node (node (lf 581639) (lf 954862082686713908) (lf 581639) (lf 581639)) (node (lf 57730333745221) (lf 8855473108646722584676) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114783959) (lf 972868785957175334) (lf 17114783959) (lf 17114783959)) (lf 131955086458956)) (node (node (lf 4228112411) (lf 8855392018564662329398) (lf 4228112411) (lf 4228112411)) (node (lf 8191327264458147414166) (lf 999873890375516168) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3375405) (lf 130849266532426) (lf 3375405) (lf 3375405)) (lf 98960878764060)) (node (node (lf 10994520702001000833058) (lf 1080980466318344256) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 123710025179345) (lf 6979665932) (lf 123710025179345) (lf 123710025179345)) (lf 3539313) (lf 1035947767908483100)) (node (node (lf 8120705077) (lf 9371900864724097204300) (lf 8120705077) (lf 8120705077)) (node (lf 66528037642313) (lf 104457765732378) (lf 66528037642313) (lf 66528037642313)) (lf 100067638165556) (lf 8486457129393218813992))) (node (node (node (lf 3288473609) (lf 1144013269854912564) (lf 3288473609) (lf 3288473609)) (node (lf 13960323268) (lf 74771756843016) (lf 13960323268) (lf 13960323268)) (node (lf 140204310388927) (lf 130849266532394) (lf 140204310388927) (lf 140204310388927)) (lf 139652339056726)) (node (node (lf 55528894341157) (lf 8486529194683838267446) (lf 55528894341157) (lf 55528894341157)) (node (lf 123709622509781) (lf 7674728314962298044424) (lf 123709622509781) (lf 123709622509781)) (lf 3350935) (lf 1053942375476805660)) (node (node (lf 3154468903) (lf 1035953265466703936) (lf 3154468903) (lf 3154468903)) (node (lf 57731139018789) (lf 81366679240724) (lf 57731139018789) (lf 57731139018789)) (lf 3383707) (lf 1117024657037197340)) (node (node (lf 69823350956063) (lf 8412697198885266473044) (lf 69823350956063) (lf 69823350956063)) (node (lf 69826572574823) (lf 999917870841004058) (lf 69826572574823) (lf 69826572574823)) (lf 12214337590) (lf 9150666016837537234984))) (node (node (node (lf 14429905047) (lf 9372062981116543303732) (lf 14429905047) (lf 14429905047)) (node (lf 16107839692) (lf 720650709317664776) (lf 16107839692) (lf 16107839692)) (node (lf 3195149) (lf 7305793463174249873470) (lf 3195149) (lf 3195149)) (lf 136354743648356)) (node (node (lf 12215189671) (lf 8855392020763685584954) (lf 12215189671) (lf 12215189671)) (node (lf 1818843) (lf 999873891047030792) (lf 1818843) (lf 1818843)) (lf 3359063) (lf 123151745286172)) (node (node (lf 11879678120) (lf 1026937269984591944) (lf 11879678120) (lf 11879678120)) (node (lf 108203214782563847118798886) (lf 855765300040679444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 15301640220) (lf 7822239234749645635624)) (node (node (lf 55530505183301) (lf 9371981933915436531796) (lf 55530505183301) (lf 55530505183301)) (node (lf 1657386792259289136) (lf 8781623044573571514400) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 128655343566906) (lf 1035922479140831276))) (node (node (node (lf 118757994430600) (lf 1144014369366474806) (lf 118757994430600) (lf 118757994430600)) (node (lf 118761551708308) (lf 7010501413119470108680) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326231) (lf 1071961172301643838) (lf 3326231) (lf 3326231)) (lf 92363808899100)) (node (node (lf 7046832169) (lf 125351037042752) (lf 7046832169) (lf 7046832169)) (node (lf 69825498701911) (lf 747685501624123404) (lf 69825498701911) (lf 69825498701911)) (lf 3424615) (lf 1008918473160097820)) (node (node (lf 3691307031) (lf 1117015860944044104) (lf 3691307031) (lf 3691307031)) (node (lf 9076870067985174806694) (lf 855766397539041302) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126455112319016) (lf 1053934678895493160)) (node (node (lf 15436792007) (lf 9372026971011221946454) (lf 15436792007) (lf 15436792007)) (node (lf 2023543) (lf 855775192826593318) (lf 2023543) (lf 2023543)) (lf 13690830920) (lf 9150666019036560490540))))) (node (node (node (node (node (lf 548869) (lf 7896026217641687826484) (lf 548869) (lf 548869)) (node (lf 57729259987013) (lf 8855446081551400173658) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523800679) (lf 792724800862027814) (lf 8523800679) (lf 8523800679)) (lf 15301640264)) (node (node (lf 18143888236565) (lf 1116992771199664182) (lf 18143888236565) (lf 18143888236565)) (node (lf 52232775721031) (lf 7305658325498614562824) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244321) (lf 936856481612562500) (lf 3244321) (lf 3244321)) (lf 1080956277062172700)) (node (node (lf 97318121824393) (lf 954875276826345536) (lf 97318121824393) (lf 97318121824393)) (node (lf 105785658223678075989245982) (lf 855774093314916364) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3391851) (lf 981901273039798300)) (node (node (lf 1107989974220161190) (lf 1053968763756265544) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66528037642343) (lf 972859989864153110) (lf 66528037642343) (lf 66528037642343)) (lf 98967589650476) (lf 963862685005971496))) (node (node (node (lf 42333143932933) (lf 1035926877187342388) (lf 42333143932933) (lf 42333143932933)) (node (lf 57729796874249) (lf 9150666050922397696102) (lf 57729796874249) (lf 57729796874249)) (node (lf 2039929) (lf 96764002959402) (lf 2039929) (lf 2039929)) (lf 125358553464916)) (node (node (lf 1318945) (lf 8634040096878999814198) (lf 1318945) (lf 1318945)) (node (lf 1777753) (lf 792708306174345224) (lf 1777753) (lf 1777753)) (lf 3260721) (lf 1116991671687872540)) (node (node (lf 26941055131661) (lf 1035945568885194816) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709957996704) (lf 882809985133166604) (lf 123709957996704) (lf 123709957996704)) (lf 3375481) (lf 1080987063388209180)) (node (node (lf 1414164371814629418) (lf 9150611993433217990732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1925227) (lf 96764002959386) (lf 1925227) (lf 1925227)) (lf 116560312827956) (lf 8265105207707556298792))) (node (node (node (lf 1220629) (lf 7896161325630509187124) (lf 1220629) (lf 1220629)) (node (lf 7449731147) (lf 6124985639985762959368) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 8781505959779352690736) (lf 3187075) (lf 3187075)) (lf 131956025983066)) (node (node (lf 98967590600869) (lf 9371999931821271629878) (lf 98967590600869) (lf 98967590600869)) (node (lf 16711885015) (lf 7674737322161552801800) (lf 16711885015) (lf 16711885015)) (lf 3211591) (lf 954865381221548060)) (node (node (lf 1450033) (lf 1144040757645852736) (lf 1450033) (lf 1450033)) (node (lf 125909316706469) (lf 1071938082556821524) (lf 125909316706469) (lf 125909316706469)) (lf 16643981319) (lf 810740296198815784)) (node (node (lf 139650796044470) (lf 8412724220483030745172) (lf 139650796044470) (lf 139650796044470)) (node (lf 140203907735787) (lf 792721498568998944) (lf 140203907735787) (lf 140203907735787)) (lf 125356540198966) (lf 8486313016404165951532))) (node (node (node (lf 10805764233) (lf 9150422830154240180278) (lf 10805764233) (lf 10805764233)) (node (lf 14430150867) (lf 882780298318921736) (lf 14430150867) (lf 14430150867)) (node (lf 3211535) (lf 7674737351848366751806) (lf 3211535) (lf 3211535)) (lf 139653412798566)) (node (node (lf 1384489) (lf 9150566947541339553850) (lf 1384489) (lf 1384489)) (node (lf 745549) (lf 972858889278226444) (lf 745549) (lf 745549)) (lf 3277151) (lf 136347495432220)) (node (node (lf 3959873587) (lf 981902372551442504) (lf 3959873587) (lf 3959873587)) (node (lf 131407143526567) (lf 972859988789903382) (lf 131407143526567) (lf 131407143526567)) (lf 17046683676) (lf 9150404808059149271080)) (node (node (lf 125358554316997) (lf 9372026969911710318676) (lf 125358554316997) (lf 125358554316997)) (node (lf 974947) (lf 972867685371428900) (lf 974947) (lf 974947)) (lf 13690830912) (lf 8043699245025388494892)))) (node (node (node (node (lf 872488965) (lf 8633895980591412068404) (lf 872488965) (lf 872488965)) (node (lf 44535120453641) (lf 9372063002007264231514) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 8191210143922015158310) (lf 7986798647) (lf 7986798647)) (lf 16643981384)) (node (node (lf 1946378253) (lf 9150503894947532996662) (lf 1946378253) (lf 1946378253)) (node (lf 103367511432038939215151126) (lf 8191102041038283653128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227943) (lf 7969930297422576746566) (lf 3227943) (lf 3227943)) (lf 918828887084204060)) (node (node (lf 96768366002312) (lf 1117004865827602496) (lf 96768366002312) (lf 96768366002312)) (node (lf 140202699612375) (lf 91264431472652) (lf 140202699612375) (lf 140202699612375)) (lf 3244399) (lf 1080980466318344220)) (node (node (lf 4362526773) (lf 1080992560946430024) (lf 4362526773) (lf 4362526773)) (node (lf 66527500754985) (lf 855771894291628058) (lf 66527500754985) (lf 66527500754985)) (lf 116559775957036) (lf 7822338313941447966760))) (node (node (node (lf 9887797121271134814221) (lf 954862082686779444) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 58829979623499) (lf 9372063014101892137072) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712122584) (lf 104460584468522) (lf 16712122584) (lf 16712122584)) (lf 139652204838996)) (node (node (lf 1835169) (lf 8412697182392592056374) (lf 1835169) (lf 1835169)) (node (lf 53332287348809) (lf 8781442887394336833544) (lf 53332287348809) (lf 53332287348809)) (lf 3178809) (lf 918834384642424860)) (node (node (lf 1351106279510458380) (lf 1008926169741606976) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7181475939) (lf 999917870841004044) (lf 7181475939) (lf 7181475939)) (lf 3473785) (lf 1144039658134208540)) (node (node (lf 1532085) (lf 8265105231896812109908) (lf 1532085) (lf 1532085)) (node (lf 15973834978) (lf 999903577189629978) (lf 15973834978) (lf 15973834978)) (lf 125356405981236) (lf 8855446054063609479208))) (node (node (node (lf 14228553877) (lf 8043744285419708792884) (lf 14228553877) (lf 14228553877)) (node (lf 53331750395977) (lf 6124994647185017716744) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 8781541988576371720240) (lf 3318163) (lf 3318163)) (lf 126458870415456)) (node (node (lf 1368103) (lf 1035930175722225722) (lf 1368103) (lf 1368103)) (node (lf 16711950553) (lf 8781541966586139164680) (lf 16711950553) (lf 16711950553)) (lf 3457353) (lf 1116994970222805020)) (node (node (lf 62126769446957) (lf 1144050653250650176) (lf 62126769446957) (lf 62126769446957)) (node (lf 15369535652) (lf 720657309206052884) (lf 15369535652) (lf 15369535652)) (lf 524316) (lf 8264952085320225423400)) (node (node (lf 4362592289) (lf 8634103163766457532500) (lf 4362592289) (lf 4362592289)) (node (lf 131957436268774) (lf 855771897110446112) (lf 131957436268774) (lf 131957436268774)) (lf 136351656640566) (lf 8043600165833586163756))) (node (node (node (lf 14563942549) (lf 963870381587300406) (lf 14563942549) (lf 14563942549)) (node (lf 1744981) (lf 999873890375385096) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 8781541996272953114686) (lf 3326223) (lf 3326223)) (lf 136355548954736)) (node (node (lf 57727649128487) (lf 9150666026733141884986) (lf 57727649128487) (lf 57727649128487)) (node (lf 794653) (lf 972859988789870604) (lf 794653) (lf 794653)) (lf 3375461) (lf 117653516124188)) (node (node (lf 1482805) (lf 1080981565829988424) (lf 1482805) (lf 1482805)) (node (lf 131407143297191) (lf 747680006481952790) (lf 131407143297191) (lf 131407143297191)) (lf 102265856147496) (lf 9371783751342576058408)) (node (node (lf 125358554316997) (lf 8855419057754612645974) (lf 125358554316997) (lf 125358554316997)) (node (lf 2023651) (lf 792723701350400036) (lf 2023651) (lf 2023651)) (lf 15033172032) (lf 8486457131592242069548)))) (node (node (node (node (lf 73735) (lf 8486340042399976734772) (lf 73735) (lf 73735)) (node (lf 48933703852101) (lf 9150639026026098540640) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130775) (lf 91266445033510) (lf 16712130775) (lf 16712130775)) (lf 123158993305676)) (node (node (lf 4228128799) (lf 8412670160794827784246) (lf 4228128799) (lf 4228128799)) (node (lf 122610110881943) (lf 855758700152176648) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195179) (lf 1071965570348154950) (lf 3195179) (lf 3195179)) (lf 1144008871808172060)) (node (node (lf 58827831877675) (lf 1026937269984591936) (lf 58827831877675) (lf 58827831877675)) (node (lf 139653010940118) (lf 108856349114380) (lf 139653010940118) (lf 139653010940118)) (lf 3441009) (lf 1117010363385823260)) (node (node (lf 8120705079) (lf 8265096220299510841420) (lf 8120705079) (lf 8120705079)) (node (lf 62129454227497) (lf 855775192826560538) (lf 62129454227497) (lf 62129454227497)) (lf 131952938975276) (lf 7896161319033439420456))) (node (node (node (lf 3288473613) (lf 1035926877187407924) (lf 3288473613) (lf 3288473613)) (node (lf 1679437) (lf 720650709317550088) (lf 1679437) (lf 1679437)) (node (lf 1720444884563640382) (lf 999917870841004074) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 126458199326806)) (node (node (lf 1351717) (lf 8634085132875273601078) (lf 1351717) (lf 1351717)) (node (lf 66526963769429) (lf 855758702970912776) (lf 66526963769429) (lf 66526963769429)) (lf 3391803) (lf 1008906378532012060)) (node (node (lf 3288719399) (lf 1035951066443415616) (lf 3288719399) (lf 3288719399)) (node (lf 15772475619) (lf 7969669061156398088212) (lf 15772475619) (lf 15772475619)) (lf 3219847) (lf 1144040757645852700)) (node (node (lf 35738356244535) (lf 9150548947436481200212) (lf 35738356244535) (lf 35738356244535)) (node (lf 1957999) (lf 1071965570347876378) (lf 1957999) (lf 1957999)) (lf 136351522422836) (lf 9371981909726180720680))) (node (node (node (lf 10256777044238822162438) (lf 9150593965840568942644) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 132506252353741) (lf 675614715862499336) (lf 132506252353741) (lf 132506252353741)) (node (lf 3227913) (lf 972874283515314224) (lf 3227913) (lf 3227913)) (lf 126459138850916)) (node (node (lf 88859811120685952419553286) (lf 8043735281518988918842) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 52232909840411) (lf 936823496263729160) (lf 52232909840411) (lf 52232909840411)) (lf 3260747) (lf 116553870213148)) (node (node (lf 91882494582086001678942224) (lf 963886874261880904) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 57731273252903) (lf 747678908983590932) (lf 57731273252903) (lf 57731273252903)) (lf 14362001436) (lf 9371756729744811786280)) (node (node (lf 5033746499) (lf 8634112170965712289876) (lf 5033746499) (lf 5033746499)) (node (lf 1974385) (lf 7969885240535582031904) (lf 1974385) (lf 1974385)) (lf 119859250413626) (lf 7822257251347178405932))) (node (node (node (lf 118757994446996) (lf 1053942375476887606) (lf 118757994446996) (lf 118757994446996)) (node (lf 119311307530437) (lf 7674566185375712411656) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227927) (lf 8781623061066245931070) (lf 3227927) (lf 3227927)) (lf 810740295393411100)) (node (node (lf 2751766537) (lf 117653516124224) (lf 2751766537) (lf 2751766537)) (node (lf 1826911) (lf 4966268940) (lf 1826911) (lf 1826911)) (lf 3539301) (lf 136347495497756)) (node (node (lf 1499191) (lf 1117012562409111624) (lf 1499191) (lf 1499191)) (node (lf 1071983720075411622) (lf 7010555464011580047382) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 117659019165736) (lf 981877083783823400)) (node (node (lf 98531217821735768159698950) (lf 9150593984532266614870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859763) (lf 972867686445547556) (lf 1859763) (lf 1859763)) (lf 16107044928) (lf 9150593961442522431532)))) (node (node (node (node (lf 1122313) (lf 963869282075672628) (lf 1122313) (lf 1122313)) (node (lf 48933166948361) (lf 9150621013826612281444) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114783927) (lf 999890383721447462) (lf 17114783927) (lf 17114783927)) (lf 136353133035596)) (node (node (lf 6375596059) (lf 9150539923744552026166) (lf 6375596059) (lf 6375596059)) (node (lf 9076798002144061571222) (lf 1071931485487185928) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522861) (lf 972891875701358672) (lf 3522861) (lf 3522861)) (lf 918833285130780700)) (node (node (lf 10994736881380318609451) (lf 1117009263874179136) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 123710025179297) (lf 855780690384781324) (lf 123710025179297) (lf 123710025179297)) (lf 3359091) (lf 1080983764853276700)) (node (node (lf 8120606761) (lf 8486484170782192386124) (lf 8120606761) (lf 8120606761)) (node (lf 66528037642281) (lf 118753161723930) (lf 66528037642281) (lf 66528037642281)) (lf 102266661453876) (lf 8855392010868080934952))) (node (node (node (lf 3288604689) (lf 7822338320538517733428) (lf 3288604689) (lf 3288604689)) (node (lf 1704141) (lf 999873890375270408) (lf 1704141) (lf 1704141)) (node (lf 140203773386943) (lf 7305766433879904206896) (lf 140203773386943) (lf 140203773386943)) (lf 123159932829786)) (node (node (lf 88253503491431971867082756) (lf 9371972910223507357750) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 136903762043093) (lf 7969876220142187741192) (lf 136903762043093) (lf 136903762043093)) (lf 3522881) (lf 1080963973643681820)) (node (node (lf 4228243499) (lf 1053967664244621376) (lf 4228243499) (lf 4228243499)) (node (lf 1603338648727339076) (lf 855765297221812244) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3408255) (lf 6715389554328785485864)) (node (node (lf 69823216705591) (lf 8486484175180238897236) (lf 69823216705591) (lf 69823216705591)) (node (lf 69826438324327) (lf 118754235842586) (lf 69826438324327) (lf 69826438324327)) (lf 12214403126) (lf 9372026945722454507560))) (node (node (node (lf 14362787991) (lf 837769590544482358) (lf 14362787991) (lf 14362787991)) (node (lf 16107962577) (lf 738665108095582216) (lf 16107962577) (lf 16107962577)) (node (lf 3244301) (lf 7674728344649111994430) (lf 3244301) (lf 3244301)) (lf 139653278580836)) (node (node (lf 15436415143) (lf 9150539925943575281722) (lf 15436415143) (lf 15436415143)) (node (lf 1794258) (lf 747678904554258444) (lf 1794258) (lf 1794258)) (lf 3424599) (lf 125351036977180)) (node (node (lf 16107577516) (lf 1053958868151468104) (lf 16107577516) (lf 16107577516)) (node (lf 108203214755541699262988326) (lf 8191327227616722354196) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 15435874332) (lf 7896026211044618059816)) (node (node (lf 55531042054213) (lf 8855491114249139077204) (lf 55531042054213) (lf 55531042054213)) (node (lf 132507191877809) (lf 7010510435711887654948) (lf 132507191877809) (lf 132507191877809)) (lf 131953878499386) (lf 1116987273641459756))) (node (node (node (lf 50031738724379) (lf 954863182198407222) (lf 50031738724379) (lf 50031738724379)) (node (lf 117112082825364) (lf 747672307753074696) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195163) (lf 7674737355146901635140) (lf 3195163) (lf 3195163)) (lf 918826688060915740)) (node (node (lf 57727649128457) (lf 126450682888256) (lf 57727649128457) (lf 57727649128457)) (node (lf 69825364451415) (lf 87963749056524) (lf 69825364451415) (lf 69825364451415)) (lf 3457383) (lf 1080976068271767580)) (node (node (lf 34638307581975) (lf 1144037459110920264) (lf 34638307581975) (lf 34638307581975)) (node (lf 62129454243941) (lf 7969849206241004863510) (lf 62129454243941) (lf 62129454243941)) (lf 128654135607336) (lf 1080956277062369320)) (node (node (lf 15436792007) (lf 9372062999808240975958) (lf 15436792007) (lf 15436792007)) (node (lf 8523817079) (lf 891803990382428198) (lf 8523817079) (lf 8523817079)) (lf 14227767368) (lf 819754092523339828))))) (node (node (node (node (node (lf 286739) (lf 8043600170231632674868) (lf 286739) (lf 286739)) (node (lf 40136939708425) (lf 9150593986731289870426) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800663) (lf 8781442903887011250214) (lf 8523800663) (lf 8523800663)) (lf 15435874376)) (node (node (lf 18143888236557) (lf 7822338321638029361206) (lf 18143888236557) (lf 18143888236557)) (node (lf 48934106488855) (lf 747672309900558344) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 972885278631592004) (lf 3277089) (lf 3277089)) (lf 1116985074618007580)) (node (node (lf 97318121808009) (lf 981896874993221696) (lf 97318121808009) (lf 97318121808009)) (node (lf 123710025195735) (lf 882795691481792524) (lf 123710025195735) (lf 123710025195735)) (lf 3441003) (lf 1008922871206674460)) (node (node (lf 1107989974220161174) (lf 1080990361923141704) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 62129454243913) (lf 999881587628425238) (lf 62129454243913) (lf 62129454243913)) (lf 100067101294636) (lf 1035920280117641256))) (node (node (node (lf 42334217805837) (lf 1053941275965259828) (lf 42334217805837) (lf 42334217805837)) (node (lf 57730333745161) (lf 9372063008604333998182) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121032793) (lf 1071953475719790634) (lf 8121032793) (lf 8121032793)) (lf 126458065109076)) (node (node (lf 53330676293661) (lf 9150548930943806783542) (lf 53330676293661) (lf 53330676293661)) (node (lf 53332287348821) (lf 7674638242969750470664) (lf 53332287348821) (lf 53332287348821)) (lf 3309873) (lf 837769590141796380)) (node (node (lf 24741897609229) (lf 1053959967663112256) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709555343520) (lf 972881979022753804) (lf 123709555343520) (lf 123709555343520)) (lf 3408249) (lf 1117015860944044060)) (node (node (lf 1414164371814629402) (lf 9150621000632472748108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61030076604459) (lf 1071953475719790618) (lf 61030076604459) (lf 61030076604459)) (lf 117659824472116) (lf 9150548923247225389096))) (node (node (node (lf 46732801187861) (lf 8043735278220454035508) (lf 46732801187861) (lf 46732801187861)) (node (lf 6375989319) (lf 6493920521460625080328) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 7305793455477668479024) (lf 3195139) (lf 3195139)) (lf 136354072559706)) (node (node (lf 125355869667493) (lf 9372062982216054931510) (lf 125355869667493) (lf 125355869667493)) (node (lf 136904298930389) (lf 7969885227341442498568) (lf 136904298930389) (lf 136904298930389)) (lf 3227975) (lf 981886979388424220)) (node (node (lf 35737416622125) (lf 1117021358502264896) (lf 35737416622125) (lf 35737416622125)) (node (lf 15369781444) (lf 6125039689778361270292) (lf 15369781444) (lf 15369781444)) (lf 11274616860) (lf 810740296735686696)) (node (node (lf 17047216314) (lf 8855446078252865290324) (lf 17047216314) (lf 17047216314)) (node (lf 140203907735783) (lf 891800691847544864) (lf 140203907735783) (lf 140203907735783)) (lf 126456051843126) (lf 6863008545114027376684))) (node (node (node (lf 14563942551) (lf 100060390490166) (lf 14563942551) (lf 14563942551)) (node (lf 14698586323) (lf 891787497707880456) (lf 14698586323) (lf 14698586323)) (node (lf 3244303) (lf 7969885257028256448574) (lf 3244303) (lf 3244303)) (lf 131957099724906)) (node (node (lf 2751782949) (lf 9371972912422530613306) (lf 2751782949) (lf 2751782949)) (node (lf 745501) (lf 81370839941132) (lf 745501) (lf 745501)) (lf 3318163) (lf 139646432968732)) (node (node (lf 12282405043) (lf 1008923970718318664) (lf 12282405043) (lf 12282405043)) (node (lf 127008828350631) (lf 999881586956779542) (lf 127008828350631) (lf 127008828350631)) (lf 94569274638376) (lf 9371765736944066543656)) (node (node (lf 14228750533) (lf 8265123247394833252438) (lf 14228750533) (lf 14228750533)) (node (lf 974899) (lf 90166933143588) (lf 974899) (lf 974899)) (lf 14227767360) (lf 8043735273822407524396)))) (node (node (node (node (lf 1409392645) (lf 9150404814656219037748) (lf 1409392645) (lf 1409392645)) (node (lf 57730333745223) (lf 9150612004428334268512) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986667575) (lf 855775195645329446) (lf 7986667575) (lf 7986667575)) (lf 17046683720)) (node (node (lf 18143888187405) (lf 7896161326730020814902) (lf 18143888187405) (lf 18143888187405)) (node (lf 103367511405016791359471638) (lf 747672311913824264) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3260711) (lf 936857581124190278) (lf 3260711) (lf 3260711)) (lf 954857684640038940)) (node (node (lf 96768365985928) (lf 963886874261880896) (lf 96768365985928) (lf 96768365985928)) (node (lf 123160269373654) (lf 972868784883023884) (lf 123160269373654) (lf 123160269373654)) (lf 3285391) (lf 1117009263874179100)) (node (node (lf 3691421737) (lf 1144042956669141064) (lf 3691421737) (lf 3691421737)) (node (lf 57731273269289) (lf 87965896540186) (lf 57731273269289) (lf 57731273269289)) (lf 117659287601196) (lf 8265060171711282511912))) (node (node (node (lf 9961593105864873607174) (lf 963869282075738164) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58829979639883) (lf 666607512983797768) (lf 58829979639883) (lf 58829979639883)) (node (lf 2040024) (lf 1071961172301299754) (lf 2040024) (lf 2040024)) (lf 119861129461846)) (node (node (lf 2617548835) (lf 8634058111277509328950) (lf 2617548835) (lf 2617548835)) (node (lf 66526963769431) (lf 7231979435594699227144) (lf 66526963769431) (lf 66526963769431)) (lf 3211577) (lf 954863182198259740)) (node (node (lf 11879686309) (lf 1053962166686400576) (lf 11879686309) (lf 11879686309)) (node (lf 7181492323) (lf 118754235842572) (lf 7181492323) (lf 7181492323)) (lf 3506553) (lf 1053968763756265500)) (node (node (lf 1532077) (lf 8412679184486756958292) (lf 1532077) (lf 1532077)) (node (lf 15973834978) (lf 104460584468506) (lf 15973834978) (lf 15973834978)) (lf 126455917625396) (lf 9150593959243499175976))) (node (node (node (lf 1237015) (lf 8486466143189543338036) (lf 1237015) (lf 1237015)) (node (lf 62127843418185) (lf 675614713715015688) (lf 62127843418185) (lf 62127843418185)) (node (lf 3482023) (lf 972874282441457712) (lf 3482023) (lf 3482023)) (lf 131956428636256)) (node (node (lf 56628540153895) (lf 1053944574500143162) (lf 56628540153895) (lf 56628540153895)) (node (lf 1117015867454570708) (lf 936823494653067272) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490121) (lf 1144016568389681180)) (node (node (lf 62125695672337) (lf 954875276826345544) (lf 62125695672337) (lf 62125695672337)) (node (lf 1892455) (lf 7969714097152671875092) (lf 1892455) (lf 1892455)) (lf 589852) (lf 8486313014205142695976)) (node (node (lf 4362477601) (lf 8855464092651374805076) (lf 4362477601) (lf 4362477601)) (node (lf 139654084813034) (lf 7305793446681575456800) (lf 139654084813034) (lf 139654084813034)) (lf 139650191573046) (lf 9150404810258172526636))) (node (node (node (lf 14563844233) (lf 981884780365217846) (lf 14563844233) (lf 14563844233)) (node (lf 5704933445) (lf 6125039683181291503624) (lf 5704933445) (lf 5704933445)) (node (lf 3227925) (lf 936853183077679166) (lf 3227925) (lf 3227925)) (lf 139654083887216)) (node (node (lf 2751782921) (lf 9372062984415078187066) (lf 2751782921) (lf 2751782921)) (node (lf 696397) (lf 91262015455244) (lf 696397) (lf 696397)) (lf 3391845) (lf 119852807815196)) (node (node (lf 1387137825643986964) (lf 1117010363385823304) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135805189808295) (lf 747680008495218710) (lf 135805189808295) (lf 135805189808295)) (lf 11274813480) (lf 92363809095720)) (node (node (lf 56630687899719) (lf 9150566962934502342742) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 8781442902787499622436) (lf 2023635) (lf 2023635)) (lf 15301640256) (lf 9150539918246993887276)))) (node (node (node (node (lf 188423) (lf 98960878862388) (lf 188423) (lf 188423)) (node (lf 57729796874309) (lf 9150666047623862812768) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712130743) (lf 1071947978161864742) (lf 16712130743) (lf 16712130743)) (lf 125358016593996)) (node (node (lf 6375612447) (lf 8486457137089800208438) (lf 6375612447) (lf 6375612447)) (node (lf 122609976631447) (lf 891787497708011528) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244331) (lf 118754235842634) (lf 3244331) (lf 3244331)) (lf 819754091852234780)) (node (node (lf 58827831894059) (lf 1035944469373550656) (lf 58827831894059) (lf 58827831894059)) (node (lf 139652943790294) (lf 4966400012) (lf 139652943790294) (lf 139652943790294)) (lf 3457393) (lf 1008926169741606940)) (node (node (lf 8120623145) (lf 8486457149184428113996) (lf 8120623145) (lf 8120623145)) (node (lf 66527500738633) (lf 972868784883023898) (lf 66527500738633) (lf 66527500738633)) (lf 136350985551916) (lf 8043735271623384268840))) (node (node (node (lf 5435957261) (lf 1080962874132201524) (lf 5435957261) (lf 5435957261)) (node (lf 42336231399437) (lf 747672307484426248) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563509310) (lf 118754235842602) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 128657222615126)) (node (node (lf 55528357437477) (lf 9150593966940080570422) (lf 55528357437477) (lf 55528357437477)) (node (lf 66526426865737) (lf 8781505937789120135176) (lf 66526426865737) (lf 66526426865737)) (lf 3473723) (lf 1026920777309929500)) (node (node (lf 4228259887) (lf 1053965465221333056) (lf 4228259887) (lf 4228259887)) (node (lf 128658297356515) (lf 675621314945531924) (lf 128658297356515) (lf 128658297356515)) (lf 3416479) (lf 1080992560946429980)) (node (node (lf 69823350956091) (lf 9371909876321398472788) (lf 69823350956091) (lf 69823350956091)) (node (lf 62129856929895) (lf 118753161986074) (lf 62129856929895) (lf 62129856929895)) (lf 139650057355316) (lf 9150638995239772962856))) (node (node (node (lf 10256777044239291965446) (lf 8634112153373526245428) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 131956429430988) (lf 7969669054559328321544) (lf 131956429430988) (lf 131956429430988)) (node (lf 3293449) (lf 999895881279586352) (lf 3293449) (lf 3293449)) (lf 128658162139236)) (node (node (lf 88859811120685952352403462) (lf 8412670162993851039802) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14899962066) (lf 8191327221019652587528) (lf 14899962066) (lf 14899962066)) (lf 3342667) (lf 117653516058652)) (node (node (lf 91882494649641645491159056) (lf 981901273039798344) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 61029808136231) (lf 792714905257377812) (lf 61029808136231) (lf 61029808136231)) (lf 14630469660) (lf 819747495453573160)) (node (node (lf 1613893) (lf 8855473099850629562452) (lf 1613893) (lf 1613893)) (node (lf 1657386792662138960) (lf 972865486348435488) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 125356808634426) (lf 9371783753541599313964))) (node (node (node (lf 118757323341960) (lf 1080963973643763766) (lf 118757323341960) (lf 118757323341960)) (node (lf 119311307415701) (lf 6125057697579801018376) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277079) (lf 999903577860980798) (lf 3277079) (lf 3277079)) (lf 819747494782369820)) (node (node (lf 7046766629) (lf 119852807815232) (lf 7046766629) (lf 7046766629)) (node (lf 53332690034775) (lf 118753161592844) (lf 53332690034775) (lf 53332690034775)) (lf 3359079) (lf 954875276826345500)) (node (node (lf 4228309031) (lf 1144034160575987784) (lf 4228309031) (lf 4228309031)) (node (lf 1108012517094375590) (lf 7969786155846221561878) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 119858042454056) (lf 1008898681950699560)) (node (node (lf 1753287) (lf 9371981935014948159574) (lf 1753287) (lf 1753287)) (node (lf 1728691) (lf 999889284209819684) (lf 1728691) (lf 1728691)) (lf 16643981376) (lf 9150611975841031946284)))) (node (node (node (node (lf 9740061023700435124228) (lf 981883680853590068) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57729259970569) (lf 9371981942711529554020) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781975) (lf 855780690384781354) (lf 16577781975) (lf 16577781975)) (lf 117661971955796)) (node (node (lf 4228112407) (lf 9371900852629469298742) (lf 4228112407) (lf 4228112407)) (node (lf 9076770979996205891734) (lf 7010555456314998652936) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178801) (lf 999917871512141912) (lf 3178801) (lf 3178801)) (lf 954862082686615580)) (node (node (lf 10994736881380318601250) (lf 1144030862041055296) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 123710025113761) (lf 972874282441244684) (lf 123710025113761) (lf 123710025113761)) (lf 3391859) (lf 1117012562409111580)) (node (node (lf 8120705065) (lf 8855419052257054507084) (lf 8120705065) (lf 8120705065)) (node (lf 62129453998121) (lf 130849266024474) (lf 62129453998121) (lf 62129453998121)) (lf 12080119860) (lf 9150539916047970631720))) (node (node (node (lf 1543675923) (lf 8043699249423435006004) (lf 1543675923) (lf 1543675923)) (node (lf 1679556) (lf 5534689829625983565832) (lf 1679556) (lf 1679556)) (node (lf 140204243271902) (lf 855780691190202416) (lf 140204243271902) (lf 140204243271902)) (lf 125358956118106)) (node (node (lf 99517413531813) (lf 9150620988537844842550) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564384981) (lf 8191237149027105013768) (lf 14564384981) (lf 14564384981)) (lf 3547567) (lf 1116992771199516700)) (node (node (lf 7449468971) (lf 1144039658134208576) (lf 7449468971) (lf 7449468971)) (node (lf 1603338648727339044) (lf 81368826724372) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3441023) (lf 9150359772062875484200)) (node (node (lf 69823216705583) (lf 8855419056655101018196) (lf 69823216705583) (lf 69823216705583)) (node (lf 69826438324303) (lf 122052770775066) (lf 69826438324303) (lf 69826438324303)) (lf 117659958689846) (lf 9372062974519473537064))) (node (node (node (lf 10805764245) (lf 7822257256844736544822) (lf 10805764245) (lf 10805764245)) (node (lf 1728595) (lf 747672307484540936) (lf 1728595) (lf 1728595)) (node (lf 3260685) (lf 7969876249829001691198) (lf 3260685) (lf 3260685)) (lf 128658296356966)) (node (node (lf 126456052383911) (lf 9371900854828492554298) (lf 126456052383911) (lf 126456052383911)) (node (lf 14899962066) (lf 81366679191564) (lf 14899962066) (lf 14899962066)) (lf 3490135) (lf 126450682822684)) (node (node (lf 16107577512) (lf 1080980466318344264) (lf 16107577512) (lf 16107577512)) (node (lf 108203214782563847118569510) (lf 972858890352525332) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 15704342556) (lf 8043600163634562908200)) (node (node (lf 55531042086981) (lf 9150639019429028773972) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175186128) (lf 8191102056431446442020) (lf 16175186128) (lf 16175186128)) (lf 136351925076026) (lf 1144008871808335916))) (node (node (node (lf 10404224882845128286226) (lf 981884780365283382) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 118761551593620) (lf 6494001586253917896712) (lf 118761551593620) (lf 118761551593620)) (node (lf 3277083) (lf 7969885260326791331908) (lf 3277083) (lf 3277083)) (lf 954855485616750620)) (node (node (lf 7046766601) (lf 131948912115776) (lf 7046766601) (lf 7046766601)) (node (lf 69825364451407) (lf 855771894291628044) (lf 69825364451407) (lf 69825364451407)) (lf 3539303) (lf 1117004865827602460)) (node (node (lf 93696104730988573316399126) (lf 1035953265466703944) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66527500755045) (lf 8191210135125922136086) (lf 66527500755045) (lf 66527500755045)) (lf 131952670539816) (lf 1116985074618204200)) (node (node (lf 15436792007) (lf 8412724223781565628506) (lf 15436792007) (lf 15436792007)) (node (lf 8121147495) (lf 1071947978161602598) (lf 8121147495) (lf 8121147495)) (lf 14362001480) (lf 819754093060210740))))))
set_option maxRecDepth 524288 in
private def p17090 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d2608a8ade96770c2416d4adf96762b7c043808b16912b7e59d8adf010a2bf25b0c395067d2cce13382dc95d72e2c0be8b3316c2023c5754d1f8ac60b9c3234d1b84ca0afc13d4d19801a007a5c5cb891672023c57744b780ba346468d8b8b05ce347a0d4c11503520eac27e84b69a430e4c3064d1f9a1e158a68dc53700b92e2e687864696772bc45c5808f16752e365c685cf036e16ea5c6c1b516b306f42fc4b0184822c025a5c2c316792bce134830d05bd2b865708af295ff2d640458b2695c32b845a5808b15fd2bce5798b8c9a33017429b8d191a360b9c2a54d1b85ce346a68ec25d0479346e0ca854c9a3317040ca85ea9a2f17342fb8d15831a16d2689c18d0b392cf6185832295e72cf40478af295c302140438ae09a23022c5814d0f882a0b142164d0d80b609940fc829e9a17010c2484d09880a10d2555cd09155603bc6024d0981f603a407c8a8e9a0f0e5c1c8898693030e141c5837f130112ce25985249a0b0f64227852c88c3049401484610235124600b84909a0710841fc44958266054c24a811a99cf024c67380569a0304541dc8c2e99ff0b342174cfd86560cfa67dc3bb086933e61ad8cf789ce13b267ac417085533ce13482d899e30ee421a4cef84ce09e2676c3ef085933ae1f6834899c709541f14cdf882a10b266ec26704f53366133827c99a3099c0f1827c9987030c0b94cc182ce2db2605c3f303ce0d1a5d6c26504f52dee0b3817296db108c02d818696cf108c02d82bf05392d8e0528324969b0ccc1a445358a52141a26bc53509ae05ec60540a3814602645a640a381462d8c0508bac8147027c04d80a316cd2d3604e809b16fd2c060ea821308a707cc2298020959f0cd41d6453b87ba0f3229ac4d716f514ae19a83ce860f09a418382d6823f04ec05981a302fa047a1b4c36306d20fe2291c30b0641148609e8cdc8317099413c411f8316047a28cc41b0616110a28bc3dd159d143e1e283b08a130f441e78503866a0eca237c3330765117618f80ac809300a4024846f08b9140619a8376891f123c28b44b182c6069214cc29903ed0a4e14981f6892f0a2402c418b8316125a247c48f0962068226fc51708ee2c021f5c4df07d511c600f8471160113ee20d830b087d062e24685168307060c1f8818a888b00642224157826a055a002c01b000900e6049803889e3088c6604021802a008200fc015003d034600c80d083e7006c0f941f1803607c20fac01b03e9035e00c80d681a7006406940d58032035202cc01700b1014e00b805280ab005c02a4057802e015a275c52b09f5137629584dc897f14ac278446f8a4611ba25ec4bf097912e625f84b8893b12fc24e44df89d6137a267c4eb099d13f628c850889ef146427e44cd8a321332279c51909e513a629d850289cf14ec27b44bb89761402272c4bb09d1122627384888983143c27244b18a1e12c2243c50f090d111e29a8446889714d426043eb8a420faa005c44b0015111e223800a8a2f006428b4b018086005c66f4ae3882a3342250c4a1010e021457144a19602022c5a6449589421252353c313062a14de13482dc89af05dc0bc8b6c88d312ec26b402f88d200ba261c6a703721b0a229c4c308a5055e00a8156888b111401745178276145a28fc4c509a314d42684491805e338c0294467876e263a015c00d0055055e07581571986145a22ac02f08ce1154010446d88da00ba22bc5370a3e0faa028c455094500e601c80eb026a005402884e709220344003800319b1014600a845708f20142222c44501a9336e005802f19b6111a24cc4e70931132e25d84ca88cb11940174cdd834600bc66e807e99d3115422e4ce18346046a65fc53d096b14dc25a44618932139c23045298a5614a2235c46b005d150e26f84eb0a85136629b84d88a7303640c2451d880e0bec21b44b38a7614e4665448d8a46123222ac52308a9127e29d84b288b714d422d4155893e0552263cca909d9122e1f5851d09d9113629a8494888b3384246400589161244222844d08a61324002802088eb148c2634463808632fa224c017007603e4017846308ce1114224845308ea014600f800100a1128629a84a099cf338c0174cbf997e00ba672c52308e9338e23a8ce18a46119a65fc469197e0142253c44d094d001600281f288ff143c23f4cdf81320142299c533091511f629a847c898714cc2614cdd88fa336e29a846488ef11dc287848e99b3014400f847188e214cc229451d8a7614722a4c0870a91335e22684908a0b14dc28245178166034224fc02f093e14cc231444f889e145a66ac3fd086a32ae655842899a7092c11c44ab878e1102228c4510955334615e842c999f016c0c44ccd87fe0e2c2144ccb87fa10da254c53709510a2e20581ef05153326209842a89b714ec26d4cc788660f5c29c853b0a2133166628ad304162b1a662ccc115aa083c5624cc3891614cc24f4cc1844208245654cbf8a1e11da65ec3ed07e60a7265dc411085932e618f825c996f104c21642a1820e008a14dc2a107de0a6a65ac0c3069932ce14e829b083e07e2658c31f062532be29384ef8a6e13ba656c3f707de03640c44cab8a4a32a629d8538994f0b3421643db829a0f6a63cc165036a0692634cc7918d20d5c6064763832a067c3b14ca5829a04aa651c24f04a62682114c1ef0451) (ReplayFast.packedGroup 6 0x26b44e482b112b1369e15582b712cd27d64bd82a913e936964da82ad12c123061fe840307fe23026d1c32f076e0eaa3a9c75310511d563aa882a99330be41de822d1931368612983da8ecb1d940cc887888c7005c2314cc787fa0eec1c28cc69b3f108406c833106e5367617d89209b370cc40fc4d11927206440cd887093bb07dc1bb44f38656331427684f31952139c29689dd17d20a146b549e985f227a21f4c02300f105be1f4816e9273344449c4d9985fa0be44fa4d759aea24c2393cd37140e0b9c393474b833e1d2a408c81110551a8e6cc86a305ce21426ccc2e105da1a8236dccaf0851088636c82e10db5086e110821b041e31f24f8c2fd13e1365e49c82ed0dc926864d086ff05d61c9a4d0c2f305da2682484cd9712120bcc36d4d9785d60bb436948419b2e210417986a29b2f0bac176869c937326f417289968e0f0fc41bb47058e0a0b8417387068e0b26e417687049b2b05a40d54d9385e20b8c17487168df7036437d4755833e1d526c8c2e90d69363e0cd86be86b314b427b835890930bb44244d8d82d210840c44d8b85d21b6a6c4c2e90d45361e1348d858846016c14e4d8383361f226c0c421085535fe1cb8d48907b0bcc41e4d7d85de1b4a6bdc2ef0d392d5e0ca8822932b0fc421546fb88422d5a37bc6fb132a1bdc1758706932b0bb417989948df70bbc17482f10df535e638782f3133135c648282f30da9200e401884b1af22472401cd71100535161968d4511e535de0cd8d769a23063445b4b5186fe352a33ac19b0ce922360c6888c968b344434c4745832e1d123bdc19b0ef52ba65a28b51010e2ba24b5c2ab056e25aa6bcc18d113935de0c686be9aeb063445847538ea6064c4074d5d9aba251a4f4c2fb13d112fe28384bf1a8d1d260cf87489ae7066c0ce87809ae3066c0c8886a9aab066c6aa486f832221ba21ac409037210d2401c81b032a200a405c80b104535966b288209adf06544034d6d88320dea6b5c3851a9535a61cd84289acf0eec1c28cd49acb06544044d638662358a4eec405077610ca4eac9d513b9358e209837093ab0eec4ea4d61833206343b34d5f87720ef44c3498387720ef44eb4955855e0ae44aa44f1930613c24f9c2fd13e52dfe17e8b7e9abb06640cd87b68ceb067c33a4d5b876e276a4c6c1ef06b11e1e3c3898c9ab30ee466a4cf9833633e22a0c6dd032a1ada27ec4fd0a8210d2405c1951015355e1dd8d0899cf005c673477b833a1dea6aac19110e534460ca869692df0acc15a82a712dd14a6294842899f3064443a4811832a20423ffc7ff032a20e2000c1370001148604d852099970df467c4be9880a332a582cbe91609296e15f8a5a82af00ec0ab4bcf87ea06aa4c2c24b130928be1098a2e844f2f3c1134d0786fe341a662c37d19f900ae018802a96c307a413c400386ae000a5abc16903092cf605c8b6095ff0e0c05b8cfc81a30fd41bb400587ee0622001c003000902be05780e701a129ce0598b3c8df30b8c17882ef0df128d657f8baa943b29cc6888b909317102c2008407144d26261c98387073628724c2c20d0449119e3c3846713151e1e1dd83b913090e261c48385073a1e1a1c4c78b071226224c1c983198913c64c18ad509e22b624c1cb57146926061be8393072226224bfc983130225fa6a9cd3f07b1354623b805699570ff4655843299f30cac67e83bb19f1353e021809919b51246123849094eb09ac1fc4a73811e021457b4225844a086410f8c8e844b31f41128c8094e329c453a820114e528be1058a2e9a5f0c04686c4e508f5342e0db8d0099c3045463c4ccb87760d625e8c20f04362ae2113cbd118fe089c6404bd1843a087c6494bcf840e084c1088c8696af084410682131939296e2118d0c948f2b2c1018ac09487024c0554a41979e08345e84a35946a088c1128c92946b32341138c8e945f081455d452f86620d22267c3f307da0a7a115c22b099e14ba1bcc32b06790dd61bc83ed06e9147e28f82308a5706dc66544998132342a229c453148628bc0438a4088a7114c51a808b14b5114e04780851465002605d834280070024001845289030ddc295837888c32d5c52380f316a5117e208842a87d70cc41bb428b8192034e0d880c680ff102c1f5828a800b001406940298082022c0404007883a1102000c1a3024a00a403f8001000e1182014c48108fe126422f8ce1000600a2230c13308c1016604c804300b111ae00b80a108d52cf609d80d68e271c4c18589ed19e626fa4f6c2bb175a2cf402f8d2e937f26fc17182e70e1926fe4df82f10e391c4e2008d4f13da0c2416c826713660bc43894d4f88020b9c3894d4d878e106421f4d4b87fe10a26a4c1dd1a8f0cb419e4d4583b60e5c19e4d4387fa10a26a0c2c919b934fe25f85149a7b198c1c4858089b7136c146458d85e216325fdcbfb02f62dc269dc2e70ac534e65998d3785c2191a69ac6511a670ba431544ab883212aa606c2e10ab12dfe5bf817b1819194e329863d05f61922329c2f705fa194a698c2f505b50b061608cde9a5f0994185841b053934b62378d289a570fb41d946578766195c2be85b101860d22694c1eb047d349e17982e70c252bae56f8ae103462baa692c0c102612eb615d8bac95d72bac5704be9824e048c58e4b05960a04945f44d2384aa08f25c5c32d067d)) (q (ReplayFast.packedGroup 6 0x10846ca84c50bbe160406480b914f629740d18a78872b014420c88cd19d212ac223845f0cb619b41ca85811882131606c837707ea0612223c4ab08be196c33485b50cda0e542c08393069e17dc6ab81ad0bbe006c2e684b7036a28e45598a6314a22a5412081d50086045408c81f30b2e131405f8447002229ea674c45f19d216d40d681c308be196c6ab83c706ea03646e5c581073218326abc66d072a160406c81b102ba0432674c45f0cb633a42e68d2106ea03642fb81990b0133a622f818d0bed17762ca8667022a1772466c419066a2332561c1a3156101466748cc90cb62a5c56185030cd20e9c56680511a430f1c679cd210cd9014654b8ac3074e2b3432d80510a12348c30e8cf30c1a076c55c4ce999d2355c6e4c65b1abb0e043064cf38c3a07b41168ac99666191a028c6710ca21a9c5338ac900a20bec3238cf30c71355e22f842b1a56105c1e980e3150b2b341a98a8499d3198c67a80e30b8e2a1422f81c902ee2ac264dc46f152e2b0c56683a70cd2358c32f4c8b872e100436d4c178dc61b9c6ab86de967b1a643718b3d0cf1244e48982ed0da91b6e36d8d4691ab0e5c5a346c785da0ba438446c58d8e0b9c17186c48d8f1b1c17888d48443088417682e7125900ae674802a80ab00fc02a448b89160cf260ac19b0b4d1e1615b8784898f33c42638b8a92830cd41e483ae911b0454446453982ce14e237dc1c10df523361e4837090af03041a4481583c609e2405c38710151f6e3ed8941022a233222ac00d08a91f163e28815022a215a01dc015007604cc0174c1184ca10de211805b053d0a36203828d086d2d9e13084070a3a0bec153828c969f09945b34b479afe0adc36d4aef837a05940d2423984aa08e21e1c3c3159d05060bb80d4810b023c0428aee81ab050406a424987de3572001c24900050086018802086af2ce460a8c8906ae326a59ccb3918220d4460b4b3986aa0d4c6454add96722b72280c3cf0a020f42572cae51682021c5a74b399672021c5a34dc7837a2b826e2c65b0b2e02ec2da4dc38c16181c3068cc70c1d302624384a480a7010c029405195920b54561401f803e01440a94bf182ca069a24ac0b1024612525eec6b305ca1ab219dcbdd06aa2fc419d8c5a97bb2f7419d8c089043064c0c788209033041401142d986120b62400c81910d2066c4004819832a064440c4dc180b601e269fc3c706e1116e061845a99d7030c2974cc587ee0fc414e44f387ae34fc19e446d870a13ca232c1b3019a061222dcceb0855046e6ab84c7198900b60ea824100360264236846508d2113422d8231023601f40164455802a11526dfc1310acd36f612081d503e1125e05084969b770c6c12c4db986660eba6dbc2cb197511c6018800d08e136d605680789b67058c0d34db1840e32126d5c04d00ed33de67b835c9b2733f46578d4a9997075c6d54405880a332a382cd930e09329e20b8ca69b5f07dc1ba4dab89de0d0a6ccc411194d3596164827a9a2305340e844b38966350a648c227157a36ac56c4ad7993e32441098ad69a0b066c2db4c418bee06342e64c2386622fae21080d913b92f265e48c41039e2f2a000c0350001281e6888d6493170b0c267436b86d60fe24a6c42106ed1efe6cc87bf140d231e463894c82d305a449c476593161d923a3cbeb033e1d1a5f5c817033a1dba095c11502552f9668288f585560adc47a4b1f83261f3a582cb05183e2c4c0948be296132c246118b1f024e2faa584cb09024604a458c4b09961204945f247c7837206dc3e34dad8a6e0c5416d4c4b83663352624c03f00a530661f982dc91df037449c48c791de06d4463415795ae30d4629815718311d9e0cf81950ecd2a9e5538c49040e312a6d5c205158d2aae12c83e293df2aac4f7474783361d1a274c4e9075525660da811511891d2e3a5881d033a1dca3a4c9590e92206a3f0c7e3056a1f826b9cc3718e6068c5de474b83361d2a4f7c8d1037a21e23dfc2fb13dd1d563aa8d730f7e06644a64d6f80b6060a6aec3f7030935564728c791161230646084289793072c0e68bc89aa723240de886a955706e40db886490b72aac07f80fb01e229fa3aac75510b527de1c48789130e0e344c849b180b60a8a4b5c1b71aad1d961ff89f68eaf1d0c3a942b38566320a3a9c7650ea51d0e3ab874292bb25ac4ae82b11361341647982b1121d26ae4d582b7055625924d5c9ab0562255a4fdc3fd080227ea676cced04f521666ae885887530cb41d44cf987022892406ccf9032a066c4064cf999f2209a497c195125d340e1dc8d051a85333e48d8195113526361858d4c90170edc4c640b7816e354a2a1cd5510150a362a1828c89b7136c292475f8eea06543af4ca58ee206543ad4811902206440cd887a921b216c4a6818d118d210e421890c9273108c667488d9a063292437c93910a9207e40f819b1add207e437881e908722344214d759aea214a6d4c195123112fe25f8da49b4f10a46578b8a9aa70e540a88d531715367617c8d9c89fb13f46d2c32d0755340e5c5849d09e927d60c687769393106422047fd829a0f62288c4e70a211d161988d028e871d0c0ca87448e871d0c0cf87fc935b017c659496f8eae1d963b2818d031e1dfa3abc19b033a06443ab4959833606743b8495592b225bc4aa8da492b325646d389f492b3) (ReplayFast.packedGroup 6 0x135c2d881a3022a16a41698b9a828f11bc2e48115162630a46158b9b183e2dc401a8241028e0264231429582620a542c381b11a4a166c0cc856a852b008c22d8d25031a1612143c5cf050e16640d88d251ac216da143c1b508de19ac08a8b13183e04a40a48be30b06063406185b6846704c409f85b90046116c6894131827e04c42e8413f932a06aa098c5bb026211bc2f98589022a17cc22f842b0bf2104c0de82950be104c62dd81b11a4a167c0c7856e820b17dc2e6810503261602082c10501c6040c29741058b9a04242fb80c31a2902c660383551899002e005813f0162196c6ae8663046618341c9866d026207241e38375020a0f82098c3c30b9a12ac2fb867103720a1c082810302622c142cb4287881206e4334832d06ea0a1c1da85df086a059429e84b50a0a115c5f883a905a6097c16e8646846708cc2c040d187e20342143c1ab179e1c1a119c5cd032617da058c0230162117c215842f00e20fc42098d2b00d201bc16581c90356038c1e981eb07c2041c11982870aba19942ec8dc70b8d0a1e1c0833b0b7a174c0da85e2846717142ad8aeb0bad02c622f80b083470fbc16e40b188560fbc0d182dd0161068e215842f07de0b7c2098d2b059a34741e581a2827f33d409f41a3834608cc30b837d0c3508ce119866f0c9e199c64c864484670df40f9c64b05c218fa0d1c64d05c2190209fc00b027e196c01181a30cda0df4331842101b212020d1c65b03e60f0c0d141f3801604fc01186710cd217dc0f98d950bbe06dc11981b10b2e045414380d90cc60a561e983bd185d08ce6ca85df0466040c143c1830ac601940308ae0846708cc13bc159026108ce2cb8dc5022a2f8a0f9c671038e06b42b181af0b2e371406581f305e61874691823f0ca21a9c6d681eb014e2f045a787be84632b2431541f38ac6196c0568d230c3a18340f4802703b62c1a0f8c1990b69068e6ae8662827f117c32d8dc90cc6008c06c8d2106e901460e08d94803710c40ba8a99152a2a741208181087a293c54d804301320a2416a83051a1a125a005c01b0016014409f8cf50cb504fe00d838119ea1832028ccf50cc5006e00580510192006c01b83550856198a01bc0e314fa297c01b83d307660fd40e48a810356020e0d185d10b7206e42f0403781c62a1c0ef8a9106a20ec432f401b81c610c400d803714fa2a1c0ef8a91048207541a8813f0782195432f850d0a1e11d4330839303e5006e00d803786aa00da00dc01b006f117c331401b81c6006c25b8a4c8037038c54381d5048228dc52f8a7d0862006c021809903e22a3421e8a81027a068c1188281050e2a2c13b830f05a2020c241847f08d200bc1198035006e0e9453f853b151109de18d831d151229bc01b80870a4108c61188381041e081432d863315162a0c15e81ea846318342ff82c5197507c652f8099150e0754120828905aa0c1427184e108ea13440f88231040a08d40f48a828193038c06484110836198c02e863906aa0d445268a91051210e454640c987da0fc407181c9035602e41d985c90cbe19ac2ed8355037a2a0205cc4b701c60e941e980b90192077c1aa82378b8e19940de85d883bf29f41d38a9081932a541d38ab68173038c5598a55150e2ce40be85c680170e5400580b90842072205cc23703be02e4027805101920fcc151842b0c8e18e41448ad105a629b2064c37700160e540644237872a002c16e83ef07e60ddc064c1c901b210ac6e5865a81730d3c02880b9019228c452a81df05a22ccc11b81eb14a508de0ea8241040a08dc28f81f283bf03241ca805106260c5c058841f050a077c18d81eb145e18320efc65b04ee077a142c26505760a7a064c00b072a032414b82950a6e0c4c058865b04ee2d840ef40a9810e02a213bcd2319e5077e315865b00a207b430e81df0c1a083c55e40c980ba0c5c0c08c19129902e600583950172298454c8a4f15360b5413b40b980160e5405c8277019228ec51982d5147903261ca800b00a203245348ad1048e02740e4834f02ea10840c083750a022a1c078813b088a00d401b8517154903261ca800b04ee0144064822d050a01742108181129a0cd42158668850b0a1413bc2770391111e16f864684ef10840c0894d07e60b7c2158646819301440ea824100160e541a780c904ee08c42698475091a07d40f98281040a01740ba818114e62a0a13bc1d504820d3c142805d04ee124c26581f3040a299416a8abe850b0754120834f0502111c0fa40c980a2002c1a780c905a2002c1ca834f00a207a40f58285088f132466b827703910a160ea8241069e07d40f98281041e0174210818106ea14046918653047a2b5c54683dd059603c4086858084ef05d40c08a7314be0b5454640c983aa090411884d308ea12340fa81f30502083c02e81eb02ea06045998a7315160b2c32340b9869e01445258a3114b2295416a8247013a075405c823109a6135423a847f03ea07cc0148285040a28fc52b8a53017b09dc0f540b994aa28c411a823703d2294a005ccc9001502c618982c1062d00464ac859880170e543388051003602e42da81ad0bbe03242e684b7037a294451c8ab314c62a54021817b03aa2a0406d80e5088e29ec00880b1024e002c24480bc888f2a5451c8101017e2a7c09285968193196c21084c51b9502e632d816d1882))) (q (q (ReplayFast.packedGroup 6 0x7241dc81b9188900460fc800b816233d42fb80b1002a33d43318dc90016006c0088015016233d405f8651035a177c0d885970cc6039400e833908de030c334810f022a051408c8563015a00bc1ea80a70042084c5e340bf802206b4005801b002a02c467a85df0362165c331801d017e11bc0618669021e04540a281190ac600bc69180270c3902fe00a8dc90cc502c600a8011035a006c05885df0bb2116c2eb83810ba502c600d8011002a002c00e80bf0bee02c42f840bf802a004400d800b003a04440588011002a038c00d800b003a042c0618dc8816306b40e180e308be042c06480bf027a10ac20a8d2b03460c5c1e98357016231a416a81170b21044600881ad03860054071801b01ca002c00e86630b8e06d40858111017e164c08a865f022734ac215401599920052064c0c916b216ea064c13f036a173a00ac34f002206b400d80e5001600742ef80c90b9a00540d88597038617dc0da8acf0cd20454088cb13001a00c46158b0118510056005801d0036004406481ad036212dc2e685df002a165c0e185f7036a04b4336815d029a2e8460f8c3d163a30fc5ba8113022209040ea8031001a353a096c3b507860f1c3348671022a2bbc65f8434819306b42ef80d903620dd44a6810d0216165c1da8329066a051405a8669017304ac08a84e909350046005801b0022020e2b18d3b05e208c2010c00d0746008425d8458805f0cbc0968b1509360d44274401199ea117c0418cc919ea117c0e480b9005e0074071810d021603240988159019611bc1e980b1027a04fc00885e0827f06dc0dc85b8827b2ea41aa8b94826333d422f80b9003a038c08580c9039200bc1e883b10262172c0c685b2819303242d7413181ca0df41c381310b6e1784335865d02c60cbc1db80c103521662098c3bb173e2ec45da8af9177204f40dd824100621152017c45f005e33d4041c5f9017217440e384b70b7610ac0de8413082a068c07183170bd22dfc2f5402f88be02e40e3802f010616740db8cf5096e166c2158413082a068c07183170b4e2dfc2d4408399ea117c05c81c70856104c20a8d2b0346038c1e98317019202c459c8083031a31a416a85c0819306342e3402f88be00bc2db40b999ea072409f402f88be33d40c685ce804b084c112401b8016006c67a845f039210ac1f88415034606ac07f831700ba072406d856f0ad6160c2b685770aea06d45bf401b801603fc2c0400b801611bc012802f0172006c06e80c903e233d433486630bbe04c401681b102ce165c2b18115028e02c40c1818908760f4a0a3c06100ca2b7a098c025005e02e400d8cf50b02037442d40c9805e006c06480248037009467a801a822f175408a86428163045c1a9835117f9006e00580b91a4a00bc23786690cc6165c19785f7003602c42ef811502620f841da83ab0a16127425c81470b6a12c408481cb016a04aa0a3c0c3021102c60178663001611bc33480b9004a01441e98671077a07c4058814d0cd9006e2fb800b017234942cb802f0cc611bc334801b079a19b41db814d184e2c8c556812702062fba00dc0cd001602e469285970bee11bc334802f0cc60cbc01281f10bbe04541f083b507a60eac20e85070a1613ac25c801b02060d241f9860d028e06cc21e81a513620f9c31c81ef06c1051e1198103069207340e583f5028e2f12119ca9502062c120f8c05103bf0f4c1f0401b94c22a5c549835103962a7400d83d2828f01940c34131805e198c005846f0cd20f3433683b7022f30cc1aa8bfe817304c40058025022e33d4017811902b2165c331846f0cd2040408380b9022a177c02883d30ce22ce41de81df06aa2b32098c00b004a33d41a483f305ba347a08cccf50cc619b41c3860c822f009467a85810bee056c0d881f0820b022c57d40c999ea0462017c00b004a0cc44a6802f01b2056c00580250662253406c81b11b0200b2017c02f01b2108429780c9036210ac01640c988de031467a81ad0cd216042ef8597022a03ec549403788be0f3a016c02d0b0100be06c8022805b16d40cc85f6804b002c012802d066200bc0d8885701b60fac2098d16805f056c29780c31992345a016c02500160414064815b005e070c143845b005a00da05cca9706aa29f201bc02f0386002c012810508de0f4c01b80b9193500be0058025020a00bc09f82868193045c00581b1004a041423787530856104406483d3006e326a08bc00b004a0414237885702b20fb41e681af0386110401b81470be1041608b81b10046041442b41199a7a19b208bc02301c611bc083811708b606b42e686690b2e177c25b81c3022a17dc0da8bfa822f0d24082c3ed0856345a012c025038600be0d681c9005b117c68b4025801611bc08282330a8a173433485f7052e12dc2ef8131036a298c54a8a3915662a7c5288117022a046401a824103aa0264021802d005e336c116847f004a020214bc5f7052a1732143c5f70b9a198c07182870bbe0a560d68d14850f04c40da8355150108ce0058105046633242f8845f006d08ce22f800b020a11bc66483d3006e0f840a34037801611bc1e980e3006e2a120a3c3d30cc219942e3865f077206e455b40b9801611bc05c80370cbd04c654b8ac314cd00de1aa8036820b041422f8131046612dc2378287036e0a540a3802308b62c14081818d0856) (ReplayFast.packedGroup 6 0x4a405288510802279c20188ab033a06a43d4437783362142052c643014a0ddc4f6891105e21b621bbc0a508022482052c377014a14641c240a58802100c05288a103822382052c43d014a0b0c19040a583660ed4201824b07ae146c25e83911a2202945a543918baa07040d787cc86ef0ed41f2837704960f5c2898505075604540cd8591036216a21bbc377061610f41c2c403080222841fd819b033e213429c87a286ef0c8420082c30c5d0dd611e801086cf0ffc50083ff08020d9a1b5c40107fe0dd409483c706d50dd61cd8973073610044b289ed12ae0dc617886ee86df10041ff83c906d728041b3c9eb13da26f4178871a86c70bbc4ce41298e262812091c12916422c2c0918b1a86c327ac17d8a0086bf0fbc1fb818686af07bc1af4355857608645634155826604940aa435386fa0cac279435184ca205219dc11515dd0cce1fa83ed030902e61db832f01710c4e060852e825304a4612812717d904a6094812517cd0c161ee815c860725fc683898113210b4e199834a85a30d9c1b783f882fb0d941b540d582fa354406a40d781ca008a02cc0d708ee0162162c43106050af60058ae685770aec55e820d19050aee100820715a50a8e3d081b70ed10a6645e893f036a239a14bc29710e606f44654297837206dc4304295852a1f243e981bd0fbd0a563e387d1036a1f5a118c9ef118d03d60ca88bc81db03b45f080ff14ed03b607a80f7151d03ae17482ed0cfd00862308021149203ac5aa4021804203b452241c9913e237c0da891e819308341008ac0805f085c6464015802a00ba053c19b0ad1005619883c7083200541b8402f86620f1c6a68419014e0dc2005c00b019200bc079812c8357071c6b7402f8192046401741a58b46066c2f241a3834a169208cc2d102220b942a8400b8016068c1cb80c9023200ba0d1c02f05ce156a064c0c9046104fe2e581950be90326064813f0c520b8c01740c9827e00bc005839b019104fe0d1813f0bc5068e09f800b073617d209fc00b027e08941cd819b0b6504fe07981aa817f04fc2c4402f834604b405f802f046206ae0d8815d08de06b400581ab0c3617d42b085dd0b2a009c5888427033e073c58c857f15fa030c038810e8357002c1ce839b070a06ac0e48295029a0a5c08a82991622009c2a742998ae633ac30c4297835a1764675856c852b06c42c98ceb0acd0726237857d19d6197a0d5c56f19d617c205fc1ab017e0a5468e41ab839206aa14ac2db05ea0b741f983b3047a092c14a402f805e068c026429585ba0fcc1f785370016109459d81f7079e0dc46e1838b07361982149c58503361622112c19b0b41068e59981a3022f349c2ab402f805e089408b4233833617b2112c225166604b2112c2250466186c59982ef0c5108ce5998233044a1bda143c28705560ad431842878c3e0abc311423380160e141cd823108de2cec18383cf05ba30641f7860703ee0dc2118c23100160e5c1cd86588463002c30583910c0908960e482db197208f20e4c2dd04d22ccc0058d231b5a07dc0e481bb071607c62fe82e90c0507261f983ef1a7d06ee31382e90c9906ae691863d03460ba431041a3801603cc31f83970c01045e2d481bb001502fe0d1800a805f002c01785a90aae2b7c0d580bf0c8a11bc1ce83850aee190419888570b22045c0c885c100a20f3c6cf41bb833617aa0d5c02f0222155a0d4c0d91add00be599812d005d06960cd85e6828b30641d9402f9666002c0178145034a0e44178855a834b0bc42b0402f966600bc2b0808f85e218a2017c46f1666002c1c2802f079a157432f86270b5e2b7c04783a7008e2ba2017c00b073611bc3048b3300160e6c0d2854f011e2b7c23783a7005e16842e885e7008e2ba40c883cf00a216ea017c00b073600bc2d041a580160e6c2a7833100160e6c1ce857115be002c1cd846f10ae069408a8608834b2ccc2c641a38c8a0e6c30040fd8a8e159c5a480fc828f15842ee8ade828b002c31483910c4904fe2a685f30bd617942e8813d822a009c58b8af1045a01f42ed4131943a2b92096c12d05e20bcc17686111a46188a096c55305de0ba42a88d230ab1046617282e10bf6348c301411185da0b9c6938d230c7903f62be846f0af1023e25080fd171e023c57a40fd89422cfa079c1e3047d032617185fc817f002c32283910c7d02c6058861505c2184a058c2e505d618f2017c19b0015004637c862105ca1842005c0110016194469c802e814f14bc14983e105320a846da408d87e60eca017c00b002234d2005c00b199207e2010c0f301fa2d4a008c00b00220b040fb40118022348c30e801b16660bbc315401b85ca191a00ac3c709f607da008c66d002217dc28186690036005433883cf038e0ee40d785630b2e05740a68b23011a2e9a00ac011002a140c33485f70cda01442ef802f00420044053800a805f2cec323801500a2177c00580110a0619a4336802f014f18340fb839f072613ec2c0865b06c6215a017c5f70cda165c0ae814d022a0b4c5cc401b8016004400a85030bee36542ef801b0a3207da010c59702ba053408a8c20803719a43368671079e0ee40db8b2b176202342b140158022140c00581f70b9a19b4005860d073e0e4c2c0865b1b36215c2cb85f702ba053400a8519052a070a00ac5f70cd217343368671079e)) (q (ReplayFast.packedGroup 6 0x1ac0d78523038e016c6b7805906da0f7a035c05b03f2108c00682a505360a7c185806a80b3108c02c829e80d706bc02cc1c706bd008601083e503f200841c8800d054a062c5d689ed035e016c687803300aa002c2818509038e0164035831f1ade01e606c80231b8101ae0ba81b1064e08f403581e90626057c3aa83a3036e31ec5c08ab5188604e41df80990891016601089ed035e0034152818b038e0e44005805500b208f40f4831302be2ebc0e58ba480b30c7c5c981cd175d011e6028ba516f2309409d80588043003401081b10a6e0154687804700f21c7c171870e80f3066c34f82b70d35011e023819b05ce211c15b8830808f0b9c4e0804710a5008603c80210616343c0d880551a0a19c2040cae10ac501e60198055036e00841858029001606bc0e38b5a804306bc02d800d054a06c46c2829b198a32f401081c716d9008602d817509f6002c1d9804d079a0f9c15e8cad00462d0c5248b3702be0084238405790a60b9c3524033801a0a940d781b100aa337c01940558a6e153417385ea80a707e4267404385ce1a6201ec87b032e1e0201dc6e505e22472006c537001a00ec2a6823d1a4d00ee01d82c3001a148c0d782c3038e002c6b9403b9a1e06c40d780338b3a066c2ef40298362013200fcd8f0d2d00760bc84c2801b14dc16181b10066003466f80910586016c0b5805b08ba331449c88191b5500360148033035e0b0c18c8281174600340ba805b16ca007c00e81cb039e2eac5c8845d1776028402b8bb708f6071c12184e50589007e0998b9c803b016c5b28175050206c4090801d14d600ec00f803515ed007e00f8152807703ec5de401f89461294672848700aa290c5a0806b1721007602d801d1b55003616181af00520c640e18519035e14dc5d18bab026e06c400f8cdf001a1d5c10e839501ca2eac090803b172211740328bbb16ca0bfc57b803502a6129c235403b812a00f200fc1cb03862eaa006c1af0242070c5d18af714d62eac07c8035001a04dc0e5801e80530b0c014805b0066337c29b8140805300a404f80330362028c16183190502002c0268c9f16be2e1464b82d50486088a014c0290586027c18c8281035e01e40e18cbd1b0a0ecc01d81c709f614ec1ee8cad02bd00ee6298c4f036a2dda014c2c3013e0c8c019831900f200a40058c9680530a040ea80431706027416a824301561384260847d0076295c0358b3500522bb2021c28103aa04cc65e83b30a6e06c4090809900a611cc23d844d09ca02ac02181f5045e047403e855e8087014c239847d0132010c04086210b5201340238b5c83eb126401a8b2c83ab30d45b981b5813a0b541218d2f00a502ae16a8243060100060458000807b00f40a98c09015505e60da84130dcd027e18f8033058606c404f816b809a01d20a0c1b10121027e0d88cdf0a6e016c048c80305c60872019c1b1035e00cc03cc05b096d00ce1618391063e27b4132828100f2008c57180e501222d945c88bb715ee00cc0a081f9069e05ac5cb809f038e2eaa0a0c28107ca2ecc0e2839504822eac0bc81cd19ce06fc42e409185860e444f6831f00f2008c132809116062bb40a083e5038a2c9c0bc81cd0b750506072828103f20d3c0b58b0f013e071c59340918586008c0728ae307220c7c4f6826506320a040ea81f9069e05ac0488415038e060a048c05308f2339466b848501222f0c0a081c7179505ae16880d902d5075657182c307220c7c4f6826506320a0414283e507e2071420a805308f63394265848501222f5c5e58bd5048a07546de81f5072a27bc1c58bd8882b07145be8b69072a073404386c3082706f4354436980623462059ccb1082501660598058848b09041228bd517b60da40fc441384ca32ca06ac2ed0d31027e04f80d4836b06dc0da86c088230bc46c4440f92260bc46c542999002210a14bc29705310fb60db8db287d706f428e40c988060ff445440a98f7e2832048c0910151026e10580c88003026c0004089863202220c0c18103850f9e1b683cc87cb0afc6084355884a0ff43b242bb92ca25dc17d8972844734bc624421d903e35d2054c0330151014e04c8052800b0fbc0024211843a0aec108820904062aea10ec3550446087410a8ac4844731f41118ab886ab0d5463f43c1838612aa1ccc04b1a350d761cc840f03de0cac067835c8757136c214439185922eb41328390875307ec649438f871e033c609435586aa32321d1c8590ef61d440cf8826873b0e7451283bd14510e761dc83bb14450e56408890c8727289c51683b714550d4e1dd8352872326b4191433f81ba0622186c30d1b0d05be0b28456817702ec27784a902de0cfa1c2c1d719150dde0db851c86df070c221436b822a368a1acc2b103de0d646664367940e21ba181c87105d621a20e0c7bf143102961818989014a0e5c1c58a1a814b26240528a2083532404442818d1071029619c898919f10226052808909f6100431741a7835a071a094c1671271022604480a587fa1922044c3b506de0dac1b383c7025202940d4892d011205343f981b106ed022620188ab0382238c49681b307ce0f64289851b096a12f40d381d101121c5a0d4c36f06d60d9c1e38129014a280c1da83e503520e141ec85130a0a0eac0d688e3022a06c43f9438583621fcc0a6892c83530d9c1b7836b078e) (ReplayFast.packedGroup 6 0x1274252831f016611fc137c26f05e20b8c359426f91220b9c35740b388fe002c20184290a4e12d422c86c502ca065413784290a4e0cb436d80b308ad0c7e02582c904fe12dc0f4836f00ea0c7c11e44a580ae128615884a10b7d128e2aa82e70c5d12860ca85e8893b120c2348b330933065411044978d6e0b9c4564021835a0084249c39908d1123e61b848f18350cee0ca833a891b06dc6ac4487890e243a244c26f0016351c36d84ed093e23d419d448785e21b5a242c6bb05e22262137c6e105e22462059c26f0166243a23fc30906dd116623f845886270a5c18944838a960bb42e1448180962eb223fc2f10a8102863b180a10ef90cee19d891e88fb1abc15586b088f711ec6bd869e88f70bc441e437f86fe1c3417689c686ff0ba41788724846f0f3427d410586fe08da04bc9e9012d021656e8085020a2e2222cc8d7112a27343f58ce112290d861ff845885f30d8417c89f2871b11c40ca838c88b7116c48444798e6a0bc44ed4477886a200a23ac19b10d9116e0ca844388b60bb4221447388e61c44177870088e70bc4179899a88e335c41788d7c88d71aa4178886a88d3103c0ca841f883e224c17686ae88c70bb4175867c807b1d9c01e433b8fb2232419d891888c30bcc5a2445b8d5a0bac35a44419b061f021c6c38d110e0bcc357438d85e20bbc3564389871a0bc41c440eb888203ac3cc44598802100c451439d917606541ce409983b2026222ac4550dfa0b9438e445585e60b9c4cf4025804a28bc55c82171589113634e82e50d41112617982e7111111160cd86a888870bcc445444185e20ba4341443b85e202aa21cc191032a1a6221ac2e906cd007e00f86a8884f21b40cd8804883f0bc46c8441b85620adc4d740f581ea24fa20ac2f10db9104e48a82b711f5104644182b711290f9e0c88b5687bf225417886b6877f10941cb82d487470d141d143a186622772190c41110921a7a036c06d06410e6e011807a871b1e34179867e87130bbc33e42af855e10941c48789071a261a157c3a107360e2c3d840a381460aba1d6c19b10810e8e13a83f886a30afc1a84241848223f21cec93b071623ea1c9c19b0f890e460cd884e812f025c4ff437b84ce0fe21b9c06703110abe3ca82af0f310dc64b482ab12b50a6e1b6829a869f0364193c3c71b5d0bf649982ed0db90a3638989fa84c70bf41318185031206cc027828c86330bc41718718862724f4678893e85ff0bfc43381970edd0bfe0ca819f0eb10b5630685bd032a178a162c2bb05f20bf44b342c187720af608a84fc853f012c6a0428185021baa13bc04b059209fc69181e883e30f34220405780ae1b440f882d5045e09da02bc29f197607c415e81f1053e066c2a782c10b42012c66e82ed00ad0b06117854f05ce180215ec6f5058a08bc160429f83e20b2c14f82bd05aa1b4215ec1f1057e0a7c152854f058a07c417f854f032a066c15e800b05da0b9c4b3883312e61004025826708522dec13e8527016a332a180c04b16f50bfe37882ed12f10b5617688f8858b0bb44bd42c185ce25d215ec6ab05da220215ac6ab05ce21fa13bc6d105ce23da0d4c27703510a7e16481f0850b0b24056427784ee219c0c8881680b30fcc02c42818dea0aac376427783361ffa04ec09d11fd09c617788f0817709c405d425592c20bc437a41f183e22cec121404984aa01244a7425585e20bbc374424582b60f820a0c1411715090e121895705ce1baa121c2e306e109060cd88348283050427a416b861205aa117c26705b10786197880a83a7074c0f04223840e2f4a0fac115097d07561c18378839b0ef427e41b5876e1ff20c5c3f704f9061e1db83d682f30eb40b5c3f305ad026e04d8ad51b62323a0afc07f18f5026e4c2809b1595054e36389c505e21c8a0a0c49d0255040e0818022805f0814017413b990e324c1008c9c8273157c2b083b90ac904de0a481510ff5032620080c8826704cc09b8929032e1dca09bc19503261e9a099c75d114e067c436411d90d6067c3ad40c18842059c0c340b384c62442055c0ab01661aa40cb86e48167064c0cf86be815719dc34381950cf1028e15582b50f4902860cb8876813f1eec39f814d0efd02760cd8836813325444cb81dd1345007600e81790d9d025e4f88a10812b0be417b8970812335ac29a8da281170adc15a87e28033025c0508b6a802f005c00c8b6e80930bcc17786ea808335e417882ef0dfd003e0078035024a0104045804880ff0e741c9407987e20fd41b9406b85c61c7a02cc1f706f5011e156826305ee01fa006c047001a14dc393800d0a6e2b8c382405785ce25ca023c00d0a6e06c402386a280ab0b8c36c4047801a066c29b8220801b003402a82c10a6e06c4023818d00ad011e006819500a900ce0608276801b01540d8800d0a6e0b040194039900e0b9c34b4033843a0b9c00f402188360c2c1b7400d801a0a9402c80210066016c6c2831f00e900ce010800d054a01ac02d8cad0053008c03b4021805200cc02a8091036e0084035898d00b209541a78175001a0a9429b8281035e062c02d80b303d20c4c2978023025e002c03c81c7008e2ad45e68b810072303a048c02100d6263402c8255001a0a9465b8091031607a40d883130ea90246010806b131a0034152806b196e183c31682b70ce1016600682a50042)))) (q (q (q (ReplayFast.packedGroup 6 0x6a63c782f30d0504ce1ff840112490476200832e8123015c41d401f86a2024400f86bb023a1214173829f115d0476406801f81220d4400f82bf003e02440058425039a06a4099811d05e211f405586ab0852008429684f7052904760e68133003e02440d481b111361f2c15a811d10fa35a401081ad0a4e225c42f850506d506a60e6801f03520d440488425069a02ac178811c856b223c158887c839b007c04884250661007e0d483510122007c079829f0625007e0d48091084a03cc00f82f3053106a61a881a9039a024415a82bf860e09ba0e6c09106a206a415a83df01220d440d482b508d6002c099819f057e0dc40d681cd05e211f43608677003a335401083bd0d710736048835103520ad43e5889f0eb6217c0108115036e073444b4371836206a215fcb3b04dd0ad6164829f0902012c13f81d7092e0ad40a188a105ce1ac20d4c54306a2024415f81a88663200c178801e857f109415f801e83530d440488425084e10040d4842505920cc400f43618d6a0b9c45543518122120a160c42506ce0bb400f413388021094099802106c1062e0c5817284cb09441ed4091832a02442f940d5975a0bf2048c19501aa109413283990bce10ec06a826507320dc41a882c10bce008417886e30d161b0c36f86d1022a0adc04842c181aa0b0413283991a46103a1a8c1ad04c90156178805484cb0b0406a800b04ca064434c82bf85ce0c1c40f426584ca0d4420741a9900623540d4426586fe100c21282bf04ca09e40eb837686ff109423b437786ce0f9c0d482b90db50b060ca80d505820ddc240847086ef06541bf4371801a0352193c2f305ca1b62160c195121103560ca80d481632ccc058428185020adc1588844850320bc155882c84e3109438182b1050108e64d982b112bd078e20d837081ab109406a8239070a078c0cb827106ee02aa138c40301aa08e4160838503c606b45f28021001610a429681b109ee121c13882f1064e1b421c2c385084a064440182f10d310e1611c80f306ff064440082f30d310cbe197828c864f1b8c0f086de85830c9c06a823905820d340cb837e869b030c19ec34d1a46079a193c2c1047203540f1c2c9053e012c0d8827f03c60faa17ec02305f90b060c8859e847308e4160826d882a245211cc2c107ae100c005823904da0c9a196c2f10d850c9e19681970806243c48d87710042245c1db828d11e509b6136832d064e121a11cc2c10806002c136800b01aa0b0411c426d8a4e2f942144239865a13bc19e81d7047209b2193c40304c205bc178832684db13bc136838485830f5c06a840300160b24025827b04fe097c0eb83fd02ca0b042f743fd835a17421f5c1ad017d0f5e201842507ae06441f3880311aa205a1ebc3e70322207434c80d505921094198c1a90286075c67782e7103d0bf6164805d00ed0b06196848a81ab103c06a804b06620b0216cc3f506910b0606a842505aa012c17e82d90286075c16043318442334448440d5884a064406a836684e30cc46678091122d09b613683d71a9209c21c2c38512290f5e48a82ef12150e166a2890486ff19e41bbc2f10ee10d6635482f310d10cee17686a8830f094c0c34331919204543ec4327835a1b0a189c44917b90b6636b82ed12450b0666c8220857b07bc61842958d7a1ac40f086b880a70cc40294155806a0552146c38b06b1050e1588c8a8007050c001427782ce23ba0f0c40b03c108ee173883e81171f8404582b90fd1053e6358ab5040e3182010c1b1004104fe1fb82d88223096c278402199d604440b380d9004224e4193814e8223008408882771a460e32088c46900422ccc088808f981a155a010c13f02ce036449c8021029e0a541468057057a0164047823a857b03640b3893900960a7c16484a304fe199c32c82b107090a561bf814f0df6012c0568146827f008409f423b80161c345a3873680b3273c1788728804300840a780588193108406c80c8829f108406c80f582ce03260d38184816703d44b882ab12c50166010842505aa01640d680b301ca002c250814f04760a54242823b052a03241898da903ba06542444295838a012c16485db171a28d42af423b80160324214852519520a5443188b510ea0ddc45240b3835a02ca07ac2b1056e26da059c0c9057a03d405982c10476227c46a88c48583071402582c90aca17845c68a348167002c214852d089e0b0411d804b01650b0645c87d11b4221ea059c00b093233640eb86db01650af6158863a852b065449b892707d6233a02cc42505aa0084072800b092606b424082bd05820164242814f9a86149c28283fd1ab20ee46818297052a36940a78da7029a045424a40598016350c2938481062601646d482e3060e24ba160c481035a03d41eb823b06750af624081ad056e0f5c1fe82bd0822217c3e5889910d606dc16042bd9b520ff41dc8413032a23243ec8d530579104e0ca841287af120444f8195123d0cee171830711650c4e0058d430a4a32a41fe8195062508ee00584030852149c02c80b3832a252202cc4b509de35fc19d402180ae106401080b3047601640f58b3b063f08fc008405981b2002c14f804b0592359413f805903d20ed411e824b07ae128c28a8401056214a211dc31f03d61bdc12e823a863f2ccc68e80b0816700840b380d9127100860d680210832) (ReplayFast.packedGroup 6 0x149c0a9816b0372068424386df182e12b4236832b077606fc29980af06b506e6246896b036e14ac397818b806a33520b5c4ef08f20afc239869502bf0de41ed81d719a5054e09d81550d9e1b2c089c3bb0ff902260448941004102260a981130e0a002c6a5842901120b9c171870a82a7044c005852d089e015404989bf07b6092c1ba41139676002c37b815303762d4429384ef02260de200cc33105e200620a7c20b0ffa053c3ea4155865a23220a7c7ed12d61fc209dc68905e21f5208fc1c71981024e04982f105ce1f9a089c1d7047d026600f8099020e026404b801700ea007a083c04b042904161e480a98386272204ccd1d08b5024e34782e30d2101d60b583b280e329c45208219044500fe4ec82f10e6500d617a83b502f100661718720802f00fc03a8019069a00fc00c8cff00ea348c1de81ad007e006467f82d5036201d404c8d2303ca00740e280a9020e07f410083d501ca04140b882a10206005c01a809318b6083c62f401783ca080403880691b76005c09d81b90126269439581c90fed041608280e30211026601f801919fe02a408381ad00ea007416a81c503fa0264085cd2303c9041e054803f00ea006467f8d23077a07e425b898b076504161ee83b0815300fc03a801919fe0f0c69183bc803300fc054842b07e204140b981071992042c15081de802f31dc00c8016821704140ec4107822602a200bcc6b185a2ca4621801702aa31da082c0a9199210bc0b8806f021502a603a80a9020e0412054c075035a07140b8801d023e0184037814f169a0d246d6801f1b36133c054411f82e2047c085414f80ea04166948104823f01d40828ceb1a51041603a86f6813302640a74075807e057c0408d2300e90206165842e80eb057c025823f03ae00fc0838d1b035a07140728203010205cc05a82a102060f840c5800b096e2ccc056830f07a601d41d28105023e2b843298554810307141fa83b30101080e02581d9896e02b4039418b809600fc0d681c50786020600f82310101057e01f804b020e07a4025818b04fe12dc164828500e604d61508aaa820f030c16c409981322abc1098c5a8133087c1028ab081270764104838b013100fe01f8cff043500fe16a824702be030c0b883d1043606b40fc81eb007e10bc0d6815f07a207e4061824703d6086c0b882cd007f071400e80a5006b2d6c635820118c2053c1018103020e2ca46398c0f188600d40388069063604d45e68b8118ee00fc14480930921091e0af80c302e20f4410d81ad048e0c4c1638cec86270f2c00f81c50625091e10d815f02e208560468d6482bf086c67f81ad0362057c10a824685b30b640b94215969a07ac1e883a7040f012c0b9415f87a206b40e28215003e0f2c03f823118c6057c1a583f502e6081c0fc8c6c840f081c1018ab700de31d210ac39d07a206b410a80a5074e05cc0fc83de874f0fd41d343df838a00746308c6b029e080c0378c7287a306b40d88cc90a06091e00f8246877b007c020439d8096062a1cbc06b012f025c02a429781862d3210dcd1d043509f600f8726820b0a94165810484371bdc0d681b1052e030c1cb8171073a07a41e5801f04fa0fbc215821a873b007c66489a0872f0a5c061817103d21bdc1c0c08d04f90a5e68e8296862708c40af42f9803e34d214bc2f9052e05cc1f8842d05961bda17cc3bd052e05cc169c3f507650a5e02586f6848f0f3c10dc1c50cd2165c2ef86710cda08c4680420b8416260c4ea42179396274c1dd89ce840308041e88c5b042e3192100cc6b040231ba10ac0c305a50416082829704620d0c65788c082ab091c0aa420b93ca356c4f04097832a09ba04ac433012a025c17c838106560d02086c305021908261c58397139504ee1c58397073900be017821b042a32141048c80805f04ec0178c83041631fa10ac2150406323a0afc0a502bd02a61678955062202a463841d987be07644e841b9872e0e041ef81b88393009c59241b9964a269c3fc80270e65007600e82f1037101ae03589c105ce1c3a02ac055062506e60e48d53036e06e442f410b81c6042a0ecc1d903ba26921efc1db03ba26621ebc597022a177a04dcca3013502060568080824b30b462181251651041614b8105046108061008c6087a3082c1028c5c86470c5c19143bd803e268217bcd2b03110aee4f182f10e7507061e883b0823f31dc5c38c1d177e047c61c40a98f7e070405482f713f903be50b82e913c5021622980ef0109094664b82bb186d093e3d582e70d0d0936648822717a20dfa000cc55177a30dc6398b5f00022cba106c219041a311a08cc119049a094c3c841198f5a093c3c7409b9322254c128897a8063026c08c4003806203bc00143af95b603bc60e43a787a20eba1c2c6090bf6174c2c5854f027a180207cc0f901d203bc55440f9951603e460042c58e720bc44ef42bb874e328204ac2c5057602544be435195420804551409b88ce0d42012c02501350dfe1138a4686ef1e9c0f787b286e3325464483a718610d466af899280d70bc403541198f0e263a08bc119022d0cc638882e713850cbe599832684771134179823a85cb0cbc17982e50d210cbe34682e70fc90c9e193890705ce1b4a18cc68105c619fa189c6d505ce244215fc6e705e2247a15ac31913760b9c3844295966607362ad82e70c7d)) (q (ReplayFast.packedGroup 6 0x192009c01300da0f2c0d88011034e165c33885df0bee19b4685866880db004c0e040598022348c69a401380da004c02c406d966600443938013808a348c009402181c60082009c1b100262cec0088b331a69004e0088013009601aa009c011002601ac0b38cc3008a004411f8113014a075c33485970cc6177c32d866d076e07d2009c09302e2024c05a808f00da004404a8d3500ea026401d803f015e0bc4395873b0d26004c4468738815f1fbc4e889e313be05341be814081331b3417888dc812b004414f8cd900ae02946cb81d701320d0c2778513012a0bb439d8da10d25025604a8a1681331cac1768a0e812b284c3fa81b5028a2852047c011011e01aa049c0e302ba0422047c0650096359408381c307de07c2044c04b02e60fdc6b28d1c80db011400880f300da2cec69a406d808a03cc033c01100d50196008872680b3004469a4045835a011400b8cf5002201045998045002e33d402c80110362015200dc01b0c39016602280170022016467a804080b3012c2378058808b01145998065002201145998040808b0044022804100cb366437b4045808a06c40088db700a9011603280450ded019602280111b320102022c1071b6e011202ac6690ac6177c2cb861d027a191a022c011134100c60f78370804312dc0e185630bbe2bac2e64019863a0dba009c73306fa1caa008c1b10022004c14b80208027019411f806d0022030c03280f3002600c40d68b7b0016043c00c8d23015a022200cc00b00320114059813b047a054c16d824b05ea331a022c00b008a075c00c83550852149c296852509b2113c65482dd04be09cc2f3814f0c5100661aa80191356019c1214019885214b4292844f195226fc00c86c500aa053c4b5848d05c62822036c01100ca03cc096806c8113109414382cf177a2fd461b8b2f17b2049c2a4406d8022030c018800b002601940b380f300da02241f982dd02ba048c0494089883a0fe41358b3b1a3901b611b8d1c80cb004465a8011018600c45bd804b03cd00c600f8013852e0046008801307860082009c01307320192009c01100da004c03280311a460a940b3804b16f609ec1f780ad00f6040c0c281a700ae0ac415c8630806300440368d2300260194036800b00962dec05a803106aa2ccc0444031809600c40098337047e059c20e83f9166602b413a8131011d01b60328b33022e0042033c2b705ce09c2032c12d002101261268056806301b401880110026002c08783550092019c0258107011a08fc13d8b33054a10a4293852d0a4a13bc27b8ca9012a01941d9409583ae02d40668099076a02541d9832906820d6c50f40679a520122032c1a7066501260098031021e0124025805983d20e02024c06d02e200c4009806d0022059c1d883b500b207b40fc8145009204d403382f700ca0c8a033c00b054a01a42398c4b030501261da810d001610940248211054a0b3c2398cab19aa0bd40d9832500ce060a02cc1ad00da004405a80310016040408183e303f2079402c824d038e17f42ff82ab000101660058425059e0c6c16d82a508e6350c29384ef056a33f402c409982020f82036c01316f600c4025810f1a5200c40098b7b00960ec40a2800b00da0c1409182e480db1bdc18b806d064900c628780108027004400b850f003d004606480990022004c152800b02ce06b40258173016a0e6413f827b03ae0fbc1f983b30236069c0c280cd052a0d541528cdd068613b405784e706560d6c09c82e700620ac4317411b854a09ec1f983b3079a33741f7843f039a0a9413d83f30766337413f81d7068613bc0578513023608f402b845d0562051c31b85e9036a163a08dc32f1a4e115417281b50abd004604c8011004203642108167030a24e40d3833501b20f240fb8d6c8117046c2328404802306b404c808b0022043e0d38cc08023002c00980110116043c15a8355023e02d45f2895d016604ec26381b70d89047e00580130022022c08783cb12ba02cc08f813b84720aac15b896c823f0ee45fc8c3b1662049c049410f8132022c00982a5023e043c05a81a70166054c0ff82dd0492033408181e303d61014126860a821f02640458b7b034e0b740ae835f00c2043a045c09900260a9420e81670022002c09d833702ba0fe41358129046e02b46e081030246022a09dc09900260a942128b3b061a2552008c1c10026109409d8d2d0021054e31382ab0c6904ee59d8af312a9004e00980c98a060082044c4290a4e13bc14a8cfd015d004e0098089016a002c59980c88227041c68e40c9852a364c057c55d05ce1902044c0990602004a02cc9b905c60d8a009c1ad0132059c04480c90112004c00587050d8a015404989bf003205346a181b70a5a14c4259844f097a0bd41ed81d104962d8a009c0890132002c0ba80e502da047c1aa84290a4e14942778ca90026016405789e513ae246c46d81b70a56342417a83b502f2082a057c2f10e620de40ee86f280270d542148525195214b4227801304da02bc17882170ffa1faa057c72d03721b22009c35508521494654852d089e13dc29384ef015e0bc417981130276054c0d08487122e12bc236832b07760de4225801317d20a340e94153836e14ac0c5814e827713bc23c82bf08e6057c3f841138276055446f811311b102be1aa84290a4a32a4296844f09ee) (ReplayFast.packedGroup 6 0x961038041040e0e32010cca5033e065c43540178292307a007c021013d001e0d68007001e06c400b400f8022004c13b81b1000e003c00bc01100d9003e0d8800f002e00441454017801e004c0b3841d16f6017c0c4806300c207fc0248013001e2dec02581ea801f004400b80dd004a0154034817100ce00440b6800e80d3004c20e81670312018c16783a319b10156012801302ce005c20e801101ba07fc02a806700fa0c7a007c15b001d019e008804b015a0e6a02ac013083a059c237818906e601a41678167083a004407983a302b602fc1c282590089009600b81710026059c0038017083a0044005846f03fe009402a8b3b1a4601f40118385044e0dfc56c40558026004406e815b00a9016620083aa80ab10740b38094804b004400380dd08de0ce40b6829f01e635940ad8055070a008c1f983e110b60ed42bd8657023a15d200bc01700262dec025801100cd005e0098b7b00960cf4003c1b1002201cc0638013002e001c09480730022016c02c80ad07d2004c0b3812916f6016c02c806f017a015c12e802505220b42039c01302ce005c003812900b601641cc874504d21c1202cc4fb06160b0c14d4007800e2ccc59d8d1d0ded001e0d8805902e2026400b801302ce0164081800702fa10741b2836d079209ac008828b00220d1c07983a30135001e20e8007087e060403b8073063a0c3a04cc01300b2005c20e801107420a2a02cc1b1002205840058058802f005c009841d0022059c02d833e80e30e240cf8470802f005c02fc01101b9005e009841d02ce062400b805f00c2018c0258175002205b40d8816100e22cec42d80a30016123c62a81cf17b101c600880130362058420e81670312005c030804b0131005e00981b116f601c400b409990b600a2038c071002206c40b0816d01322cec167800f8016255400740998026059c20e8b7b08de07fc038807d013206c4008823f0137008c08883848133004c0b3841d036200440b0809583120dcc03483390362004442d808981fa15b203ec34514e901c600981b116f610740b3801100e20dec063834519b101c6008807100260a2c5bd40718022004c0b38b7b03621074079846f03fe096c1c2802309e20e8c012406d878e0912033cd3501d6067c2074059824636fc2c4819f0b2d003e62a8b5f186e2ef40078b2e802706b40094021826e252c09b8020804f1034067838319ee2bfa010c14b0fb9004e013802100262bcc393402780262bcc02c8021004d01660098af3002200a41cc80128043008400989ed060e01aa010c01100260c1c4f68020802706c400940198886065c00c40218052065c137401380ce004c01083c3003e34d46a683c3003e0c24035402180ce016401082f880b300440098b3b1282007c0b0807100fa02ac02c814b0112064c2e4886500da22c203ec7fb11da1cec514894b1416045403e81491731022637288d1128e01b4498406780ce0f0400940679666022403387268113004c0108067002208bc038808901520ed433686690b2e17dc05b865a811308bc010806701e60152038c1610e7e1edc3b58687013e1eac036c11500fa2e62033c01f00432504009401988c606a2009c1b10026019c00c83f705ba09f200cc013027e019c00f806b0026019c00f804b07e20fdc13d80190041019e16980138026019c69a801300ce11a2009c04b0025019e0098b3b00960e5a02ccb1f0fb900a618c82e705e21e5a009c1730026005a013c19f0441005e00880c68027016400b802700260be2013c01702e6016400880df016a03cc0fd8013003e009c599801f064e01c404480aa802f01640b980b5002200a4079805d011e11bc07780670fba250c4688017128d019e0a881930f9e22fc43280b911850176237801e805301640088067059e0174014406780da01640b98cdd19b207e41d183fb054a00440b080df0132026c03380951201019e03380a505d626a204dc19f032e0c0a04cc01101321ebc17587928133004415784290a5a113c04d809905fe065408c873d07b60282036c173002201640b080b508de007c193806d00ce115202cc173015e348c59d817300b202be00880df016a05840598075003e02bc03640b380220bf41cb40598166004417e850f003e016419340b3967602ca013c0270d0d02ce008850f003e093a057c02310b501b603687ba8147028c3d787a7054e1e7a052c193116d026e33e86850d0619cc132867881330bb43bb40278f6e1cfc3b587930f160ddc08a80271629025643c89431252024e0f7838e8113007c19381490112024c09581150936127c63c8d5505c222da049c1931185023e3cf82f10d0d016602c819305c622c2044c8e910ca239446988eb019e08b40138b0c80e32c7c39f406784ae026c033406d8f6e1ecc39f876b013e02e2033c15118a201961cf89f680b322740c9879e802f052c05c4013878a36e2008c1ad0026332400880171666016200bc0171a6901660088727002f004c00b842101b2016459d80f480b3019c14f80111a3d005e00b801100b22cec035405980b2004c00b81b1128233ac1e080110112002c2cb85df0bee196c3368669016a223202cc1b1002e2cec0088013002e041402a404580b2073c0384013808a33d40094059954e08341a84045802e117c009c1ad00ca011402c801280cb004c0228d231666))) (q (q (ReplayFast.packedGroup 6 0x198c31c860d00860af2018cca7001a0154691846f07a601a401840358056006c6918b33022d00c60ff800b0cd2198c31c80310c19006e0158ca7005a003402a8c230056329c00d8035167600ec03540358036329c01680e5001a01540ba803b006e06bc01a403b80160104036803d00fa068c214852d099a0bbc0d2823d047e092c0eb82290b5e066c2f840378cda16d42fb86630c72183433885df0c560aa401f401b994e003402a8b3301e601bc00d402b806e00ac67a802c8057003467a80550066017c0068cf500aa11bc019802b007601444aa81ff00160b3c6498c37008600f4030807c80870f5c334403b99ea00ac006805508de0f4c4aa846f00160b3c1288bbd165e02b42af808717b100ae0068cf50056015201bc00d00860124237802d03ee00ec01b8d62805b01dc01640498b5a15e40cc85ee808700ec21080d90742003467a80548077012401d846f19ea007c02140558b5a17bc0cd865a809300ac02440438cc619a431c866d0ca2010c3064049966600340f94003804609741678b2f18362b646498ca109e2000a01dc00d0c960b84174863f16661892015c0f30161009622f8006803300ac5f2401388521494654852d089e13dc29385050022009400982f10cf600ec342400f87960584007808f00fe01240328018808f0c4407c81570eee36743c0403f84c207bc1dd8387080e25ac0db853d0a7e12d426e84eb07da12c414784df06ad00ee02a803b03961b7c24381e10dc100ee1ec8d0307761cba01accf5057633d401f8cf5006a26d41788714806b011c67a803b04aa0e1c237807f0ffa00d4162407185e21b92023ccf5008d00664c887fb13f228944768a2903de0062030c1ef07261f6a02fc42100be0314297405f81b20e82023c7ef05e21a4a021c3870085006608a8c3280271d0400987bc801b0ce4006801919ea011c06981ad0bbe001c33885f7034e06c40db80710b2d015e0748c5680930f2c03f8c58808f33d400c800d0059006600c800d194e020a00cccf5001a006402b800d0cc600440ff860d0c7219442da833903de011c0d780511b8a032c18a867105f62fca023c32b0bbe058c023804880af19440fc83e51a6501263238b331a65006667a80d90032012449c81691ade01e41e381c6809318e432880d9084218341a781f713ba0ab418a867101a20fcc13184468033194406c801902d235bc0e38af31a6d006633686510672183412e82e10c8e2ccc31581eb059e077400c4043830e00d628881e08033094c159400d801a0ce401a80c700ee0c046948018806b0ce40068011019600d402181a3067234a417781a48087010c0318a5a80870b2400882930032348c0ae8b0900fa0ac401ec2250bc500d6008803c805f08cc2d5402b833e007602f82ab0f0900360d8800c800b016c00281f9086d003603b800d0056007406c804917d606bc0e38332803b010c00e402b801a00d4017874b007a00ac00583390e8e07f415881ef19260b243a481dd0216320201ac03d005605646718069007a00ac0ac8ce307c20ce401a83d30592002c19c8057034a07a403e82b103b6321a015c06d007a002c015874b0e8e0ac4214852709de00bc19581ef00ea0184178874880c30b241d4402f812a066c0cf874e805701b401e812100160ce4072802f046a34a411f823d0592075c125807d0056015c04e806106a60902015c2b1165e10a4015822a80fb30542f4402f807a0ce400c80b5003a0b240f481ff04b609e401783ef07ee015c04e80610116090201ec01f166600f40cd822080eb19d459e406381b2108c161805b1ade05a4656829d0616071a030c90303360242024c0110672015c4a0823f03ae01240cd85b10286169a024c5f3028617a2021c0d900220ce4021807d059206bc0f481c700c1010e008807d167601ba01ecb330d4500d6164808d16c1007e207819b06410076008806880271ed4031876c80130efc2128009006a001c00e8367003e06440ca82ed0025007e2128009006a001c160801d884a002401a8007003a06540c8801f00ea207c1738012803b10940048035000e007c03a801c806b109401e8011072900262128009006a00440558043032e065417387748087002403980350072002404b403980220e6402582fc806b002440f80350322065402140358012007640f803905ce1112004c01d006a2ccc0044035835a1d0a004c4250022200c21a8011084a200c00e8307013e06bc1558d430a4e0bc421c80090881007659984250092007c218842510060ba41b38307013e0aac00e8034801313bc17886970176002201accd5006a12ca039c36105da0b84359407182b62c1200cc01900e60c04039801100e101ce039806880271a6400986e68033026c00c87428137026c212801108c20a6204fc09f032211d204fc81d032a201204dc19103360d6200cc4250031009e19580268133366400340958ef20674412407d875a242203bc077033e029a03bc59f033a15ba039cb3300df0c9c0cd823a80db10041ff8391026501a6238819b08f5019e02d82c300ed018e1b587b880c3092413c405380b60b0c029405f8f060ac43ca40559ab2359c397402b80560da2020cbe503360a02012c7a10ee21e6c1518cfb0f39006600c80410032006c14f89a080330e3401283f70022012c6b280188093004405582f10041) (ReplayFast.packedGroup 5 0x1024412881d019e0cac0f7835d004e13e427f87c309de1144007881b059606bc0fd81c5102605940de816f02fe0a0c633400f83ba0752006c00b032e064c00980e5000200344148cc91a1e2094070881d03f6024c40b400d8016064c0078197001a365a007c025001a002c0c980e5000233242158d0f01c20fbc00e81fd001e007c00c8934803f0bd416b8d9c801f240c4a280931255002e0078cff00160394016400b82da007c005819f000216ea00fccff001d007607280011992038418a8030801f003c072801d001600040cf887105da007a009c01d0026063c0cc80010675004e0b680e519fe004a00ec0e5003900c601980f101ce00c45fb4033983a03dc07f80fb17be2a341508c0280630ebc60e82a100ad00be040802b99fe001a011c18d002d0026000800880430004010401f800202aa00ec00112dd006e000821c803323e40498922802f00bc00788548027004c000876113ea1d32009c001104221c40cc8808801f003c21740038596000a007c2cb000d00360098d2305ba099c605400b8002203c000800b0d7e000417880391139002e00088b705da1afa003c40f0002107c003818d0641001e000841f0022064c07540058002150a001c04b19d9000600280011a1e330400381a68003001400881ad0006026465381a7001a005423781b1002e006c0b3800b0002003c00c80c10e8a013c12f826b1a62016200dc5e9033e15d200bc15b0b0217dc33885df0b2e010c0db8016801f00040028011001a000c6538015036211bc04c81a702ce03740c2824907f60b7400780139a46045a007c01101ba07dc011815b035a002c007885b003a004a000c005002200340018ca7002a06c40ad846f0132069c0d6800b1666012c07982c9017e0e14000801b033e0ac42ba401b801619c42ef8597036e0492001c005004a00140b38003001a004400d80150e8a10840fb801f1b5a09aa00fc0050022008c0d8815b08de02b40d6816716660c0402580f300f6096405f83850746011200dccc900070c5400281a702ce0044006817501ba06141248333082e0b7c1d980110362056c1e981ff01ba069c056800b0046006c4aa82cf00062f241ea80468037004400a81b1035a012c0798089010a02fc0cf8562802b15e42f7819f0cb5001600d80150586343c0168063001a01540fc8053000a0f94026806702060d2200acd0f005a003402a805b0056007c06c80151b1a06aa015c00d1a1e0154237802d003e03646cf8d6f079e10f45798b4f0e09007e6878a5b003e34d200dc00d0056329c02a802d003600cc02f800d0056329c02a802d003600cc23780350062014401d81ff0016)) (q (ReplayFast.packedGroup 3 0x3e0008072801b000400186a10db206343594003801e004400680030022002c014400f80020044005875e801b002c3d54007800e003467f891c801b068c00880208017002c072800101b5002e00580d710b5002e006800b01ca0582005c00b001e05ec0bb80cf0326004c07281b1005a209422f8d0f19fe32dc415881d002e0b2c5b3881a801f035c076885b001a03940978160801b003c00680e50032012c00e800b032e064c6cb401d8002035200cc00b032e064c007891d0016065c0c98070801f0034001802a801b002c0cb81930026003422f8828801b002c009800d032e064c00088231052205c4158cc91a1e) (q (ReplayFast.packedGroup 2 0x1e0048013031a001a004c00b0012004400682f10029002600b82f1001100161738004801f35dc0074005800a158a00bc0050d0d0056002884a8027001444e400f800a1b92006c0050d4900263cf8005800201740048425000a004400a4003801a000c67f801a801b000c007800d004624b2006c2ed0019) (ReplayFast.packedGroup 0 0x5e000c59980008007001400140018002002400382f1001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17090 : (runProg 6 (evenMask 217) (s17090,get4 s17090 0) p17090).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h69 h76 h78 h94 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s17090 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5316,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1819,Z5818,Z1819,Z1819⟩,⟨(R u57 Z3021 57),Z7584,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R u69 Z4484 69) u100 100)⟩,⟨⟨(R Z621 u5 5),(R Z5447 u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z2189,Z6809,Z2189,Z2189⟩,⟨Z3447,(R Z7801 u116 116),Z3447,Z3447⟩,(R Z4913 u78 78)⟩,⟨⟨Z997,(R (R Z5596 u96 96) u100 100),Z997,Z997⟩,⟨Z2423,(R (R Z6940 u70 70) u101 101),Z2423,Z2423⟩,Z3800,(R Z5011 u78 78)⟩,⟨⟨Z1384,(R Z5695 u100 100),Z1384,Z1384⟩,⟨Z2669,(R Z7263 u116 116),Z2669,Z2669⟩,(R u69 Z4184 69),(R Z5126 u96 96)⟩⟩,⟨⟨⟨Z164,(R Z5345 u96 96),Z164,Z164⟩,⟨Z1835,Z5860,Z1835,Z1835⟩,⟨(R u121 Z3059 121),(R (R Z7637 u85 85) u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 Z4560 69)⟩,⟨⟨(R u7 Z723 7),Z5473,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2240,Z6831,Z2240,Z2240⟩,⟨Z3546,(R Z7851 u116 116),Z3546,Z3546⟩,(R Z4944 u78 78)⟩,⟨⟨Z1076,(R Z5617 u96 96),Z1076,Z1076⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6990 u70 70) u116 116),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3840,(R Z5035 u78 78)⟩,⟨⟨(R u28 (R Z1415 u12 12) 28),Z5736,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2686,(R Z7344 u77 77),Z2686,Z2686⟩,(R (R u69 Z4268 69) u100 100),Z5156⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5366,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1990 7),(R Z6732 u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7701,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩,(R u69 Z4632 69)⟩,⟨⟨Z903,Z5502,Z903,Z903⟩,⟨Z2274,(R Z6861 u116 116),Z2274,Z2274⟩,Z3633,(R Z4965 u78 78)⟩,⟨⟨(R u7 Z1146 7),(R Z5643 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2584 u58 58),(R Z7064 u77 77),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3884,Z5072⟩,⟨⟨Z1592,Z5766,Z1592,Z1592⟩,⟨Z2851,Z7408,Z2851,Z2851⟩,(R u69 Z4340 69),Z5193⟩⟩,⟨⟨⟨(R u76 Z574 76),Z5425,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z2086 57),(R (R Z6767 u77 77) u85 85),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3378,(R Z7774 u116 116),Z3378,Z3378⟩,(R u69 Z4700 69)⟩,⟨⟨(R (R Z968 u67 67) u87 87),Z5551,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6892 u70 70),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3752,(R (R Z4987 u78 78) u96 96)⟩,⟨⟨(R (R Z1234 u72 72) u96 96),(R Z5670 u100 100),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2639,(R Z7173 u77 77),Z2639,Z2639⟩,(R (R u69 Z4112 69) u78 78),Z5095⟩,⟨⟨Z1734,Z5785,Z1734,Z1734⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7499 u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,(R u69 Z4420 69),(R Z5248 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1823,Z5828,Z1823,Z1823⟩,⟨(R u57 Z3031 57),Z7597,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R u69 Z4500 69) u100 100)⟩,⟨⟨(R u46 Z656 46),Z5456,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z2207,Z6813,Z2207,Z2207⟩,⟨Z3495,(R (R Z7821 u101 101) u116 116),Z3495,Z3495⟩,(R Z4923 u78 78)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),(R Z5601 u96 96),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2430,(R Z6955 u70 70),Z2430,Z2430⟩,Z3806,(R Z5015 u78 78)⟩,⟨⟨(R Z1391 u92 92),(R Z5700 u100 100),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2673,(R Z7294 u77 77),Z2673,Z2673⟩,(R (R u69 Z4204 69) u96 96),(R Z5135 u100 100)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z5350 u96 96),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1839,Z5869,Z1839,Z1839⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7653 u85 85),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R u69 Z4580 69)⟩,⟨⟨(R Z780 u12 12),Z5480,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z2244,Z6835,Z2244,Z2244⟩,Z3564,(R (R Z4953 u78 78) u96 96)⟩,⟨⟨Z1088,(R Z5623 u96 96),Z1088,Z1088⟩,⟨Z2507,(R (R Z7007 u70 70) u116 116),Z2507,Z2507⟩,Z3860,(R Z5044 u78 78)⟩,⟨⟨(R (R Z1472 u30 30) u61 61),Z5750,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7363 u77 77),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R u69 Z4284 69),Z5165⟩⟩,⟨⟨⟨(R Z461 u12 12),Z5375,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1996 7),(R Z6746 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,Z7707,Z3322,Z3322⟩,(R u69 Z4648 69)⟩,⟨⟨(R (R Z914 u66 66) u81 81),(R Z5511 u96 96),(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨(R u76 Z2281 76),Z6866,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3649,(R Z4973 u78 78)⟩,⟨⟨Z1193,(R Z5649 u96 96),Z1193,Z1193⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7070 u85 85),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R (R u69 Z4056 69) u78 78),Z5078⟩,⟨⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5772,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2862,Z7440,Z2862,Z2862⟩,(R u69 Z4356 69),(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R u76 Z581 76),(R Z5432 u96 96),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z2121 121),(R (R Z6773 u77 77) u101 101),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3386,Z7779,Z3386,Z3386⟩,(R u69 Z4716 69)⟩,⟨⟨(R u28 Z975 28),Z5579,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6900 u70 70),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3757,(R (R Z4991 u78 78) u100 100)⟩,⟨⟨(R u121 Z1274 121),(R Z5674 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2656,Z7198,Z2656,Z2656⟩,(R u69 Z4128 69),Z5105⟩,⟨⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z5790,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,⟨(R u57 Z2946 57),Z7513,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R u69 Z4436 69) u96 96),Z5270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5326,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1827,Z5842,Z1827,Z1827⟩,⟨(R u121 Z3045 121),(R Z7612 u101 101),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R u69 Z4516 69)⟩,⟨⟨(R u7 Z707 7),Z5465,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2217,Z6817,Z2217,Z2217⟩,⟨Z3505,Z7827,Z3505,Z3505⟩,(R Z4929 u78 78)⟩,⟨⟨Z1025,(R Z5609 u96 96),Z1025,Z1025⟩,⟨(R Z2450 u79 79),(R (R Z6971 u70 70) u85 85),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3826,(R Z5020 u78 78)⟩,⟨⟨(R u28 Z1398 28),(R Z5705 u100 100),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2677,(R Z7303 u77 77),Z2677,Z2677⟩,(R u69 Z4224 69),Z5145⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5355 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1893 u5 5),(R Z6714 u70 70),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z3211,(R (R Z7671 u85 85) u116 116),Z3211,Z3211⟩,(R u69 Z4596 69)⟩,⟨⟨(R u1 Z817 1),Z5486,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2250,Z6849,Z2250,Z2250⟩,Z3585,(R Z4957 u78 78)⟩,⟨⟨(R (R (R Z1125 u70 70) u85 85) u118 118),(R Z5630 u96 96),(R (R (R Z1125 u70 70) u85 85) u118 118),(R (R (R Z1125 u70 70) u85 85) u118 118)⟩,⟨(R u121 Z2535 121),(R (R Z7036 u70 70) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3864,(R Z5048 u78 78)⟩,⟨⟨(R u126 (R u94 Z1544 94) 126),Z5757,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R Z7369 u77 77),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125),(R (R (R (R Z2769 u85 85) u101 101) u118 118) u125 125)⟩,(R u69 Z4300 69),Z5184⟩⟩,⟨⟨⟨(R Z514 u12 12),Z5390,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z2044,Z6755,Z2044,Z2044⟩,⟨Z3339,(R Z7725 u116 116),Z3339,Z3339⟩,(R u69 Z4668 69)⟩,⟨⟨Z938,(R Z5519 u96 96),Z938,Z938⟩,⟨Z2295,(R Z6871 u101 101),Z2295,Z2295⟩,Z3663,(R (R (R Z4979 u78 78) u96 96) u100 100)⟩,⟨⟨Z1200,(R Z5658 u100 100),Z1200,Z1200⟩,⟨Z2619,Z7081,Z2619,Z2619⟩,(R (R u69 Z4080 69) u78 78),Z5084⟩,⟨⟨(R (R Z1630 u30 30) u64 64),Z5777,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2876 u87 87) u103 103),Z7463,(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R (R u69 Z4372 69) u96 96),Z5221⟩⟩,⟨⟨⟨(R u76 Z590 76),(R Z5436 u96 96),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u46 Z2154 46),Z6785,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3422,Z7791,Z3422,Z3422⟩,(R u69 Z4732 69)⟩,⟨⟨(R u28 Z979 28),(R (R Z5587 u96 96) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R (R Z6920 u70 70) u77 77) u85 85),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3778,(R (R Z4996 u78 78) u100 100)⟩,⟨⟨(R u94 Z1331 94),(R Z5679 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R Z2660 u116 116),(R Z7229 u85 85),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R u69 Z4144 69) u100 100),(R Z5117 u96 96)⟩,⟨⟨Z1787,Z5796,Z1787,Z1787⟩,⟨(R u121 Z2957 121),Z7532,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R u69 Z4452 69) u96 96),Z5276⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5341 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1831,Z5852,Z1831,Z1831⟩,⟨(R u121 Z3055 121),Z7627,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R u69 Z4536 69)⟩,⟨⟨(R u7 Z716 7),Z5469,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2233,(R (R Z6823 u85 85) u101 101),Z2233,Z2233⟩,⟨Z3524,(R Z7841 u101 101),Z3524,Z3524⟩,(R (R Z4939 u78 78) u96 96)⟩,⟨⟨Z1041,(R Z5613 u96 96),Z1041,Z1041⟩,⟨Z2454,(R (R Z6978 u70 70) u85 85),Z2454,Z2454⟩,Z3830,(R Z5030 u78 78)⟩,⟨⟨(R u28 Z1405 28),Z5715,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2682,(R (R Z7332 u77 77) u85 85),Z2682,Z2682⟩,(R u69 Z4252 69),Z5150⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z5361 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1971 u101 101) u110 110) u118 118),(R Z6722 u70 70),(R (R (R Z1971 u101 101) u110 110) u118 118),(R (R (R Z1971 u101 101) u110 110) u118 118)⟩,⟨Z3254,(R (R Z7685 u85 85) u116 116),Z3254,Z3254⟩,(R u69 Z4616 69)⟩,⟨⟨Z879,Z5493,Z879,Z879⟩,⟨Z2259,Z6856,Z2259,Z2259⟩,Z3596,(R Z4961 u78 78)⟩,⟨⟨(R u7 Z1139 7),(R Z5636 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2560,(R Z7055 u77 77),Z2560,Z2560⟩,Z3880,(R Z5052 u78 78)⟩,⟨⟨Z1560,Z5761,Z1560,Z1560⟩,⟨Z2827,(R (R Z7387 u77 77) u101 101),Z2827,Z2827⟩,(R u69 Z4316 69),Z5189⟩⟩,⟨⟨⟨Z519,Z5413,Z519,Z519⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6761,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3359,(R Z7732 u116 116),Z3359,Z3359⟩,(R u69 Z4684 69)⟩,⟨⟨Z952,Z5546,Z952,Z952⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R Z6879 u116 116),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,Z3708,(R (R Z4983 u78 78) u96 96)⟩,⟨⟨Z1221,(R Z5665 u100 100),Z1221,Z1221⟩,⟨Z2634,Z7141,Z2634,Z2634⟩,(R (R u69 Z4096 69) u78 78),(R Z5090 u100 100)⟩,⟨⟨Z1723,Z5781,Z1723,Z1723⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7484 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R u69 Z4404 69),(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R (R u76 Z597 76) u92 92),(R Z5441 u96 96),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z6794 u85 85),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3428,Z7795,Z3428,Z3428⟩,(R (R Z4908 u78 78) u96 96)⟩,⟨⟨(R u28 Z987 28),(R (R Z5591 u96 96) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2404,(R (R Z6931 u70 70) u77 77),Z2404,Z2404⟩,Z3786,(R Z5004 u78 78)⟩,⟨⟨(R u28 Z1347 28),(R Z5687 u100 100),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2664 u116 116),(R Z7246 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R u69 Z4168 69),(R Z5122 u96 96)⟩,⟨⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z5814,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7566 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R u69 Z4468 69) u96 96),Z5305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5317,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1820,Z5819,Z1820,Z1820⟩,⟨(R u57 Z3022 57),Z7585,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R u69 Z4488 69) u100 100)⟩,⟨⟨(R Z625 u5 5),(R Z5448 u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z2193,Z6810,Z2193,Z2193⟩,⟨Z3449,Z7808,Z3449,Z3449⟩,(R Z4914 u78 78)⟩,⟨⟨Z999,(R (R Z5597 u96 96) u100 100),Z999,Z999⟩,⟨Z2426,(R Z6942 u70 70),Z2426,Z2426⟩,Z3801,(R Z5012 u78 78)⟩,⟨⟨(R Z1388 u92 92),(R Z5696 u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2670,Z7287,Z2670,Z2670⟩,(R u69 Z4188 69),(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R Z5346 u96 96),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1836,Z5864,Z1836,Z1836⟩,⟨(R u121 Z3060 121),(R Z7639 u85 85),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R u69 Z4564 69)⟩,⟨⟨(R u7 Z725 7),Z5476,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,Z3547,(R Z4945 u78 78)⟩,⟨⟨Z1077,(R Z5618 u96 96),Z1077,Z1077⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6991 u70 70),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3854,(R Z5036 u78 78)⟩,⟨⟨Z1461,Z5738,Z1461,Z1461⟩,⟨Z2692,(R Z7349 u77 77),Z2692,Z2692⟩,(R u69 Z4272 69),Z5157⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5371,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1992 7),Z6733,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7703 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩,(R u69 Z4636 69)⟩,⟨⟨Z905,Z5504,Z905,Z905⟩,⟨(R u76 Z2275 76),(R Z6863 u101 101),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3642,(R (R Z4966 u78 78) u96 96)⟩,⟨⟨(R u7 Z1148 7),(R Z5645 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z7066 u77 77) u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3885,Z5073⟩,⟨⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5767,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨Z2852,Z7419,Z2852,Z2852⟩,(R u69 Z4344 69),(R Z5195 u96 96)⟩⟩,⟨⟨⟨(R u76 Z576 76),Z5427,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z2095 57),(R Z6770 u77 77),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z7775,Z3382,Z3382⟩,(R u69 Z4704 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5559,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6895 u70 70) u101 101),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3753,(R (R Z4988 u78 78) u96 96)⟩,⟨⟨(R u57 Z1242 57),(R Z5671 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2651,(R Z7179 u77 77),Z2651,Z2651⟩,(R (R u69 Z4116 69) u78 78),Z5099⟩,⟨⟨Z1755,Z5786,Z1755,Z1755⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7503 u85 85),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,(R (R (R u69 Z4424 69) u96 96) u100 100),(R Z5251 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1824,Z5835,Z1824,Z1824⟩,⟨(R u57 Z3032 57),(R Z7599 u101 101),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R u69 Z4504 69) u100 100)⟩,⟨⟨Z657,Z5457,Z657,Z657⟩,⟨Z2210,Z6814,Z2210,Z2210⟩,⟨Z3498,(R Z7822 u101 101),Z3498,Z3498⟩,(R (R Z4924 u78 78) u96 96)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R Z5602 u96 96),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2433,(R (R Z6957 u70 70) u116 116),Z2433,Z2433⟩,Z3809,(R Z5016 u78 78)⟩,⟨⟨(R Z1392 u92 92),(R Z5701 u100 100),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2674,(R (R Z7295 u77 77) u85 85),Z2674,Z2674⟩,(R (R u69 Z4208 69) u100 100),(R Z5136 u100 100)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z5351 u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1844,Z5871,Z1844,Z1844⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R Z7654 u85 85) u101 101),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩,(R u69 Z4584 69)⟩,⟨⟨(R Z783 u12 12),Z5481,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z2245,(R Z6837 u116 116),Z2245,Z2245⟩,Z3579,(R (R Z4954 u78 78) u100 100)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5624 u96 96),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2509 57),(R Z7008 u70 70),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3861,(R Z5045 u78 78)⟩,⟨⟨(R (R (R Z1499 u77 77) u85 85) u125 125),Z5753,(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7366 u77 77),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R u69 Z4288 69),Z5170⟩⟩,⟨⟨⟨(R u76 Z482 76),Z5380,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z2030,(R Z6748 u77 77),Z2030,Z2030⟩,⟨Z3325,Z7713,Z3325,Z3325⟩,(R u69 Z4652 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),(R Z5515 u96 96),(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R u76 Z2284 76),(R Z6867 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3651,(R Z4974 u78 78)⟩,⟨⟨Z1195,(R Z5650 u96 96),Z1195,Z1195⟩,⟨(R (R Z2611 u118 118) u122 122),Z7073,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R u69 Z4064 69) u78 78),Z5079⟩,⟨⟨(R u28 Z1611 28),Z5774,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2872 u103 103),Z7457,(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R u69 Z4360 69),Z5212⟩⟩,⟨⟨⟨(R u76 Z583 76),(R Z5433 u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6775 u77 77),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3388,(R Z7780 u116 116),Z3388,Z3388⟩,(R u69 Z4720 69)⟩,⟨⟨Z976,Z5582,Z976,Z976⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z6901 u70 70) u77 77),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3763,(R (R Z4992 u78 78) u100 100)⟩,⟨⟨(R (R Z1282 u73 73) u81 81),(R Z5676 u100 100),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2657,(R Z7200 u116 116),Z2657,Z2657⟩,(R u69 Z4132 69),Z5113⟩,⟨⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z5791,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7518,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R u69 Z4440 69) u96 96),Z5271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z5327 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1828,Z5845,Z1828,Z1828⟩,⟨(R u121 Z3046 121),(R Z7616 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4524 69)⟩,⟨⟨(R u7 Z710 7),Z5466,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2220,(R Z6818 u85 85),Z2220,Z2220⟩,⟨Z3506,(R Z7828 u116 116),Z3506,Z3506⟩,(R Z4935 u78 78)⟩,⟨⟨Z1028,(R Z5610 u96 96),Z1028,Z1028⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6973 u70 70) u85 85),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3827,(R Z5026 u78 78)⟩,⟨⟨(R u28 Z1399 28),(R Z5706 u100 100),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2678,(R (R Z7305 u77 77) u116 116),Z2678,Z2678⟩,(R u69 Z4236 69),Z5146⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z5356 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1897 u5 5),(R (R Z6715 u70 70) u77 77),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7672 u85 85),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R u69 Z4600 69)⟩,⟨⟨(R u1 Z823 1),Z5487,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2253,(R Z6850 u101 101),Z2253,Z2253⟩,Z3589,(R Z4958 u78 78)⟩,⟨⟨(R u7 Z1132 7),(R Z5632 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2538 121),(R Z7037 u77 77),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3866,(R Z5049 u78 78)⟩,⟨⟨Z1553,Z5758,Z1553,Z1553⟩,⟨(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R Z7379 u77 77),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125),(R (R (R (R Z2770 u85 85) u101 101) u118 118) u125 125)⟩,(R u69 Z4304 69),Z5185⟩⟩,⟨⟨⟨(R Z515 u12 12),Z5395,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z2047,Z6756,Z2047,Z2047⟩,⟨Z3351,Z7727,Z3351,Z3351⟩,(R u69 Z4672 69)⟩,⟨⟨Z940,Z5540,Z940,Z940⟩,⟨(R u46 Z2304 46),Z6874,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3665,(R (R Z4980 u78 78) u96 96)⟩,⟨⟨Z1203,(R Z5661 u100 100),Z1203,Z1203⟩,⟨Z2620,Z7096,Z2620,Z2620⟩,(R (R u69 Z4084 69) u78 78),Z5086⟩,⟨⟨(R u1 Z1663 1),Z5778,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2877 u87 87) u103 103),Z7469,(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R (R u69 Z4376 69) u100 100),(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R (R u76 Z593 76) u92 92),(R Z5437 u96 96),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z2160 u58 58),Z6786,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3424,(R Z7792 u116 116),Z3424,Z3424⟩,(R Z4904 u78 78)⟩,⟨⟨Z980,(R (R Z5588 u96 96) u100 100),Z980,Z980⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6923 u70 70) u77 77),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3780,(R (R Z4999 u78 78) u100 100)⟩,⟨⟨(R (R Z1338 u92 92) u122 122),(R Z5680 u100 100),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R Z2661 u116 116),(R Z7234 u85 85),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R u69 Z4148 69),(R Z5118 u96 96)⟩,⟨⟨Z1788,Z5797,Z1788,Z1788⟩,⟨(R u121 Z2961 121),Z7549,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R u69 Z4456 69) u96 96),Z5285⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5342 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1832,Z5854,Z1832,Z1832⟩,⟨(R u121 Z3056 121),(R Z7628 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R u69 Z4544 69)⟩,⟨⟨(R u7 Z719 7),Z5470,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z2237,(R Z6826 u85 85),Z2237,Z2237⟩,⟨Z3527,(R (R Z7842 u101 101) u116 116),Z3527,Z3527⟩,(R (R Z4940 u78 78) u100 100)⟩,⟨⟨(R Z1044 u5 5),(R Z5614 u96 96),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2485,(R (R (R Z6980 u70 70) u85 85) u116 116),Z2485,Z2485⟩,Z3832,(R Z5031 u78 78)⟩,⟨⟨(R u28 Z1407 28),Z5716,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2683,(R (R Z7334 u77 77) u85 85),Z2683,Z2683⟩,(R u69 Z4256 69),Z5152⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z5362 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R Z6725 u70 70) u101 101),(R (R (R Z1973 u70 70) u101 101) u118 118),(R (R (R Z1973 u70 70) u101 101) u118 118)⟩,⟨Z3255,(R (R Z7687 u85 85) u116 116),Z3255,Z3255⟩,(R u69 Z4620 69)⟩,⟨⟨Z882,Z5494,Z882,Z882⟩,⟨Z2269,Z6858,Z2269,Z2269⟩,Z3613,(R Z4962 u78 78)⟩,⟨⟨(R u7 Z1141 7),(R Z5638 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2576,(R (R Z7056 u77 77) u85 85),Z2576,Z2576⟩,Z3881,(R Z5054 u78 78)⟩,⟨⟨Z1563,Z5762,Z1563,Z1563⟩,⟨Z2830,(R Z7392 u77 77),Z2830,Z2830⟩,(R (R u69 Z4320 69) u96 96),Z5190⟩⟩,⟨⟨⟨(R u76 Z529 76),Z5417,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),(R Z6764 u77 77),(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z3373,Z7769,Z3373,Z3373⟩,(R u69 Z4688 69)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z5548,(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R Z6881 u116 116),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩,Z3716,(R (R Z4984 u78 78) u96 96)⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z5666 u100 100),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2635,(R Z7143 u116 116),Z2635,Z2635⟩,(R (R u69 Z4100 69) u78 78),Z5092⟩,⟨⟨Z1724,Z5782,Z1724,Z1724⟩,⟨(R (R Z2904 u54 54) u64 64),Z7485,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R u69 Z4408 69),(R Z5242 u96 96)⟩⟩,⟨⟨⟨(R (R u76 Z598 76) u92 92),(R Z5442 u96 96),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6797,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3430,(R Z7796 u116 116),Z3430,Z3430⟩,(R (R Z4909 u78 78) u100 100)⟩,⟨⟨(R u28 Z988 28),(R (R Z5592 u96 96) u100 100),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2407,(R Z6933 u70 70),Z2407,Z2407⟩,Z3787,(R Z5005 u78 78)⟩,⟨⟨(R u28 Z1349 28),(R Z5691 u100 100),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2665,(R Z7259 u101 101),Z2665,Z2665⟩,(R u69 Z4172 69),(R Z5123 u96 96)⟩,⟨⟨(R (R (R Z1815 u67 67) u97 97) u100 100),Z5815,(R (R (R Z1815 u67 67) u97 97) u100 100),(R (R (R Z1815 u67 67) u97 97) u100 100)⟩,⟨Z3018,(R Z7569 u85 85),Z3018,Z3018⟩,(R (R u69 Z4472 69) u100 100),Z5310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5318,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1821,Z5820,Z1821,Z1821⟩,⟨(R u57 Z3029 57),(R Z7586 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R u69 Z4492 69) u100 100)⟩,⟨⟨Z653,(R Z5452 u100 100),Z653,Z653⟩,⟨Z2194,Z6811,Z2194,Z2194⟩,⟨Z3471,(R Z7810 u116 116),Z3471,Z3471⟩,(R Z4918 u78 78)⟩,⟨⟨Z1002,(R Z5598 u96 96),Z1002,Z1002⟩,⟨Z2427,(R Z6950 u70 70),Z2427,Z2427⟩,Z3803,(R Z5013 u78 78)⟩,⟨⟨(R Z1389 u92 92),(R Z5698 u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2671,(R Z7288 u116 116),Z2671,Z2671⟩,(R u69 Z4192 69),(R Z5129 u100 100)⟩⟩,⟨⟨⟨Z265,(R Z5347 u96 96),Z265,Z265⟩,⟨Z1837,Z5866,Z1837,Z1837⟩,⟨Z3071,(R (R Z7641 u85 85) u116 116),Z3071,Z3071⟩,(R u69 Z4568 69)⟩,⟨⟨Z758,Z5477,Z758,Z758⟩,⟨Z2242,(R Z6833 u101 101),Z2242,Z2242⟩,Z3548,(R Z4950 u78 78)⟩,⟨⟨Z1079,(R Z5620 u96 96),Z1079,Z1079⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7001 u70 70),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3858,(R Z5039 u78 78)⟩,⟨⟨(R (R Z1469 u30 30) u61 61),Z5741,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2719,(R (R Z7351 u77 77) u116 116),Z2719,Z2719⟩,(R u69 Z4276 69),Z5158⟩⟩,⟨⟨⟨Z440,Z5373,Z440,Z440⟩,⟨(R u7 Z1993 7),Z6735,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,Z7704,Z3318,Z3318⟩,(R u69 Z4640 69)⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z5505,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨(R u76 Z2278 76),Z6864,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3644,(R Z4969 u78 78)⟩,⟨⟨Z1182,(R Z5646 u96 96),Z1182,Z1182⟩,⟨Z2596,(R Z7067 u77 77),Z2596,Z2596⟩,(R u69 Z3966 69),(R Z5075 u96 96)⟩,⟨⟨(R (R Z1602 u79 79) u96 96),Z5768,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2853,(R Z7423 u85 85),Z2853,Z2853⟩,(R u69 Z4348 69),Z5203⟩⟩,⟨⟨⟨(R u76 Z577 76),Z5429,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z2112 121),(R Z6771 u77 77),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3384,Z7777,Z3384,Z3384⟩,(R u69 Z4708 69)⟩,⟨⟨Z970,Z5564,Z970,Z970⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z6897 u70 70),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3754,(R (R Z4989 u78 78) u96 96)⟩,⟨⟨(R u57 Z1248 57),(R Z5672 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2652,(R Z7184 u77 77),Z2652,Z2652⟩,(R (R u69 Z4120 69) u78 78),Z5100⟩,⟨⟨(R (R Z1759 u97 97) u100 100),Z5787,(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,⟨(R u57 Z2939 57),(R Z7508 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R u69 Z4428 69) u96 96),Z5260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5323,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1825,Z5837,Z1825,Z1825⟩,⟨(R u57 Z3033 57),Z7602,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R u69 Z4508 69) u100 100)⟩,⟨⟨(R u46 Z661 46),Z5462,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z2212,Z6815,Z2212,Z2212⟩,⟨Z3501,Z7823,Z3501,Z3501⟩,(R Z4926 u78 78)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5606 u96 96),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2439,(R (R Z6965 u70 70) u101 101),Z2439,Z2439⟩,Z3821,(R Z5018 u78 78)⟩,⟨⟨(R u28 Z1395 28),(R Z5702 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2675,(R Z7298 u77 77),Z2675,Z2675⟩,(R u69 Z4216 69),Z5138⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z5353 u100 100),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1879,Z5872,Z1879,Z1879⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z7658 u85 85) u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,(R u69 Z4588 69)⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),Z5482,(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96),(R (R (R (R Z808 u72 72) u78 78) u79 79) u96 96)⟩,⟨Z2247,Z6838,Z2247,Z2247⟩,Z3581,(R Z4955 u78 78)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5625 u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2512 57),(R Z7031 u70 70),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3862,(R Z5046 u78 78)⟩,⟨⟨(R u126 (R u94 Z1533 94) 126),Z5754,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2766 u101 101) u118 118) u125 125),(R Z7367 u77 77),(R (R (R Z2766 u101 101) u118 118) u125 125),(R (R (R Z2766 u101 101) u118 118) u125 125)⟩,(R u69 Z4292 69),Z5175⟩⟩,⟨⟨⟨(R (R (R Z491 u66 66) u73 73) u78 78),Z5382,(R (R (R Z491 u66 66) u73 73) u78 78),(R (R (R Z491 u66 66) u73 73) u78 78)⟩,⟨Z2041,Z6751,Z2041,Z2041⟩,⟨Z3326,Z7717,Z3326,Z3326⟩,(R u69 Z4656 69)⟩,⟨⟨Z917,(R Z5516 u96 96),Z917,Z917⟩,⟨(R u76 Z2287 76),Z6868,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3656,(R Z4977 u78 78)⟩,⟨⟨Z1197,(R Z5652 u96 96),Z1197,Z1197⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7076 u101 101),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R (R (R u69 Z4072 69) u78 78) u96 96),Z5081⟩,⟨⟨(R u28 Z1612 28),Z5775,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7459 u116 116),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R u69 Z4364 69),Z5214⟩⟩,⟨⟨⟨(R u76 Z585 76),(R Z5434 u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z2136,(R Z6776 u77 77),Z2136,Z2136⟩,⟨Z3390,Z7781,Z3390,Z3390⟩,(R u69 Z4724 69)⟩,⟨⟨Z977,Z5584,Z977,Z977⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6913 u70 70),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3775,(R (R Z4993 u78 78) u100 100)⟩,⟨⟨Z1288,(R Z5677 u100 100),Z1288,Z1288⟩,⟨Z2658,(R Z7221 u101 101),Z2658,Z2658⟩,(R u69 Z4136 69),Z5114⟩,⟨⟨(R (R Z1763 u66 66) u97 97),Z5793,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u121 Z2955 121),(R Z7520 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R u69 Z4444 69) u96 96),Z5272⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5335,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1829,Z5848,Z1829,Z1829⟩,⟨(R u121 Z3047 121),(R (R Z7621 u101 101) u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R u69 Z4528 69)⟩,⟨⟨(R u7 Z713 7),Z5467,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2222,(R Z6820 u85 85),Z2222,Z2222⟩,⟨Z3519,(R Z7832 u116 116),Z3519,Z3519⟩,(R Z4936 u78 78)⟩,⟨⟨Z1032,(R Z5611 u96 96),Z1032,Z1032⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6975 u70 70) u85 85),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3828,(R Z5027 u78 78)⟩,⟨⟨(R u28 Z1401 28),Z5710,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2679,(R Z7323 u77 77),Z2679,Z2679⟩,(R u69 Z4244 69),Z5148⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5358 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1924,(R Z6716 u70 70),Z1924,Z1924⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7682 u85 85),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R u69 Z4604 69)⟩,⟨⟨Z864,Z5490,Z864,Z864⟩,⟨Z2254,(R Z6854 u116 116),Z2254,Z2254⟩,Z3591,(R Z4959 u78 78)⟩,⟨⟨(R u7 Z1135 7),(R Z5633 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2544 121),Z7049,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3868,(R Z5050 u78 78)⟩,⟨⟨Z1554,Z5759,Z1554,Z1554⟩,⟨Z2825,(R Z7382 u77 77),Z2825,Z2825⟩,(R u69 Z4308 69),Z5186⟩⟩,⟨⟨⟨(R Z517 u12 12),Z5401,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z2070,(R Z6758 u101 101),Z2070,Z2070⟩,⟨Z3353,(R Z7728 u116 116),Z3353,Z3353⟩,(R u69 Z4676 69)⟩,⟨⟨Z942,Z5543,Z942,Z942⟩,⟨Z2310,(R Z6876 u116 116),Z2310,Z2310⟩,Z3666,(R (R Z4981 u78 78) u96 96)⟩,⟨⟨Z1205,(R Z5663 u100 100),Z1205,Z1205⟩,⟨Z2623,(R Z7105 u116 116),Z2623,Z2623⟩,(R (R u69 Z4088 69) u78 78),Z5087⟩,⟨⟨(R u1 Z1672 1),Z5779,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2878,Z7470,Z2878,Z2878⟩,(R u69 Z4392 69),Z5225⟩⟩,⟨⟨⟨(R (R u76 Z595 76) u92 92),(R Z5439 u96 96),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z2164,Z6788,Z2164,Z2164⟩,⟨Z3425,Z7793,Z3425,Z3425⟩,(R Z4905 u78 78)⟩,⟨⟨(R u28 Z984 28),(R (R Z5589 u96 96) u100 100),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2401,(R (R (R Z6926 u70 70) u77 77) u101 101),Z2401,Z2401⟩,Z3783,(R (R Z5000 u78 78) u100 100)⟩,⟨⟨Z1341,(R Z5685 u100 100),Z1341,Z1341⟩,⟨(R Z2662 u116 116),Z7239,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R u69 Z4156 69),(R Z5119 u96 96)⟩,⟨⟨Z1791,Z5800,Z1791,Z1791⟩,⟨(R u121 Z2962 121),(R Z7562 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R u69 Z4460 69) u96 96),Z5296⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z5343 u96 96),Z141,Z141⟩,⟨Z1833,Z5855,Z1833,Z1833⟩,⟨(R u121 Z3057 121),(R Z7630 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R u69 Z4548 69)⟩,⟨⟨(R u7 Z720 7),Z5471,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2238,(R Z6828 u85 85),Z2238,Z2238⟩,⟨Z3534,(R Z7844 u116 116),Z3534,Z3534⟩,(R Z4941 u78 78)⟩,⟨⟨(R Z1047 u5 5),(R Z5615 u96 96),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2487,(R Z6983 u70 70),Z2487,Z2487⟩,Z3833,(R Z5033 u78 78)⟩,⟨⟨(R u28 Z1409 28),Z5727,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2684,(R (R Z7339 u77 77) u85 85),Z2684,Z2684⟩,(R u69 Z4260 69),Z5154⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5363,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R Z6728 u70 70),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118),(R (R (R (R Z1974 u70 70) u101 101) u110 110) u118 118)⟩,⟨Z3257,Z7698,Z3257,Z3257⟩,(R u69 Z4624 69)⟩,⟨⟨Z885,Z5498,Z885,Z885⟩,⟨Z2271,Z6859,Z2271,Z2271⟩,Z3619,(R Z4963 u78 78)⟩,⟨⟨(R u7 Z1143 7),(R Z5639 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7059 u77 77),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3882,Z5058⟩,⟨⟨Z1566,Z5763,Z1566,Z1566⟩,⟨Z2836,(R (R Z7393 u77 77) u116 116),Z2836,Z2836⟩,(R (R u69 Z4324 69) u100 100),Z5191⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R Z5418 u96 96),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z6765 u77 77),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3375,Z7771,Z3375,Z3375⟩,(R u69 Z4692 69)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z5549,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R Z6888 u70 70),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩,Z3719,(R (R Z4985 u78 78) u96 96)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5668 u100 100),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2637,Z7167,Z2637,Z2637⟩,(R (R u69 Z4104 69) u78 78),Z5093⟩,⟨⟨Z1726,Z5783,Z1726,Z1726⟩,⟨Z2914,Z7492,Z2914,Z2914⟩,(R u69 Z4412 69),(R Z5245 u96 96)⟩⟩,⟨⟨⟨Z609,(R Z5444 u100 100),Z609,Z609⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z6806 u85 85),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3443,Z7798,Z3443,Z3443⟩,(R Z4910 u78 78)⟩,⟨⟨Z989,(R (R Z5593 u96 96) u100 100),Z989,Z989⟩,⟨Z2413,(R (R Z6934 u70 70) u85 85),Z2413,Z2413⟩,Z3789,(R Z5009 u78 78)⟩,⟨⟨Z1358,(R Z5692 u100 100),Z1358,Z1358⟩,⟨Z2667,Z7261,Z2667,Z2667⟩,(R u69 Z4176 69),(R Z5124 u96 96)⟩,⟨⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5816,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z3019 57),(R Z7571 u85 85),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R u69 Z4476 69) u100 100),(R Z5314 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1822,Z5821,Z1822,Z1822⟩,⟨(R u57 Z3030 57),Z7587,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R u69 Z4496 69) u100 100)⟩,⟨⟨Z654,Z5454,Z654,Z654⟩,⟨Z2198,(R Z6812 u101 101),Z2198,Z2198⟩,⟨Z3472,(R Z7813 u116 116),Z3472,Z3472⟩,(R Z4919 u78 78)⟩,⟨⟨Z1008,(R Z5600 u96 96),Z1008,Z1008⟩,⟨Z2428,(R Z6951 u70 70),Z2428,Z2428⟩,Z3805,(R Z5014 u78 78)⟩,⟨⟨(R Z1390 u92 92),(R Z5699 u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2672,(R Z7290 u116 116),Z2672,Z2672⟩,(R u69 Z4196 69),(R Z5133 u100 100)⟩⟩,⟨⟨⟨Z267,(R Z5348 u96 96),Z267,Z267⟩,⟨Z1838,Z5868,Z1838,Z1838⟩,⟨(R u28 Z3091 28),(R Z7642 u85 85),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R u69 Z4572 69)⟩,⟨⟨Z774,Z5479,Z774,Z774⟩,⟨Z2243,Z6834,Z2243,Z2243⟩,Z3550,(R Z4952 u78 78)⟩,⟨⟨Z1082,(R Z5621 u96 96),Z1082,Z1082⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7005 u70 70),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3859,(R Z5040 u78 78)⟩,⟨⟨(R (R Z1470 u30 30) u61 61),Z5745,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2735,(R Z7352 u77 77),Z2735,Z2735⟩,(R u69 Z4280 69),Z5163⟩⟩,⟨⟨⟨Z459,Z5374,Z459,Z459⟩,⟨(R u7 Z1995 7),Z6737,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,Z7705,Z3319,Z3319⟩,(R u69 Z4644 69)⟩,⟨⟨(R (R Z913 u66 66) u81 81),Z5508,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z2280,Z6865,Z2280,Z2280⟩,Z3645,(R Z4971 u78 78)⟩,⟨⟨Z1184,(R Z5648 u96 96),Z1184,Z1184⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7069,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R (R u69 Z4052 69) u78 78),(R Z5076 u100 100)⟩,⟨⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5771,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2856,(R Z7427 u85 85),Z2856,Z2856⟩,(R u69 Z4352 69),Z5208⟩⟩,⟨⟨⟨(R u76 Z579 76),(R (R Z5431 u96 96) u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z2115 121),(R Z6772 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3385,Z7778,Z3385,Z3385⟩,(R u69 Z4712 69)⟩,⟨⟨(R u28 Z972 28),Z5576,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z6899 u70 70) u116 116),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3756,(R (R Z4990 u78 78) u96 96)⟩,⟨⟨(R u121 Z1265 121),(R Z5673 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2655,(R Z7185 u77 77),Z2655,Z2655⟩,(R u69 Z4124 69),Z5101⟩,⟨⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z5789,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,⟨(R u57 Z2941 57),(R (R Z7510 u85 85) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R u69 Z4432 69) u96 96),Z5269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5325,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1826,Z5841,Z1826,Z1826⟩,⟨(R u57 Z3034 57),(R Z7603 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R u69 Z4512 69) u100 100)⟩,⟨⟨Z663,Z5464,Z663,Z663⟩,⟨Z2213,(R Z6816 u116 116),Z2213,Z2213⟩,⟨Z3503,(R Z7825 u116 116),Z3503,Z3503⟩,(R Z4927 u78 78)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),(R Z5608 u96 96),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z6967 u70 70),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3823,(R Z5019 u78 78)⟩,⟨⟨(R u28 Z1396 28),(R Z5704 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2676,(R (R Z7301 u77 77) u101 101),Z2676,Z2676⟩,(R u69 Z4220 69),Z5141⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z5354 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1885,(R Z6713 u70 70),Z1885,Z1885⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R Z7659 u85 85),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩,(R u69 Z4592 69)⟩,⟨⟨(R u1 Z814 1),Z5484,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2248,Z6848,Z2248,Z2248⟩,Z3582,(R Z4956 u78 78)⟩,⟨⟨(R u94 Z1113 94),(R Z5628 u96 96),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u57 Z2518 57),(R (R Z7032 u70 70) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3863,(R Z5047 u78 78)⟩,⟨⟨(R u126 (R u94 Z1535 94) 126),Z5755,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R Z7368 u77 77) u116 116),(R (R (R Z2767 u85 85) u118 118) u125 125),(R (R (R Z2767 u85 85) u118 118) u125 125)⟩,(R u69 Z4296 69),Z5176⟩⟩,⟨⟨⟨Z493,Z5385,Z493,Z493⟩,⟨Z2042,(R Z6752 u85 85),Z2042,Z2042⟩,⟨Z3335,(R Z7719 u101 101),Z3335,Z3335⟩,(R u69 Z4664 69)⟩,⟨⟨Z926,(R Z5517 u96 96),Z926,Z926⟩,⟨(R Z2289 u100 100),(R Z6869 u101 101),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3658,(R Z4978 u78 78)⟩,⟨⟨Z1198,(R Z5653 u100 100),Z1198,Z1198⟩,⟨Z2613,Z7078,Z2613,Z2613⟩,(R (R (R u69 Z4076 69) u78 78) u100 100),Z5083⟩,⟨⟨(R u28 Z1623 28),Z5776,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2875 u87 87) u103 103),Z7461,(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R u69 Z4368 69),Z5220⟩⟩,⟨⟨⟨(R u76 Z587 76),(R Z5435 u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u46 Z2141 46),Z6780,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3415,(R Z7789 u116 116),Z3415,Z3415⟩,(R u69 Z4728 69)⟩,⟨⟨(R u28 Z978 28),Z5586,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R (R Z6919 u70 70) u77 77),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3776,(R (R Z4994 u78 78) u100 100)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z5678 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2659,(R Z7225 u116 116),Z2659,Z2659⟩,(R (R u69 Z4140 69) u96 96),(R (R Z5115 u96 96) u100 100)⟩,⟨⟨Z1773,Z5794,Z1773,Z1773⟩,⟨(R u121 Z2956 121),Z7521,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R u69 Z4448 69) u96 96),Z5275⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5340 u96 96) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1830,Z5850,Z1830,Z1830⟩,⟨(R u121 Z3048 121),(R Z7622 u101 101),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 Z4532 69)⟩,⟨⟨(R u7 Z714 7),Z5468,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2228,(R Z6822 u85 85),Z2228,Z2228⟩,⟨Z3521,(R (R Z7838 u101 101) u116 116),Z3521,Z3521⟩,(R Z4937 u78 78)⟩,⟨⟨Z1038,(R Z5612 u96 96),Z1038,Z1038⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R (R Z6976 u70 70) u85 85) u101 101),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3829,(R Z5029 u78 78)⟩,⟨⟨(R u28 Z1403 28),Z5712,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2680,(R Z7328 u77 77),Z2680,Z2680⟩,(R u69 Z4248 69),Z5149⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5360 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1931,(R Z6718 u70 70),Z1931,Z1931⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7683 u85 85) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R u69 Z4608 69)⟩,⟨⟨Z877,Z5492,Z877,Z877⟩,⟨Z2256,Z6855,Z2256,Z2256⟩,Z3594,(R Z4960 u78 78)⟩,⟨⟨(R u7 Z1137 7),(R Z5634 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z7051 u116 116),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,Z3875,(R Z5051 u78 78)⟩,⟨⟨Z1557,Z5760,Z1557,Z1557⟩,⟨Z2826,(R (R Z7384 u77 77) u101 101),Z2826,Z2826⟩,(R u69 Z4312 69),Z5188⟩⟩,⟨⟨⟨(R Z518 u12 12),Z5408,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6760,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3357,(R Z7730 u116 116),Z3357,Z3357⟩,(R u69 Z4680 69)⟩,⟨⟨Z943,Z5545,Z943,Z943⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),Z6878,(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩,Z3670,(R (R Z4982 u78 78) u96 96)⟩,⟨⟨Z1207,(R Z5664 u100 100),Z1207,Z1207⟩,⟨Z2632,(R Z7126 u116 116),Z2632,Z2632⟩,(R (R u69 Z4092 69) u78 78),(R Z5089 u96 96)⟩,⟨⟨Z1712,Z5780,Z1712,Z1712⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7475 u101 101),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R u69 Z4400 69),Z5234⟩⟩,⟨⟨⟨(R (R u76 Z596 76) u92 92),(R Z5440 u96 96),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z2177,Z6793,Z2177,Z2177⟩,⟨Z3427,(R Z7794 u116 116),Z3427,Z3427⟩,(R Z4906 u78 78)⟩,⟨⟨(R u28 Z985 28),(R (R Z5590 u96 96) u100 100),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2402,(R (R Z6928 u70 70) u77 77),Z2402,Z2402⟩,Z3784,(R Z5002 u78 78)⟩,⟨⟨(R u28 Z1346 28),(R Z5686 u100 100),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2663 u116 116),Z7244,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R u69 Z4160 69),(R Z5120 u96 96)⟩,⟨⟨(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z5810,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103)⟩,⟨(R u121 Z2963 121),(R Z7564 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R u69 Z4464 69) u96 96),Z5301⟩⟩⟩,⟨⟨⟨⟨(R Z162 u12 12),(R Z5344 u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1834,Z5856,Z1834,Z1834⟩,⟨(R u121 Z3058 121),(R Z7634 u85 85),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R u69 Z4556 69)⟩,⟨⟨(R u7 Z722 7),Z5472,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2239,Z6830,Z2239,Z2239⟩,⟨Z3545,(R Z7849 u116 116),Z3545,Z3545⟩,(R Z4942 u78 78)⟩,⟨⟨(R Z1049 u5 5),(R Z5616 u96 96),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2489,(R Z6988 u70 70),Z2489,Z2489⟩,Z3835,(R Z5034 u78 78)⟩,⟨⟨(R u28 Z1412 28),Z5729,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2685,(R (R Z7342 u77 77) u85 85),Z2685,Z2685⟩,(R (R u69 Z4264 69) u96 96),Z5155⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5365,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),Z6731,(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118),(R (R (R (R Z1975 u70 70) u101 101) u110 110) u118 118)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7699 u101 101),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩,(R u69 Z4628 69)⟩,⟨⟨Z901,Z5501,Z901,Z901⟩,⟨(R u76 Z2272 76),Z6860,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3620,(R Z4964 u78 78)⟩,⟨⟨(R u7 Z1145 7),(R Z5642 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7062 u77 77) u101 101),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3883,Z5071⟩,⟨⟨Z1568,Z5765,Z1568,Z1568⟩,⟨Z2839,(R (R Z7395 u77 77) u116 116),Z2839,Z2839⟩,(R u69 Z4336 69),Z5192⟩⟩,⟨⟨⟨(R u76 Z573 76),Z5421,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z2083,(R Z6766 u77 77),Z2083,Z2083⟩,⟨Z3376,Z7772,Z3376,Z3376⟩,(R u69 Z4696 69)⟩,⟨⟨(R (R Z967 u67 67) u81 81),Z5550,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R Z6889 u70 70) u85 85),(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,Z3722,(R (R Z4986 u78 78) u96 96)⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z5669 u100 100),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2638,(R Z7168 u116 116),Z2638,Z2638⟩,(R (R u69 Z4108 69) u78 78),Z5094⟩,⟨⟨Z1729,Z5784,Z1729,Z1729⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7498,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩,(R u69 Z4416 69),(R Z5246 u96 96)⟩⟩,⟨⟨⟨(R Z620 u5 5),(R Z5446 u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6807,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3446,Z7799,Z3446,Z3446⟩,(R Z4911 u78 78)⟩,⟨⟨(R u28 Z990 28),(R (R Z5595 u96 96) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2415,(R Z6937 u70 70),Z2415,Z2415⟩,Z3792,(R Z5010 u78 78)⟩,⟨⟨Z1367,(R Z5693 u100 100),Z1367,Z1367⟩,⟨Z2668,Z7262,Z2668,Z2668⟩,(R u69 Z4180 69),(R Z5125 u96 96)⟩,⟨⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5817,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u57 Z3020 57),(R Z7577 u85 85),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R u69 Z4480 69) u100 100),(R Z5315 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17090 ok17090)
