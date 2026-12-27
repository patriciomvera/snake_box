import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s24449 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13422362676) (lf 57349) (lf 57349)) (node (lf 16040452267) (lf 1053952271081603116) (lf 16040452267) (lf 16040452267)) (node (lf 135804116066455) (lf 7231790286609372577804) (lf 135804116066455) (lf 135804116066455)) (lf 3326223)) (node (node (lf 112159850864778) (lf 136354072559706) (lf 112159850864778) (lf 112159850864778)) (node (lf 12819292335) (lf 963886874261880884) (lf 12819292335) (lf 12819292335)) (node (lf 123710025195679) (lf 7969732111551181389844) (lf 123710025195679) (lf 123710025195679)) (lf 3260743)) (node (node (lf 100066162565266) (lf 963880277192015900) (lf 100066162565266) (lf 100066162565266)) (node (lf 98531217821735768226848774) (lf 981894675969933370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911015) (lf 7305739406784581795878) (lf 16040911015) (lf 16040911015)) (lf 3506547)) (node (node (lf 8338730055520019054755) (lf 981894675969933352) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 9372062992111659581512) (lf 6375989319) (lf 6375989319)) (lf 2023635) (lf 954873077803057163))) (node (node (node (lf 1204363) (lf 119858981978166) (lf 1204363) (lf 1204363)) (node (lf 12282388643) (lf 1008926169741606956) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865737) (lf 6789122472035066576908) (lf 66526426865737) (lf 66526426865737)) (lf 3490077)) (node (node (lf 1695903) (lf 139654620758136) (lf 1695903) (lf 1695903)) (node (lf 1450145) (lf 1117012562409111604) (lf 1450145) (lf 1450145)) (node (lf 9371954918370892693662) (lf 828743700665794580) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3293521)) (node (node (lf 15944730714125) (lf 981902372551442460) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512069) (lf 1008926169741606970) (lf 13490512069) (lf 13490512069)) (node (lf 1876169) (lf 909823887121399856) (lf 1876169) (lf 1876169)) (lf 360459)) (node (node (lf 88858040197222780681601030) (lf 1026938369496236072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728595) (lf 9371972926716181774420) (lf 1728595) (lf 1728595)) (lf 17114800375) (lf 1144039658134208523))) (node (node (node (lf 10000375941) (lf 17046683706) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957911) (lf 954863182198259764) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454570708) (lf 7969786150348663422988) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260715)) (node (node (lf 1204243) (lf 112155286667292) (lf 1204243) (lf 1204243)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 6789122479731647971354) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 6375858207) (lf 117653515894824) (lf 6375858207) (lf 6375858207)) (node (lf 120410416455883) (lf 9150503904843137646664) (lf 120410416455883) (lf 120410416455883)) (lf 130857655943338) (lf 16643981323)) (node (node (lf 58827831877675) (lf 3892740140) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043744303020015894674) (lf 9150639020528540401750) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 69826438225983) (lf 16643981340))) (node (node (node (lf 106507) (lf 119860995244116) (lf 106507) (lf 106507)) (node (lf 1515577) (lf 918844280247222324) (lf 1515577) (lf 1515577)) (node (lf 122060489244826) (lf 693635711844433940) (lf 122060489244826) (lf 122060489244826)) (lf 3359031)) (node (node (lf 29139004465171) (lf 126450682724380) (lf 29139004465171) (lf 29139004465171)) (node (lf 125908377215173) (lf 8486466144289054965814) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848296484) (lf 7969786163542802956324) (lf 195719848296484) (lf 195719848296484)) (lf 3408231)) (node (node (lf 15100813471) (lf 126450682724392) (lf 15100813471) (lf 15100813471)) (node (lf 1495239061920104516) (lf 8486484168583169130568) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 17114718383) (lf 136347495268363)) (node (node (lf 3288719403) (lf 1026920777309929516) (lf 3288719403) (lf 3288719403)) (node (lf 48934106488855) (lf 9150639026026098540640) (lf 48934106488855) (lf 48934106488855)) (lf 3227907) (lf 17046683688)))) (node (node (node (node (lf 548871) (lf 14630469684) (lf 548871) (lf 548871)) (node (lf 1450033) (lf 981901273039798316) (lf 1450033) (lf 1450033)) (node (lf 9076770979996205891734) (lf 7969660049559096819724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211543)) (node (node (lf 385055) (lf 128657893703776) (lf 385055) (lf 385055)) (node (lf 17114325151) (lf 1035944469373550644) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862863) (lf 7305658332095684329492) (lf 140202833862863) (lf 140202833862863)) (lf 3490121)) (node (node (lf 1269787) (lf 1035937872303685660) (lf 1269787) (lf 1269787)) (node (lf 1035941177416278210) (lf 1053952271081603130) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 131407143526567) (lf 8191183122324250886182) (lf 131407143526567) (lf 131407143526567)) (lf 3408249)) (node (node (lf 55528357437477) (lf 1053952271081603112) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 9371981929517390020684) (lf 14966972619) (lf 14966972619)) (lf 1728691) (lf 1008916277022687304))) (node (node (node (lf 1597603) (lf 128655075131446) (lf 1597603) (lf 1597603)) (node (lf 1387139475112869908) (lf 1144034160575987756) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 123709622509781) (lf 7969714092754625363980) (lf 123709622509781) (lf 123709622509781)) (lf 3277089)) (node (node (lf 2214731789) (lf 3892641820) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 1117015860944044084) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 882786896194338836) (lf 6510338129) (lf 6510338129)) (lf 3424597)) (node (node (lf 1279038238836817932) (lf 1008926169741606940) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646791) (lf 1053965465221333050) (lf 1646791) (lf 1646791)) (node (lf 61030076604459) (lf 882806687403638840) (lf 61030076604459) (lf 61030076604459)) (lf 13422911560)) (node (node (lf 127005875298467) (lf 1117012562409111592) (lf 127005875298467) (lf 127005875298467)) (node (lf 5704933395) (lf 9372062998708729348180) (lf 5704933395) (lf 5704933395)) (lf 17114783975) (lf 360476))) (node (node (node (lf 13221666949) (lf 123158724870216) (lf 13221666949) (lf 13221666949)) (node (lf 105015642841239) (lf 1026920777309929524) (lf 105015642841239) (lf 105015642841239)) (node (lf 1794139) (lf 828739302619283468) (lf 1794139) (lf 1794139)) (lf 3457325)) (node (node (lf 3422740499) (lf 125351036813340) (lf 3422740499) (lf 3422740499)) (node (lf 55531042054213) (lf 8486403093894271664182) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 7969714100451206758426) (lf 15369789635) (lf 15369789635)) (lf 3162463)) (node (node (lf 14966595743) (lf 126450682658856) (lf 14966595743) (lf 14966595743)) (node (lf 129207314784459) (lf 8412670170690432434248) (lf 129207314784459) (lf 129207314784459)) (lf 61030076833871) (lf 3489988619)) (node (node (lf 95668988559498) (lf 117653515960364) (lf 95668988559498) (lf 95668988559498)) (node (lf 1531272257522515988) (lf 8634085152666482901082) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 140204310257855) (lf 12214255656))) (node (node (node (lf 1155211) (lf 128657088397396) (lf 1155211) (lf 1155211)) (node (lf 66524279119913) (lf 1008916274136809524) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826911) (lf 6789122476433113088020) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 116558232961156) (lf 918834384642424860) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377182341) (lf 8412724203990356328502) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909249589412) (lf 828752496758816804) (lf 125909249589412) (lf 125909249589412)) (lf 3391851)) (node (node (lf 2617548835) (lf 954863182198259752) (lf 2617548835) (lf 2617548835)) (node (lf 112713499443340) (lf 8486511190180933402696) (lf 112713499443340) (lf 112713499443340)) (lf 140203773452463) (lf 119852807651339)) (node (node (lf 3154468903) (lf 119852807700524) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 9371999958209550696550) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3449251) (lf 13422362668)))) (node (node (node (node (lf 286739) (lf 15704342580) (lf 286739) (lf 286739)) (node (lf 1369121227842846736) (lf 1053958868151468076) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 53332287348821) (lf 6125012663782550487052) (lf 53332287348821) (lf 53332287348821)) (lf 3326231)) (node (node (lf 1187979) (lf 128658162139236) (lf 1187979) (lf 1187979)) (node (lf 1564857) (lf 1008923970718318644) (lf 1564857) (lf 1564857)) (node (lf 140202699612367) (lf 7231889370199221420052) (lf 140202699612367) (lf 140202699612367)) (lf 3342667)) (node (node (lf 85232590957989897410068490) (lf 981896874993221660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1646665) (lf 1144026463994478650) (lf 1646665) (lf 1646665)) (node (lf 131407143297191) (lf 909818389563260966) (lf 131407143297191) (lf 131407143297191)) (lf 3187075)) (node (node (lf 11074289796) (lf 1026932871938015272) (lf 11074289796) (lf 11074289796)) (node (lf 16040845519) (lf 8634040113371674230868) (lf 16040845519) (lf 16040845519)) (lf 8121147495) (lf 1117009263874179083))) (node (node (node (lf 4630618117) (lf 14227767354) (lf 4630618117) (lf 4630618117)) (node (lf 34638441930791) (lf 1117015860944044076) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930391) (lf 7305649320498383061004) (lf 136904298930391) (lf 136904298930391)) (lf 3162407)) (node (node (lf 5436088337) (lf 117653515862044) (lf 5436088337) (lf 5436088337)) (node (lf 13624713411) (lf 1144040757645852724) (lf 13624713411) (lf 13624713411)) (node (lf 6510288929) (lf 6125012669280108625942) (lf 6510288929) (lf 6510288929)) (lf 3359063)) (node (node (lf 2214846487) (lf 1035951066443415580) (lf 2214846487) (lf 2214846487)) (node (lf 1777865) (lf 1144039658134208570) (lf 1777865) (lf 1777865)) (node (lf 1630361895557480490) (lf 972878680488017976) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 14630469643)) (node (node (lf 126456052433063) (lf 1144037459110920232) (lf 126456052433063) (lf 126456052433063)) (node (lf 14698586323) (lf 8486511197877514797142) (lf 14698586323) (lf 14698586323)) (lf 16577781943) (lf 13422362652))) (node (node (node (lf 581639) (lf 136352864600136) (lf 581639) (lf 581639)) (node (lf 135802505322647) (lf 112155286782004) (lf 135802505322647) (lf 135802505322647)) (node (lf 1558297154224275482) (lf 891789697402585100) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244337)) (node (node (lf 14161191059) (lf 3892740124) (lf 14161191059) (lf 14161191059)) (node (lf 97926681079912863791333380) (lf 7896161326730020814902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15772442819) (lf 6789149504627947126816) (lf 15772442819) (lf 15772442819)) (lf 3514795)) (node (node (lf 12819095703) (lf 100059182432296) (lf 12819095703) (lf 12819095703)) (node (lf 8634058124478226456714) (lf 9371900862525073948744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 110621361574202983892762670) (lf 123151745089547)) (node (node (lf 26941055131685) (lf 126450682724396) (lf 26941055131685) (lf 26941055131685)) (node (lf 118761551708356) (lf 9150639022727563657306) (lf 118761551708356) (lf 118761551708356)) (lf 140204243140798) (lf 14227767336))) (node (node (node (lf 1155085) (lf 123159664394326) (lf 1155085) (lf 1155085)) (node (lf 1414164371814629418) (lf 1144024264971190324) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 7969714097152671875092) (lf 69825364451415) (lf 69825364451415)) (lf 3309887)) (node (node (lf 14228299908) (lf 1026920777309929500) (lf 14228299908) (lf 14228299908)) (node (lf 8412670170696942895236) (lf 9371954895824997842998) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012121219110) (lf 7969885242734605287460) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3285391)) (node (node (lf 11476967587) (lf 109955995090984) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 8486529204579442917448) (lf 1695823) (lf 1695823)) (lf 974947) (lf 1026920777309929483)) (node (node (lf 7449468967) (lf 139646432919596) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415303) (lf 5682263784414951669772) (lf 135804250415303) (lf 135804250415303)) (lf 3244301) (lf 15033172012)))) (node (node (node (node (lf 1138821) (lf 109963377180726) (lf 1138821) (lf 1138821)) (node (lf 3691421747) (lf 1026938369496236076) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 693631313797922828) (lf 66526963769431) (lf 66526963769431)) (lf 3326235)) (node (node (lf 1302667) (lf 136354877866086) (lf 1302667) (lf 1302667)) (node (lf 12819308705) (lf 1144031961552699444) (lf 12819308705) (lf 12819308705)) (node (lf 9371954918371161194702) (lf 792714903646765076) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3178833)) (node (node (lf 119857170497674) (lf 981901273039798300) (lf 119857170497674) (lf 119857170497674)) (node (lf 48933703852101) (lf 1144030862041055290) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040039) (lf 7969885246033140170794) (lf 2040039) (lf 2040039)) (lf 3383707)) (node (node (lf 125355399856260) (lf 1008922871206674472) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396576851988690042896) (lf 8486511196778003169364) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8523800663) (lf 1117015862219309152))) (node (node (node (lf 1155205) (lf 15301640250) (lf 1155205) (lf 1155205)) (node (lf 34638307581975) (lf 1144042956669141036) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762026697) (lf 6789167508031340363788) (lf 136903762026697) (lf 136903762026697)) (lf 3309863)) (node (node (lf 11879456909) (lf 139646432772124) (lf 11879456909) (lf 11879456909)) (node (lf 15235342531) (lf 1008906378532044854) (lf 15235342531) (lf 15235342531)) (node (lf 123709958062240) (lf 7969822184643240591382) (lf 123709958062240) (lf 123709958062240)) (lf 3178841)) (node (node (lf 4228112411) (lf 1117021358502264860) (lf 4228112411) (lf 4228112411)) (node (lf 99740291179273090748661770) (lf 8265060189303468556360) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407411765419) (lf 15301640203)) (node (node (lf 31339370061863) (lf 1053968763756265512) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430134467) (lf 8634103164865969160278) (lf 14430134467) (lf 14430134467)) (lf 16711884985) (lf 15033171996))) (node (node (node (lf 1638532) (lf 125358016593996) (lf 1638532) (lf 1638532)) (node (lf 9076653869361651925142) (lf 123151745237044) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066907) (lf 6125012668180596998164) (lf 122610245066907) (lf 122610245066907)) (lf 3424565)) (node (node (lf 12013756563) (lf 117653515960348) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 9150539923744552026166) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542276) (lf 7231889378995314442276) (lf 195719848542276) (lf 195719848542276)) (lf 3457381)) (node (node (lf 1297054836638056464) (lf 116553870114856) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 44535388921925) (lf 8634040106774604464200) (lf 44535388921925) (lf 44535388921925)) (lf 16040943791) (lf 139646432772107)) (node (node (lf 1351106279510458404) (lf 954863182198259756) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 118761551593620) (lf 9150612004428334268512) (lf 118761551593620) (lf 118761551593620)) (lf 1040481) (lf 15301640232))) (node (node (node (lf 81000834017446539126980612) (lf 136353804124246) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823216705591) (lf 1026932871938015284) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658223678075989245982) (lf 6789140490831622602772) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342661)) (node (node (lf 10256777044239291965446) (lf 125351036928028) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 56629748359235) (lf 9150639002936354357302) (lf 56629748359235) (lf 56629748359235)) (node (lf 15504007367) (lf 7231889380094826070054) (lf 15504007367) (lf 15504007367)) (lf 3359091)) (node (node (lf 12013854883) (lf 136347495383080) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 8634112164368642523208) (lf 7449747535) (lf 7449747535)) (lf 811059) (lf 136347495383051)) (node (node (lf 12819243183) (lf 981894675969933356) (lf 12819243183) (lf 12819243183)) (node (lf 118211661586583) (lf 6272559594774731063308) (lf 118211661586583) (lf 118211661586583)) (lf 3211535) (lf 16643981356))))) (node (node (node (node (node (lf 155653) (lf 13690830900) (lf 155653) (lf 155653)) (node (lf 12819226791) (lf 1117002666804314156) (lf 12819226791) (lf 12819226791)) (node (lf 9076798002144061571270) (lf 7305577262904345001996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3195157)) (node (node (lf 112159649513604) (lf 139652607492186) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819292319) (lf 981901273039798324) (lf 12819292319) (lf 12819292319)) (node (lf 123710025162959) (lf 6494001592850987663380) (lf 123710025162959) (lf 123710025162959)) (lf 3293511)) (node (node (lf 117658348609682) (lf 981894675969933340) (lf 117658348609682) (lf 117658348609682)) (node (lf 98531217821735768159698950) (lf 1008916274136809530) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 7453313359374526644262) (lf 16577781959) (lf 16577781959)) (lf 3539315)) (node (node (lf 1351717) (lf 1008916274136809512) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 9371900864724097204300) (lf 7449731143) (lf 7449731143)) (lf 2023603) (lf 963880277192015879))) (node (node (node (lf 1335435) (lf 123157516910646) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 1035947767908483116) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769417) (lf 7231844329804901122060) (lf 66526963769417) (lf 66526963769417)) (lf 3178785)) (node (node (lf 1695919) (lf 2953117724) (lf 1695919) (lf 1695919)) (node (lf 12416589985) (lf 1144034160575987764) (lf 12416589985) (lf 12416589985)) (node (lf 9371950412022486253726) (lf 7969822183543728963604) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3342673)) (node (node (lf 18143888187405) (lf 1008923970718318620) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490512069) (lf 1026940568519524410) (lf 13490512069) (lf 13490512069)) (node (lf 2040009) (lf 7969849224932702535736) (lf 2040009) (lf 2040009)) (lf 1138740)) (node (node (lf 88859811084653856798556166) (lf 1117010363385823272) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839167571) (lf 9371981933915436531796) (lf 5839167571) (lf 5839167571)) (lf 16712130791) (lf 1117021358502264843))) (node (node (node (lf 11074117765) (lf 112163608428616) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091735) (lf 963870381587218484) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117012018962530504) (lf 7010591487311040937996) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3309867)) (node (node (lf 1543675923) (lf 116553870049308) (lf 1543675923) (lf 1543675923)) (node (lf 55530505150531) (lf 8043681236124437119030) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181492323) (lf 7231844337501482516506) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 10805829787) (lf 119852807585832) (lf 10805829787) (lf 10805829787)) (node (lf 129206509478091) (lf 7896161336625625464904) (lf 129206509478091) (lf 129206509478091)) (lf 129207784521898) (lf 16644137080)) (node (node (lf 90067113590792198824411146) (lf 109955995041836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1744981) (lf 9372062999808240975958) (lf 1744981) (lf 1744981)) (lf 14093884494345342271550) (lf 17046683676))) (node (node (node (lf 221195) (lf 123159530176596) (lf 221195) (lf 221195)) (node (lf 31339772813353) (lf 954873077803057204) (lf 31339772813353) (lf 31339772813353)) (node (lf 122060489179290) (lf 7969687075554907602964) (lf 122060489179290) (lf 122060489179290)) (lf 3359035)) (node (node (lf 46732801187861) (lf 139646432870428) (lf 46732801187861) (lf 46732801187861)) (node (lf 125908377247941) (lf 9150548930943806783542) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789637) (lf 7010591500505180471332) (lf 15369789637) (lf 15369789637)) (lf 3424615)) (node (node (lf 15100813457) (lf 139646432870440) (lf 15100813457) (lf 15100813457)) (node (lf 1495237412451287052) (lf 8634058121173113978952) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 140203773485287) (lf 100059182432267)) (node (node (lf 3288719399) (lf 109955995090988) (lf 3288719399) (lf 3288719399)) (node (lf 47834326425623) (lf 9371999954911015813216) (lf 47834326425623) (lf 47834326425623)) (lf 3260675) (lf 426028)))) (node (node (node (node (lf 155659) (lf 15033172020) (lf 155659) (lf 155659)) (node (lf 11215841098488869093392) (lf 1008922871206674476) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798002144061472918) (lf 8191020978444014092300) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3227927)) (node (node (lf 647199) (lf 136354475212896) (lf 647199) (lf 647199)) (node (lf 140200551833775) (lf 1117009263874179124) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 747678907372978196) (lf 140202833862815) (lf 140202833862815)) (lf 3162443)) (node (node (lf 50031738724379) (lf 1053952271081603100) (lf 50031738724379) (lf 50031738724379)) (node (lf 1035945575462789314) (lf 1117002666804314170) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 127008828350631) (lf 8781478932684030279718) (lf 127008828350631) (lf 127008828350631)) (lf 3449251)) (node (node (lf 55528894308389) (lf 1117002666804314152) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040714443) (lf 8265105231896812109908) (lf 16040714443) (lf 16040714443)) (lf 135255098540210) (lf 1117002668079775816))) (node (node (node (lf 873787397950750852) (lf 136351656640566) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1387137825643986964) (lf 1026943867054456876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441764553) (lf 6125057699778824273932) (lf 119311441764553) (lf 119311441764553)) (lf 3293473)) (node (node (lf 3288473613) (lf 109955994943516) (lf 3288473613) (lf 3288473613)) (node (lf 5033730115) (lf 1144037459110920244) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7969885233938512265236) (lf 53332689952801) (lf 53332689952801)) (lf 3473749)) (node (node (lf 1279039888305586188) (lf 1035947767908483100) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14564270277) (lf 1144037459110920250) (lf 14564270277) (lf 14564270277)) (node (lf 1630363545429098570) (lf 7969876246530466807864) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 14227767307)) (node (node (lf 100067236438178) (lf 1026943867054456872) (lf 100067236438178) (lf 100067236438178)) (node (lf 6107619411) (lf 8412697199984778100822) (lf 6107619411) (lf 6107619411)) (lf 17114783959) (lf 426012))) (node (node (node (lf 13221798021) (lf 125357748158536) (lf 13221798021) (lf 13221798021)) (node (lf 100617327796375) (lf 1035927976698888244) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909840411) (lf 7969822179145682452492) (lf 52232909840411) (lf 52232909840411)) (lf 3522861)) (node (node (lf 10134659219) (lf 128649974349852) (lf 10134659219) (lf 10134659219)) (node (lf 55531042086981) (lf 8633977046484216512566) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 6272631660065350516762) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 10671579287) (lf 128649974349864) (lf 10671579287) (lf 10671579287)) (node (lf 129207314800843) (lf 8486457146985404858440) (lf 129207314800843) (lf 129207314800843)) (lf 61030076833839) (lf 100059182333963)) (node (node (lf 1053937981793255562) (lf 119852807651372) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1531270608053633044) (lf 9150593986731289870426) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 140203773386943) (lf 475176))) (node (node (node (lf 1269899) (lf 136353669906516) (lf 1269899) (lf 1269899)) (node (lf 16711622839) (lf 1026930672914726964) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 7231844334202947633172) (lf 53332690034775) (lf 53332690034775)) (lf 3506491)) (node (node (lf 14228299922) (lf 954863182198259740) (lf 14228299922) (lf 14228299922)) (node (lf 8412670172896167502018) (lf 8486511180285328752694) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 7969822192339821985828) (lf 1892455) (lf 1892455)) (lf 3441003)) (node (node (lf 2885984291) (lf 1008906378532012072) (lf 2885984291) (lf 2885984291)) (node (lf 13758972044) (lf 8634085142770878251080) (lf 13758972044) (lf 13758972044)) (lf 9372022478413690945710) (lf 125351036878859)) (node (node (lf 4228243499) (lf 123151745237036) (lf 4228243499) (lf 4228243499)) (node (lf 122610110882003) (lf 9372063008604333998182) (lf 122610110882003) (lf 122610110882003)) (lf 3383707) (lf 14227767340)))) (node (node (node (node (lf 548883) (lf 16643981364) (lf 548883) (lf 548883)) (node (lf 1450159) (lf 1117009263874179116) (lf 1450159) (lf 1450159)) (node (lf 48934106603593) (lf 6789095450437302304780) (lf 48934106603593) (lf 48934106603593)) (lf 3162395)) (node (node (lf 1302673) (lf 136354743648356) (lf 1302673) (lf 1302673)) (node (lf 1564849) (lf 1026938369496236084) (lf 1564849) (lf 1564849)) (node (lf 140202699612319) (lf 765693305882492948) (lf 140202699612319) (lf 140202699612319)) (lf 3391821)) (node (node (lf 86871821664394) (lf 1008918473160097820) (lf 86871821664394) (lf 86871821664394)) (node (lf 44535120453701) (lf 963886874261880890) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805189808295) (lf 6789194546121779052586) (lf 135805189808295) (lf 135805189808295)) (lf 3219847)) (node (node (lf 15302172834) (lf 1117004865827602472) (lf 15302172834) (lf 15302172834)) (node (lf 53331750395977) (lf 9150548947436481200212) (lf 53331750395977) (lf 53331750395977)) (lf 8121147479) (lf 1026940568519524363))) (node (node (node (lf 2483200005) (lf 14362001466) (lf 2483200005) (lf 2483200005)) (node (lf 34638441930775) (lf 1144037459110920236) (lf 34638441930775) (lf 34638441930775)) (node (lf 136903762043081) (lf 7969732107153134878732) (lf 136903762043081) (lf 136903762043081)) (lf 3211559)) (node (node (lf 5436219409) (lf 123151745089564) (lf 5436219409) (lf 5436219409)) (node (lf 15235326147) (lf 1144050653250650164) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 6125039690877872898070) (lf 123710025179297) (lf 123710025179297)) (lf 3408215)) (node (node (lf 4228128799) (lf 1053965465221333020) (lf 4228128799) (lf 4228128799)) (node (lf 1663051) (lf 7822338331533634011208) (lf 1663051) (lf 1663051)) (node (lf 13355938164155175485482) (lf 8191327247407931654200) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 15033171975)) (node (node (lf 1035927981531652258) (lf 1035953265466703912) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295916739) (lf 8634085150467459645526) (lf 14295916739) (lf 14295916739)) (lf 16577650871) (lf 14227767324))) (node (node (node (lf 1179780) (lf 139651399532616) (lf 1179780) (lf 1179780)) (node (lf 135801968320663) (lf 116553870164020) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558297154224209946) (lf 7305586274501646270484) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309873)) (node (node (lf 10403111059) (lf 109955995041820) (lf 10403111059) (lf 10403111059)) (node (lf 117111478853827) (lf 8265096208204882935862) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442787) (lf 6789149506826970382372) (lf 15772442787) (lf 15772442787)) (lf 3375461)) (node (node (lf 14966579351) (lf 3892740136) (lf 14966579351) (lf 14966579351)) (node (lf 8634058123378647646346) (lf 8043744296414825070664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16040943847) (lf 125351036780555)) (node (node (lf 26941055131661) (lf 139646432870444) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761551708308) (lf 9372063002007264231514) (lf 118761551708308) (lf 118761551708308)) (lf 140203706269886) (lf 14362001448))) (node (node (node (lf 42334217805837) (lf 125358687682646) (lf 42334217805837) (lf 42334217805837)) (node (lf 1414164371814629402) (lf 954875276826345524) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 105784551419033653416149022) (lf 6125057704176870785044) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3350935)) (node (node (lf 10256632915856606773254) (lf 1035927976698888220) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8412670172895966150788) (lf 8486529194683838267446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400238163494748198) (lf 8191246171619522560036) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309935)) (node (node (lf 12013838499) (lf 116553870164008) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 8634103157169387765832) (lf 5436465227) (lf 5436465227)) (lf 974931) (lf 109960491499578)) (node (node (lf 7449600047) (lf 918844280247222316) (lf 7449600047) (lf 7449600047)) (node (lf 119311441649815) (lf 5903624713299868942348) (lf 119311441649815) (lf 119311441649815)) (lf 3260685) (lf 15301640236)))) (node (node (node (node (lf 1204357) (lf 112162400469046) (lf 1204357) (lf 1204357)) (node (lf 3959857203) (lf 1035945568885194796) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 7969687071156861091852) (lf 66526426882121) (lf 66526426882121)) (lf 3375389)) (node (node (lf 1433739) (lf 139653412798566) (lf 1433739) (lf 1433739)) (node (lf 12819243169) (lf 1008926169741606964) (lf 12819243169) (lf 12819243169)) (node (lf 8265145767599913156766) (lf 7969786154746709934100) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211601)) (node (node (lf 981871590588432522) (lf 1008922871206674460) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12101460473106039095364) (lf 1008923970718318650) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892553) (lf 7010591507102250238000) (lf 1892553) (lf 1892553)) (lf 3441023)) (node (node (lf 15302172804) (lf 1026937269984591912) (lf 15302172804) (lf 15302172804)) (node (lf 12396644407632502292496) (lf 8634085149367948017748) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7986798679) (lf 1144037459110920203))) (node (node (node (lf 1220741) (lf 15435874362) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855654) (lf 100059450884148) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136904298930377) (lf 7453250294686092181516) (lf 136904298930377) (lf 136904298930377)) (lf 3326247)) (node (node (lf 1319057) (lf 3490021404) (lf 1319057) (lf 1319057)) (node (lf 14161633475) (lf 1026920777309962294) (lf 14161633475) (lf 14161633475)) (node (lf 15101264032) (lf 7969849206241004863510) (lf 15101264032) (lf 15101264032)) (lf 3227993)) (node (node (lf 6375596059) (lf 109955994976296) (lf 6375596059) (lf 6375596059)) (node (lf 99740291233317385855918090) (lf 8412634141893413404744) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 129207851638955) (lf 15301959780)) (node (node (lf 31339370061861) (lf 1144040757645852712) (lf 31339370061861) (lf 31339370061861)) (node (lf 14430134419) (lf 8634112172065223917654) (lf 14430134419) (lf 14430134419)) (lf 136905708208312) (lf 15301640220))) (node (node (node (lf 1638544) (lf 136353133035596) (lf 1638544) (lf 1638544)) (node (lf 9076626847213796245654) (lf 125351036928052) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245001371) (lf 6789095454835348815892) (lf 122610245001371) (lf 122610245001371)) (lf 3473717)) (node (node (lf 14161240211) (lf 119852807651356) (lf 14161240211) (lf 14161240211)) (node (lf 117111747322053) (lf 9371900852629469298742) (lf 117111747322053) (lf 117111747322053)) (node (lf 195719848542244) (lf 7969759141945038684196) (lf 195719848542244) (lf 195719848542244)) (lf 3506533)) (node (node (lf 10625756950164884652048) (lf 117653515960360) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388921869) (lf 9150548940839411433544) (lf 44535388921869) (lf 44535388921869)) (lf 17114718439) (lf 3892674571)) (node (node (lf 1351104630041640972) (lf 963870381587218476) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761367) (lf 9371972933313251541088) (lf 1761367) (lf 1761367)) (lf 991329) (lf 15435874344))) (node (node (node (lf 112709673787525) (lf 139652339056726) (lf 112709673787525) (lf 112709673787525)) (node (lf 11732412989545260630046) (lf 1035940071326974004) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 7231862348601457147924) (lf 123710025195735) (lf 123710025195735)) (lf 3162439)) (node (node (lf 84023517546408279781031942) (lf 139646432919580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 56630687899719) (lf 918844280247222330) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007335) (lf 6789194543922755797030) (lf 15504007335) (lf 15504007335)) (lf 3391859)) (node (node (lf 15235080355) (lf 918844280247222312) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 9371981927318366765128) (lf 5302214727) (lf 5302214727)) (lf 679987) (lf 139646432919563)) (node (node (lf 16040468655) (lf 1008916274136809516) (lf 16040468655) (lf 16040468655)) (node (lf 135804653068487) (lf 6493920523659648335884) (lf 135804653068487) (lf 135804653068487)) (lf 3244303) (lf 17046683692))))) (node (node (node (node (node (lf 286725) (lf 14227767348) (lf 286725) (lf 286725)) (node (lf 16040452263) (lf 1117004865827602476) (lf 16040452263) (lf 16040452263)) (node (lf 8191327264458147414166) (lf 7453151215494289850380) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227925)) (node (node (lf 385041) (lf 125359358771296) (lf 385041) (lf 385041)) (node (lf 17114325175) (lf 1008922871206674484) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862871) (lf 6789149498030877360148) (lf 140202833862871) (lf 140202833862871)) (lf 3342663)) (node (node (lf 117659959279767) (lf 1008916274136809500) (lf 117659959279767) (lf 117659959279767)) (node (lf 118211393167559) (lf 1026930672914726970) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 828753596270444582) (lf 15503777959) (lf 15503777959)) (lf 3252619)) (node (node (lf 29139809902627) (lf 1026930672914726952) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449862223) (lf 8412724216084984234060) (lf 7449862223) (lf 7449862223)) (lf 1859795) (lf 981894679258415176))) (node (node (node (lf 1335443) (lf 125356540198966) (lf 1335443) (lf 1335443)) (node (lf 100067571941522) (lf 1053962166686400556) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691792317210438565960) (lf 7305631306099873546252) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211553)) (node (node (lf 927837191354318986) (lf 3489988636) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 104465954111648) (lf 1026943867054456884) (lf 104465954111648) (lf 104465954111648)) (node (lf 1843297) (lf 7969849205141493235732) (lf 1843297) (lf 1843297)) (lf 3375445)) (node (node (lf 1279039888305635348) (lf 1026938369496236060) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14564270279) (lf 1117012562409111610) (lf 14564270279) (lf 14564270279)) (node (lf 136354878750920) (lf 8781505964177399201848) (lf 136354878750920) (lf 136354878750920)) (lf 475147)) (node (node (lf 88859811120685952419553286) (lf 1026940568519524392) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 9150639019429028773972) (lf 6107603027) (lf 6107603027)) (lf 16712130775) (lf 1117021359777448042))) (node (node (node (lf 13221601413) (lf 116561655005256) (lf 13221601413) (lf 13221601413)) (node (lf 101717107859607) (lf 981884780365135924) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454570696) (lf 7231952416195958210572) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3375405)) (node (node (lf 1812111379) (lf 117653515894812) (lf 1812111379) (lf 1812111379)) (node (lf 46734412161093) (lf 8265042165009354391606) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 7305631313796454940698) (lf 15504023779) (lf 15504023779)) (lf 3490139)) (node (node (lf 10805829783) (lf 123151745122344) (lf 10805829783) (lf 10805829783)) (node (lf 120410282221763) (lf 8043735289215570313288) (lf 120410282221763) (lf 120410282221763)) (lf 1957999) (lf 136347495137291)) (node (node (lf 90068884478223274941366282) (lf 112155286732844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972254741) (lf 8412724223781565628506) (lf 48933972254741) (lf 48933972254741)) (lf 140204310388959) (lf 360488))) (node (node (node (lf 352267) (lf 125358553464916) (lf 352267) (lf 352267)) (node (lf 66524279136309) (lf 963880277192015924) (lf 66524279136309) (lf 66524279136309)) (node (lf 120410617757850) (lf 6051252713483388846100) (lf 120410617757850) (lf 120410617757850)) (lf 3391803)) (node (node (lf 10182981046450943836164) (lf 100059450884124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111747289221) (lf 9371909859828724056118) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789605) (lf 7231952429390097743908) (lf 15369789605) (lf 15369789605)) (lf 3457383)) (node (node (lf 123156108132496) (lf 100059450884136) (lf 123156108132496) (lf 123156108132496)) (node (lf 1495239061920055308) (lf 9150566955237920948296) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 140203773485263) (lf 3892740107)) (node (node (lf 4228259887) (lf 112155286781996) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 9372063005305799114848) (lf 52232641372183) (lf 52232641372183)) (lf 3318163) (lf 12214255660)))) (node (node (node (node (lf 286731) (lf 15301640244) (lf 286731) (lf 286731)) (node (lf 11215841098488869093392) (lf 1026937269984591916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9076798001593970114710) (lf 8781316788803793485836) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3277079)) (node (node (lf 647215) (lf 139653010145376) (lf 647215) (lf 647215)) (node (lf 140200551833759) (lf 1144030862041055284) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612375) (lf 7969741118750436147220) (lf 140202699612375) (lf 140202699612375)) (lf 3195211)) (node (node (lf 50031738740763) (lf 1117002666804314140) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035945575865450695) (lf 1008918473160097850) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 135805726941383) (lf 7969849215037097885734) (lf 135805726941383) (lf 135805726941383)) (lf 3473785)) (node (node (lf 55528894341157) (lf 1144024264971190312) (lf 55528894341157) (lf 55528894341157)) (node (lf 14966972615) (lf 8412679184486756958292) (lf 14966972615) (lf 14966972615)) (lf 2023543) (lf 1117004865827602443))) (node (node (node (lf 1409392645) (lf 139650191573046) (lf 1409392645) (lf 1409392645)) (node (lf 1387139475112755220) (lf 1035951066443415596) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 136903762043093) (lf 6789140486433576091660) (lf 136903762043093) (lf 136903762043093)) (lf 3326241)) (node (node (lf 5435957261) (lf 112155286634524) (lf 5435957261) (lf 5435957261)) (node (lf 5033746499) (lf 1035953265466703924) (lf 5033746499) (lf 5033746499)) (node (lf 6510288977) (lf 909808493958610964) (lf 6510288977) (lf 6510288977)) (lf 3490133)) (node (node (lf 1302559) (lf 1117012562409111580) (lf 1302559) (lf 1302559)) (node (lf 14564270277) (lf 1035953265466703930) (lf 14564270277) (lf 14564270277)) (node (lf 1630363545429098538) (lf 7969885253729721565240) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 14362001419)) (node (node (lf 126455515504802) (lf 1035951066443415592) (lf 126455515504802) (lf 126455515504802)) (node (lf 6107586579) (lf 9150566962934502342742) (lf 6107586579) (lf 6107586579)) (lf 17114783927) (lf 12214255644))) (node (node (node (lf 188423) (lf 126457259802696) (lf 188423) (lf 188423)) (node (lf 105015642742935) (lf 1144014369366392884) (lf 105015642742935) (lf 105015642742935)) (node (lf 50033349713947) (lf 8781478918390379118604) (lf 50033349713947) (lf 50033349713947)) (lf 3178801)) (node (node (lf 10403094675) (lf 139646432804892) (lf 10403094675) (lf 10403094675)) (node (lf 55530505150469) (lf 9150485880549023481910) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772475619) (lf 6789149501329412243482) (lf 15772475619) (lf 15772475619)) (lf 3318163)) (node (node (lf 12819095707) (lf 136347495268392) (lf 12819095707) (lf 12819095707)) (node (lf 8043708269824413548682) (lf 8634031099575349706824) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13503516619794991923246) (lf 3892641803)) (node (node (lf 128654538793098) (lf 123151745187884) (lf 128654538793098) (lf 128654538793098)) (node (lf 1531272257522401300) (lf 9371954915616207143002) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 140204243271902) (lf 13422362664))) (node (node (node (lf 1400971) (lf 139652204838996) (lf 1400971) (lf 1400971)) (node (lf 16644513974) (lf 1035937872303685684) (lf 16644513974) (lf 16644513974)) (node (lf 69825498701915) (lf 7305631310497920057364) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 116558232961156) (lf 963870381587218460) (lf 116558232961156) (lf 116558232961156)) (node (lf 7822338331541218279556) (lf 8634085132875273601078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 8191183121224739258404) (lf 61029808136231) (lf 61029808136231)) (lf 3457387)) (node (node (lf 2886000675) (lf 1026920777309929512) (lf 2886000675) (lf 2886000675)) (node (lf 112713499443340) (lf 9150593976835685220424) (lf 112713499443340) (lf 112713499443340)) (lf 1958065) (lf 136347495333899)) (node (node (lf 7449468971) (lf 125351036928044) (lf 7449468971) (lf 7449468971)) (node (lf 122610110881991) (lf 9372063010803357253738) (lf 122610110881991) (lf 122610110881991)) (lf 3178765) (lf 14362001452)))) (node (node (node (node (lf 548899) (lf 17046683700) (lf 548899) (lf 548899)) (node (lf 1450129) (lf 1144030862041055276) (lf 1450129) (lf 1450129)) (node (lf 66526426882133) (lf 7231817308207136849932) (lf 66526426882133) (lf 66526426882133)) (lf 3195163)) (node (node (lf 1433745) (lf 139653278580836) (lf 1433745) (lf 1433745)) (node (lf 1564833) (lf 1035945568885194804) (lf 1564833) (lf 1564833)) (node (lf 140202699579599) (lf 7969759133148945661972) (lf 140202699579599) (lf 140202699579599)) (lf 3457357)) (node (node (lf 981871590588432522) (lf 1117004865827602460) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 48933166964805) (lf 1008922871206674490) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870067985174806694) (lf 7969786166841337839658) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 125355399856260) (lf 963886874261880872) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535388905489) (lf 9150566961834990714964) (lf 44535388905489) (lf 44535388905489)) (lf 8121147447) (lf 1117012563684425818))) (node (node (node (lf 4630683653) (lf 14630469690) (lf 4630683653) (lf 4630683653)) (node (lf 31339772698647) (lf 1144039658134208556) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 6789149493632830849036) (lf 123709622493385) (lf 123709622493385)) (lf 3227943)) (node (node (lf 1187981) (lf 125351036780572) (lf 1187981) (lf 1187981)) (node (lf 13624729795) (lf 900819985864540214) (lf 13624729795) (lf 13624729795)) (node (lf 15101313240) (lf 6789149499130388987926) (lf 15101313240) (lf 15101313240)) (lf 3424599)) (node (node (lf 6375612447) (lf 1117015860944044060) (lf 6375612447) (lf 6375612447)) (node (lf 58829979623499) (lf 7896125307828606435400) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411962059) (lf 972885277557784644) (lf 131407411962059) (lf 131407411962059)) (lf 15033171979)) (node (node (lf 26940786663461) (lf 1053967664244621352) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 9150593984532266614870) (lf 14295916691) (lf 14295916691)) (lf 2039929) (lf 14362001436))) (node (node (node (lf 13422952580) (lf 116561923440716) (lf 13422952580) (lf 13422952580)) (node (lf 7010591510958326464662) (lf 117653516009524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 7969669061156398088212) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375413)) (node (node (lf 12013723795) (lf 112155286732828) (lf 12013723795) (lf 12013723795)) (node (lf 117111747289283) (lf 8412670160794827784246) (lf 117111747289283) (lf 117111747289283)) (node (lf 8634112179769926238370) (lf 7969741127546529169444) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845)) (node (node (lf 14966841503) (lf 109955995041832) (lf 14966841503) (lf 14966841503)) (node (lf 8634058124478159274122) (lf 8265105225299742343240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114718443) (lf 136347495235595)) (node (node (lf 24741897609229) (lf 100059450884140) (lf 24741897609229) (lf 24741897609229)) (node (lf 972894631594852500) (lf 8486529217773582450784) (lf 972894631594852500) (lf 972894631594852500)) (lf 1148553160883421374) (lf 14630469672))) (node (node (node (lf 80999653353768227677749252) (lf 126458199326806) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1414162721943142426) (lf 963882476215304244) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105785658228184424664121374) (lf 6272631656766815633428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3547567)) (node (node (lf 10256777031044682629126) (lf 109955995090972) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8412670172896167501956) (lf 9150620988537844842550) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012120989734) (lf 909817290051633188) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3342703)) (node (node (lf 15235063971) (lf 123151745237032) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 9150611991234194735176) (lf 5436465223) (lf 5436465223)) (lf 974899) (lf 125351036928011)) (node (node (lf 11879702699) (lf 954873077803057196) (lf 11879702699) (lf 11879702699)) (node (lf 122609976631495) (lf 6051198665889813790732) (lf 122609976631495) (lf 122609976631495)) (lf 3326221) (lf 15435874348)))) (node (node (node (node (lf 1335429) (lf 116560447045686) (lf 1335429) (lf 1335429)) (node (lf 3557187603) (lf 1117010363385823276) (lf 3557187603) (lf 3557187603)) (node (lf 53332287332425) (lf 6051252709085342334988) (lf 53332287332425) (lf 53332287332425)) (lf 3391773)) (node (node (lf 1695883) (lf 136355146301546) (lf 1695883) (lf 1695883)) (node (lf 1515697) (lf 1026940568519524404) (lf 1515697) (lf 1515697)) (node (lf 9371954918371161194654) (lf 7231952420594004721684) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3244369)) (node (node (lf 18143888236565) (lf 1026937269984591900) (lf 18143888236565) (lf 18143888236565)) (node (lf 1477229061188665412) (lf 1026938369496236090) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 16711999689) (lf 7969822198936891752496) (lf 16711999689) (lf 16711999689)) (lf 229387)) (node (node (lf 56628540153895) (lf 1035944469373550632) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396644407632502259728) (lf 9150593983432754987092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 7986798647) (lf 1053967664244621323))) (node (node (node (lf 1351813) (lf 15704342586) (lf 1351813) (lf 1351813)) (node (lf 93696104703966975552176150) (lf 900819985864507444) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9150593986187843240136) (lf 7969759128750899150860) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3457321)) (node (node (lf 1450129) (lf 100059182366748) (lf 1450129) (lf 1450129)) (node (lf 15235375299) (lf 7527172402059630149686) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 6051252716781923729434) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 4228112407) (lf 112155286667304) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385788735498) (lf 8486421118188385828936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 130857656139978) (lf 15435874315)) (node (node (lf 1333096278779019300) (lf 1117021358502264872) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 14698569923) (lf 9150621006130030886998) (lf 14698569923) (lf 14698569923)) (lf 2089087) (lf 15435874332))) (node (node (node (lf 13422952580) (lf 139651667968076) (lf 13422952580) (lf 13422952580)) (node (lf 9076653869361651826838) (lf 128649974464564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 7231817312605183361044) (lf 120410684874907) (lf 120410684874907)) (lf 3506485)) (node (node (lf 7748434236364146507923) (lf 123151745187868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907840344261) (lf 8265105215404137693238) (lf 125907840344261) (lf 125907840344261)) (node (lf 1603336999258325028) (lf 6789194542823244169252) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 10625756950164884652048) (lf 119852807651368) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 42336231399437) (lf 8265123239698251857992) (lf 42336231399437) (lf 42336231399437)) (lf 16040911023) (lf 116553870049291)) (node (node (lf 1351106279510409228) (lf 981884780365135916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775721031) (lf 8634112177562782056544) (lf 52232775721031) (lf 52232775721031)) (lf 3187075) (lf 15704342568))) (node (node (node (lf 79174300680324) (lf 123159932829786) (lf 79174300680324) (lf 79174300680324)) (node (lf 11732696719070832476190) (lf 1117004865827602484) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025195727) (lf 7305649324896429572116) (lf 123710025195727) (lf 123710025195727)) (lf 3211591)) (node (node (lf 118209782145171) (lf 918844280247222300) (lf 118209782145171) (lf 118209782145171)) (node (lf 98530627489893313900199942) (lf 954873077803057210) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 7010591501604692099110) (lf 16577847527) (lf 16577847527)) (lf 3424627)) (node (node (lf 12013887651) (lf 954873077803057192) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 9150639012831959007304) (lf 6375989323) (lf 6375989323)) (lf 1666396739890462770) (lf 918844280247222279)) (node (node (lf 11745452199) (lf 1026930672914726956) (lf 11745452199) (lf 11745452199)) (node (lf 122609976533143) (lf 6789068428839538032652) (lf 122609976533143) (lf 122609976533143)) (lf 3260687) (lf 12214255668))))) (node (node (node (node (node (lf 548869) (lf 14362001460) (lf 548869) (lf 548869)) (node (lf 16040583343) (lf 963886874261880876) (lf 16040583343) (lf 16040583343)) (node (lf 9076798002144061571222) (lf 666609716033650700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162391)) (node (node (lf 385035) (lf 126458870415456) (lf 385035) (lf 385035)) (node (lf 17114325167) (lf 1026937269984591924) (lf 17114325167) (lf 17114325167)) (node (lf 123710025162911) (lf 7231871355800711905300) (lf 123710025162911) (lf 123710025162911)) (lf 3457353)) (node (node (lf 963870386419851410) (lf 1026930672914726940) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 963883583378350274) (lf 1035937872303685690) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 131407143526599) (lf 7969822193439333613606) (lf 131407143526599) (lf 131407143526599)) (lf 3375481)) (node (node (lf 29140078370853) (lf 1035937872303685672) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 8486511192379956658252) (lf 13893198023) (lf 13893198023)) (lf 1859763) (lf 1008916274136809479))) (node (node (node (lf 1597587) (lf 126456051843126) (lf 1597587) (lf 1597587)) (node (lf 1387139475112869924) (lf 1117012562409111596) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12691900407449987498056) (lf 720652911562194956) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3244321)) (node (node (lf 1187857) (lf 100059182333980) (lf 1187857) (lf 1187857)) (node (lf 1597507) (lf 1035951066443415604) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 7453367392674450538516) (lf 53332690018385) (lf 53332690018385)) (lf 3391829)) (node (node (lf 1279039888305635340) (lf 1144031961552699420) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14564270279) (lf 1026943867054456890) (lf 14564270279) (lf 14564270279)) (node (lf 1925227) (lf 7453367412465659838520) (lf 1925227) (lf 1925227)) (lf 1138746)) (node (node (lf 88859811120685952352403462) (lf 1053962166686400552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704933443) (lf 9371999948313946046548) (lf 5704933443) (lf 5704933443)) (lf 16712130743) (lf 327708))) (node (node (node (lf 11074183301) (lf 117661166649416) (lf 11074183301) (lf 11074183301)) (node (lf 105015642841255) (lf 1008906378532012084) (lf 105015642841255) (lf 105015642841255)) (node (lf 1117015867454554312) (lf 7453313345080875483148) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3391789)) (node (node (lf 1812127763) (lf 123151745122332) (lf 1812127763) (lf 1812127763)) (node (lf 55530505183301) (lf 8412616117599299239990) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772459235) (lf 720660608143589402) (lf 15772459235) (lf 15772459235)) (lf 3539291)) (node (node (lf 12819112095) (lf 125351036813352) (lf 12819112095) (lf 12819112095)) (node (lf 129206375243971) (lf 8265096218100487585864) (lf 129206375243971) (lf 129206375243971)) (lf 69826438324327) (lf 2953117707)) (node (node (lf 90068884532267569981440010) (lf 116553870114860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522516036) (lf 8486511200076538052698) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 140204310388927) (lf 426024))) (node (node (node (lf 614411) (lf 126458065109076) (lf 614411) (lf 614411)) (node (lf 66524279136297) (lf 981894675969933364) (lf 66524279136297) (lf 66524279136297)) (node (lf 999919527894007962) (lf 6125039689778361270292) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440955)) (node (node (lf 10000416900) (lf 900819985864507420) (lf 10000416900) (lf 10000416900)) (node (lf 125907840311429) (lf 9150566945342316298294) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 7305739405685070168100) (lf 15369543845) (lf 15369543845)) (lf 3359083)) (node (node (lf 1335331) (lf 900819985864507432) (lf 1335331) (lf 1335331)) (node (lf 13758972100) (lf 8412724213885960978504) (lf 13758972100) (lf 13758972100)) (lf 140203773452495) (lf 117653515960331)) (node (node (lf 7449485359) (lf 116553870164012) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151174) (lf 9372063007504822370404) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326211) (lf 475180)))) (node (node (node (node (lf 548875) (lf 15435874356) (lf 548875) (lf 548875)) (node (lf 1369121227842879504) (lf 1035944469373550636) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1777753) (lf 6051225687487578062860) (lf 1777753) (lf 1777753)) (lf 3293463)) (node (node (lf 81605370723245044590002182) (lf 126459138850916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1144019320927797406) (lf 981902372551442484) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 122610245099679) (lf 6494019607249497178132) (lf 122610245099679) (lf 122610245099679)) (lf 3244363)) (node (node (lf 85232590831888008332066826) (lf 1144024264971190300) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035945575865442498) (lf 1026932871938015290) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 135805726941351) (lf 7453367402570055188518) (lf 135805726941351) (lf 135805726941351)) (lf 3539321)) (node (node (lf 88255274414894044026257412) (lf 954875276826345512) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 16040714439) (lf 8486466160781729382484) (lf 16040714439) (lf 16040714439)) (lf 8523817079) (lf 1117004867103031372))) (node (node (node (lf 2483134469) (lf 13422362682) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 1053965465221333036) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 7231862344203410636812) (lf 123709622509769) (lf 123709622509769)) (lf 3227941)) (node (node (lf 3288604689) (lf 116553870016540) (lf 3288604689) (lf 3288604689)) (node (lf 13356277955) (lf 1144039658134208564) (lf 13356277955) (lf 13356277955)) (node (lf 53332287299617) (lf 972858889278717972) (lf 53332287299617) (lf 53332287299617)) (lf 3539285)) (node (node (lf 2214846491) (lf 1026943867054456860) (lf 2214846491) (lf 2214846491)) (node (lf 1646789) (lf 1053967664244621370) (lf 1646789) (lf 1646789)) (node (lf 1630363545428901930) (lf 909828285167910968) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 14362435670)) (node (node (lf 126456052375714) (lf 1053965465221333032) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430150867) (lf 8412724221582542372950) (lf 14430150867) (lf 14430150867)) (lf 16577781975) (lf 475164))) (node (node (node (lf 319495) (lf 128656283091016) (lf 319495) (lf 319495)) (node (lf 135802505322663) (lf 109955995090996) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558297154224275530) (lf 7969876222341210996748) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211569)) (node (node (lf 12013707411) (lf 100059182432284) (lf 12013707411) (lf 12013707411)) (node (lf 97926090784102505085681668) (lf 9371846809433940754486) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 6789140497428692369440) (lf 15504007331) (lf 15504007331)) (lf 3342687)) (node (node (lf 14966579355) (lf 139646432804904) (lf 14966579355) (lf 14966579355)) (node (lf 8634004080183119200394) (lf 9150539933640156676168) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13503584176538181550126) (lf 109955994943499)) (node (node (lf 128654337392778) (lf 125351036878892) (lf 128654337392778) (lf 128654337392778)) (node (lf 119311307415701) (lf 9150612001129799385178) (lf 119311307415701) (lf 119311307415701)) (lf 140204243271870) (lf 13690830888))) (node (node (node (lf 1663115) (lf 119861129461846) (lf 1663115) (lf 1663115)) (node (lf 34638576050203) (lf 1117002666804314164) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 720657309608706068) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 116558232961156) (lf 1008906378532012060) (lf 116558232961156) (lf 116558232961156)) (node (lf 8412634141899923931268) (lf 9150593966940080570422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13208400242012121219142) (lf 8781478931584518651940) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539307)) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 13758922892) (lf 9371954905720602493000) (lf 13758922892) (lf 13758922892)) (lf 1949872) (lf 139646432870411)) (node (node (lf 4228243495) (lf 128649974464556) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881943) (lf 5534689831825006821388) (lf 122610110881943) (lf 122610110881943)) (lf 3195149) (lf 14630469676)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214288438) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466419) (lf 1008923970718318636) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 7305604284502109274124) (lf 53332287348809) (lf 53332287348809)) (lf 3277083)) (node (node (lf 1695889) (lf 128658296356966) (lf 1695889) (lf 1695889)) (node (lf 12819308721) (lf 1117010363385823284) (lf 12819308721) (lf 12819308721)) (node (lf 140202699579551) (lf 7231916391796985692180) (lf 140202699579551) (lf 140202699579551)) (lf 3539277)) (node (node (lf 119857371897994) (lf 963886874261880860) (lf 119857371897994) (lf 119857371897994)) (node (lf 48933703852103) (lf 1026937269984591930) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892581) (lf 7969822195638356869162) (lf 1892581) (lf 1892581)) (lf 3359103)) (node (node (lf 125355399856260) (lf 981901273039798312) (lf 125355399856260) (lf 125355399856260)) (node (lf 101553310987325458780586000) (lf 8412724220483030745172) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523800679) (lf 1026943867054456843))) (node (node (node (lf 4630814725) (lf 15033172026) (lf 4630814725) (lf 4630814725)) (node (lf 34638307680279) (lf 1053968763756265516) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930389) (lf 7453232280287582666764) (lf 136904298930389) (lf 136904298930389)) (lf 3260711)) (node (node (lf 10805715085) (lf 136347495235612) (lf 10805715085) (lf 10805715085)) (node (lf 14161600707) (lf 954863182198292534) (lf 14161600707) (lf 14161600707)) (node (lf 15101313184) (lf 7969741119849947774998) (lf 15101313184) (lf 15101313184)) (lf 3490135)) (node (node (lf 2080595991) (lf 1144037459110920220) (lf 2080595991) (lf 2080595991)) (node (lf 99739700883462732043010058) (lf 8043699260418551283784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131407411962027) (lf 15033524320)) (node (node (lf 31338833174565) (lf 1144039658134208552) (lf 31338833174565) (lf 31338833174565)) (node (lf 14698602707) (lf 8486529212276024311894) (lf 14698602707) (lf 14698602707)) (lf 1693419988264353848) (lf 14630469660))) (node (node (node (lf 13422952580) (lf 117661435084876) (lf 13422952580) (lf 13422952580)) (node (lf 9076653869361651925158) (lf 119852807700532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066955) (lf 6051225691885624573972) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 14161207443) (lf 116553870114844) (lf 14161207443) (lf 14161207443)) (node (lf 125907840311491) (lf 8486457137089800208438) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 6789167521225479897124) (lf 1876069) (lf 1876069)) (lf 3424613)) (node (node (lf 1318945) (lf 112155286732840) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 8486466154184659615816) (lf 1679437) (lf 1679437)) (lf 16040943823) (lf 136348770959400)) (node (node (lf 26941055082509) (lf 900819985864507436) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112082825364) (lf 8634103170363527299168) (lf 117112082825364) (lf 117112082825364)) (lf 1040505) (lf 15033172008))) (node (node (node (lf 81000833945388945089052676) (lf 128657222615126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564735) (lf 1008918473160097844) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 6493992585651732906004) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3227973)) (node (node (lf 10256777044238822162438) (lf 123151745237020) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1630279) (lf 9371981917422762115126) (lf 1630279) (lf 1630279)) (node (lf 16040911075) (lf 6789167522324991524902) (lf 16040911075) (lf 16040911075)) (lf 3482023)) (node (node (lf 11476983971) (lf 125351036928040) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 9371972920119112007752) (lf 6376005711) (lf 6376005711)) (lf 811091) (lf 128649974464523)) (node (node (lf 11879702695) (lf 963880277192015916) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631447) (lf 6124985642184786214924) (lf 122609976631447) (lf 122609976631447)) (lf 3162383) (lf 15704342572)))) (node (node (node (node (lf 1597573) (lf 117659958689846) (lf 1597573) (lf 1597573)) (node (lf 3959873587) (lf 1144031961552699436) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 6125039685380314759180) (lf 66526963769429) (lf 66526963769429)) (lf 3440925)) (node (node (lf 1433759) (lf 139653681234026) (lf 1433759) (lf 1433759)) (node (lf 1515681) (lf 1035947767908483124) (lf 1515681) (lf 1515681)) (node (lf 9371954918371161129118) (lf 7305739396888977145876) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260753)) (node (node (lf 18143888236557) (lf 1144030862041055260) (lf 18143888236557) (lf 18143888236557)) (node (lf 119310502125765) (lf 1117010363385823290) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040037) (lf 8781478938181588418608) (lf 2040037) (lf 2040037)) (lf 1138728)) (node (node (lf 56628540203047) (lf 1144030862041055272) (lf 56628540203047) (lf 56628540203047)) (node (lf 12396644407632368042000) (lf 9371954912317672259668) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 7986667575) (lf 1117018059967332363))) (node (node (node (lf 1613957) (lf 16643981370) (lf 1613957) (lf 1613957)) (node (lf 101717107957927) (lf 918834384642424884) (lf 101717107957927) (lf 101717107957927)) (node (lf 1008925627905638600) (lf 6789194529629104635916) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3195179)) (node (node (lf 11879587985) (lf 109955994976284) (lf 11879587985) (lf 11879587985)) (node (lf 8338874188302428700867) (lf 7822320307239519846454) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 6125039693076896153626) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 6375596055) (lf 116553870049320) (lf 6375596055) (lf 6375596055)) (node (lf 113813212455107) (lf 8633995070778330677320) (lf 113813212455107) (lf 113813212455107)) (lf 130857656139946) (lf 15704612970)) (node (node (lf 1400875) (lf 100059182432300) (lf 1400875) (lf 1400875)) (node (lf 14698569875) (lf 9371981935014948159574) (lf 14698569875) (lf 14698569875)) (lf 8523735103) (lf 15704342556))) (node (node (node (lf 1138699) (lf 117661971955796) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 139646432919604) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244874) (lf 7305604288900155785236) (lf 122060489244874) (lf 122060489244874)) (lf 3522869)) (node (node (lf 1220629) (lf 125351036878876) (lf 1220629) (lf 1220629)) (node (lf 112713432342661) (lf 8412679167994082541622) (lf 112713432342661) (lf 112713432342661)) (node (lf 1603336999258325028) (lf 7231916400593078714404) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359079)) (node (node (lf 1297089471455674384) (lf 123151745187880) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 44535388872717) (lf 8412697192288196706376) (lf 44535388872717) (lf 44535388872717)) (lf 17114718415) (lf 123151745122315)) (node (node (lf 1433647) (lf 1008906378532012076) (lf 1433647) (lf 1433647)) (node (lf 52232775720983) (lf 9371981940512506298464) (lf 52232775720983) (lf 52232775720983)) (lf 3195139) (lf 16643981352))) (node (node (node (lf 918813498284261508) (lf 125358956118106) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11732696719070564040734) (lf 1144026463994478644) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862875) (lf 738671708118220820) (lf 140202833862875) (lf 140202833862875)) (lf 3227975)) (node (node (lf 118209782210711) (lf 954873077803057180) (lf 118209782210711) (lf 118209782210711)) (node (lf 98531217785703672605851654) (lf 963880277192015930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 7231952430489609371686) (lf 16040911047) (lf 16040911047)) (lf 3473779)) (node (node (lf 15235113123) (lf 963880277192015912) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 9371999941716876279880) (lf 7449731147) (lf 7449731147)) (lf 2023651) (lf 954873077803057159)) (node (node (lf 12819226795) (lf 1035937872303685676) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068439) (lf 7010429357724455305228) (lf 135804653068439) (lf 135804653068439)) (lf 3293455) (lf 475188))))))
set_option maxRecDepth 524288 in
private def p24449 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3ca19bc067066d0cee033833a80ef018403b41c780ca071a19ec06706791af638586bc8daf1c2c37146b58e161ad2368c70b0dad1a4e38a86928c8f1c54323461d8e2a18722f0c7050bc11aee38286ba8c5f1c1431746058e0a1812345c7111c0519d6388868a8cdb19d4336465f8cea197a325c6750c951ade36886b68d5b1b4435646898da21a22310c6d10c411bb637b86ec8dcb1bdc37246958dee1a52343c6f70d0d1b6637b86d88bcf1c642f346e78e321b9a36fc7190dbd19ce33986f48d9f19cc36746a38ce61a8a33cc6730cf11b3636686f28d971bc436546298de218a22efc7130bbd15f6381857c8dff1c042be46f98dfe15f22f3c6f90af9005e2f380168bc7178c00b45e18bc2005a2efc5df002d09ee137813903d609ea6dcc04f1b7136962d28da49afb01b46be4d7f80da35fa6b8c06d1ae10d36037834c810701a4041434f80de0d3a1a9c06f06a5072603681c8839701b40e541cd80da073269fc06d1a7d073e03681ce80ff01a403f408180d2020208ac06b0229044e0358112823301ac08c4d5b856a356a71dc03d1a91353e01f8d4e9c7313440154e3783b6196c324c6f70c9138d60f2821094bb379452e407d80d201f270dc1451c35082e0da820a9c671a641cd4e3180d202dc03e4e2f829212cc0b24e2d8292128a106c20d038938ae2aa85d28ce31b3433846918ce61a42309c7110c2538a61028e189c4f0514052463f8c7e071a6a0c06d1a8127a6100856a8bfb00f402b408f8bfa023a4f2c9e9066a2792712c03d1aa1388e01e8d6c9c4300740294e1f8652015a70dce1b020138760818e1b8036354202ec03f00b9386628081ac8bef01946f045dd811e17742fb4e1789de385637d86e09c271a64254839c8c4f189c0af4e11855a38126e4cdc9011d36e60f48db89c1f19f4346c7130d19383603681f501490d4603783509c1712a423a4dcb811e372c07a435580de0d52704c1f70149381e09c8063018e08e46f046018c02023a702c52906791276255849c9c0717dc0474dbd9b7a068a37dc7150df615f2700c04701cd37fe255839c9b9337240d2466f8de219ba31bc08f0c6e057a321c6cd0c8537e62558df89bfb054c1f781028cef1c1433b46858ce61a126fdcda11bd137666ec808e8bf317e40474df986ee1276047839d093a17da0e1c26f038537de2ed8b6e9beb0eac23584508ccb1c5433246278c16189a6f9c2771b8937c601d8d509bdf1a8c33985f49bbb01a405c8ddc9bcb21a407187be8c7b1bdc31e4bed9bca2fb235fc7150d7d17fe2ff808e8d4f1c543534ded843608a26f5c21b04e537a610d82269bcf05341474de58bb62f8a6e8c0b51bad36fe0a88dbe9b8b086c6e8463f811e371431f4d6b807a35aa6f1c16d09da069a31ac7050c693786026808f1b9603ea6e8c2271b3609ca331c7190cc5083631f8dd1041917be38985ee9bbf136c6e1c57d1b861b4a6eec04300f9376e389863e9b93372431a4dd5809e37526ecc5f70e2217b26ebc069007201f22fdc5fb011d19fe382867e8c7318e436686829bab05b40d14dd380ea082c2f78dd18e26193a6e7c03b00a537366e5808e8ca7194c047460b8e0a182a6e5c60b1b931c142fd46538bfa358407945e58bca194a6d9c0691b65181e38886068c2f1bc430b4dc78406096a30ac7130c2917762ee8699073119ee388867a9b8b1c4c2fc4db58c46056a31bcdb50c45045e03581168c1b183437886368c071c4c3014dc38e321be20cdc06d033535660378d589b83179431c46e98e2a1ba26dfc243020136f631c808f0bca17fa0cdc1ff0399064e0c9801d033536ee1968058823701ac08d4db982da068208dc0d3023536de105808f0c9a36d638885f69b67010403e4db1812602541474daf803e00a40c84dad837213c26d5c06b023536a62ad85ce9b4f0b6c1e84d9b9b36198a6d2c42d0b75368e0bc817b0b15368638486578e2a195a1f3c59b05f60f9a6cfc5a704d616ea6cec1730055198638c86609b371c6432a46fd874a0f2235ec6fd0af91aa638586a88c371af438c861a9b3316842e74d9781b2162a6cac5a10abe173a2f5c5eb0d7a113a6c9c45104e61b1636286d10cd536461e3844f0d4a363e38c86bc9b1b042c13a45e987ce0cd435a844f0bd21b026c5c4510afa1b0438586fc9b130f9c35286b18e321ac26c3cd810b15361630f86598e1619626c1c215042602926c0c025004e13526bfc1ff039135f60fe81ca9af70b8c1b34d7986920d9a6bbc4131aeb0e8c1e34d738036009c1764d7182e207226b7c3fd07ea03726b6c0bd00a535ae198805888170ad42054d6980de0e1c15a83549acf13e42c54d6581ce00940cb46318c621c4432641759aaa05d42044055817601526b1c6811ac31bc43064d5f8612357627c85030b1505d60a48d550b56127a0b9c17302ea162a6adc387060d35661c483549aaf0e440524d558292126a6a9c0bb028a05926a8c0bb00a5353e05d832d00a91b2638886c89a9b032c0744d4b8b4216ea6a4c0bd00ad351e19780569a8b0e5c6a1c67b093b1c4434c440b80de0e1c1a64405881616042024499893a028424c4d418402073269fc177039114be19a852e8dab1c5436a4d3d866a115238bc7190e2d045606d81149a770ecc1da802a9a7305dc0fe81b29a6f11ac1d5844e8637105c1c982fb0635) (q (ReplayFast.packedGroup 6 0x10327d9c1d700f13ec6357865f04593ebe30886cf08ed3eb60b6870a9f5708b47d4cf3509c137560f48dd49f4f06d47c54fa58a72072a7d1c5b70bce1c1a7d0c6810cfe35842fd800b01e9331632b822c984b04c465f4c17982e33140908c24982f048c08e8c169f3f0d2429e4f9d855a0cda77dc1371df53e6e0c684e08d671b543594f99897e13627cbc6a30731374e6e982269f2b3ae47684f938432062c25f8ed10b3a370a07dc1a70c1a03ea7c8cf1d1bd908362cd820d07cd3e3e198805a9f1b014c00e81aa9f17078c3854f8982963e1e1f981029f0b0aa418a82fc9edf05a40d1c1f1034500e601c8f6e9b7700fc6dd4f83871e0c227c0c097012a172c2b54f7f85620d327bec48d051d3dee2d685ce9ef3368c0d54f77889604427bac2bd0b153dce00e80e69ee307a40d34f6f816a015a7b6c2e9008e13a27b5c163096d3da62428f67885212d2361c6ed0d853d96740836a9ec71b9c32a4f618cbe1c3c2db4d8b901a1eec07188648c37087c0858d8a824f114430d81269ebf156c7aec5a90b993d6e1d785b30b153d6601d80589eaf130426c4f218ae615d47904f558b5a0a142e84f53876e117c6e6840c9ea30b1c26c4ec1898e390c760853c86db0d241b64f4f8b66100a75dc4c11d7614aa7a6c4c10da61b9c2954f4b808a020a7a4ccf71a0614a46854f4789823d1626d8eb99d721b727a1c2771b5316a46d44f4184ee173a79fc18909c13cf6291843e9e7710c47844c698dfe1ab41e34c5b98d2316c08f8bfc9e7310d41e84f3789b63cd636c865a9e6708641144f3188523aaa797cc65023e2fd2034c06f00d20daa796c1891e1d3cae037806b08fe118a794c4c1038214b2793c335089d3c962168eaa9e3701bc0358f1a9e47006404880529e430f2478fc2291e3b197c3574f1b8762119278cc4690ba113de27b858a9e2f070413a852d1e2b1bb43344f138db21362788c1891da13c3e26084da9e1b01bc03583b7091a119a785c06f00da3932784c5a50b753066091811d18313c1e2aa856e985304846144f0583fa05dc0d64f0383ee3bfa4c7c99b131e0b1c4be4f0182fa05fc2c54eff82de06b272cc2af1cb13bf627683009df7031c6e54ef99d920d5277bc06706fa1a2a77ac4a708ed3bce29381ca9de305240524eef871e0c32776c1f51ae13bae26084de9dd30d6c1ac8c009dcf0e3c2e64ee5816e301a771c3ed0572173428383089dc3112c19b4edf808e03b276ec51103653b6e30b85f300ed3b6603681ff01493b5e06180c717e1372e0268dca838b07840b581d103893b560518097035a007402b4ed387da3afe1c6830c9b9b0e1c75f4cb78262373407c42339a0e08cc65b4ed1897e136a767c3a308220f22766c6df0da53b2e25f8dde9d930edc23040f1819a044a075c0f1003603aa763c2db07b13b161d88da69d870ec41e84ec1840235c275fc2b506113af60c381da9d77136417ac6d10dd50bae175801f05e93ae632f82269d6f0ec41e94eb58af21362759c3b107ad3ac62d9840c9d5f16cc12c4ead875e0f52755c3af07a53aa637386449d4f0b8c2744ea59b3637b2751c4c70a793a8626584c900553a7e1d8845e9d3b05340894e9b8ac2029274cc295096d3a5e07181289d2b192c0ed4e9383fe35c2748c21b04e93a3e0b881ca9d1b019c0328e8b898214c2744c3a508a9379e0ff8de69d0f013c341867f1b8217ec00681a29d0b01a405b80a49d07006c0c8431f855e0c7c1834e159c2a13c203fc04500fd3a061a8835505620dba0cbc047032d39fe2f7867c9cfb133429e4e7b876e117a73cc14b01a6044a22cc459022918962d585ce82b701d4312815a9cef02f46a3c03f1a8d39d60a581009ce704f411c80f285e7139c17782f306560f4a738c3b708f6117a737c1430225390615783fd1c8139b6056803106be01e2735c113022e036c22f4e69807a0cc402b4e3989a638e2286c5070a1a162a733c5bd0945399624284b49cc70ae415b858a8c7f01940f5826f0c7d39861d783d09cbf1af4360844e9cbb157c2e64e5b871a0c3a72cc3210611395e1bb868a8dc7011c3718e55804a039a729c5ab090a1742728c153020115962b285cc9b7f36fc727c01b00a536d63038db49c9b15542a04d5782aa355a725c42b075e369a724c4af072d391e15482fc9c8b155c05246258bde18926abc2071aad390e26385429c830e341834e3f843609c271ec35f00ed38ce257815a8bc735842f14e118a3e064a703c2af05d938161f280fa9c071a2c6da4dff8cda15f26f1c3db093506660b981989ba7179c32a4dc98d1638ca6dec2a905fd1c462d585cc8d6f1a641cb420d8d6e1bfa0acc12f0be618a40ac400583a607840328711000a08326b2c13b0d151c662d584850b991c56330865484bb09740814713874a0b141e3425d8b66095a12ac2550b06097231cc63905fd08360f0820c8e2301846e9470b809e36f2382c04f1b91070e03281c28e070ddc6ff470180ce381237bc0671c211bd60f78e068de701446f146f1808e3592371c0470321068602781a080f3018403c41c580ca0712087c063021d0446031811085ff014417f407580c201d219cc06706710bf602882fc86070144181430180a20c020d3c04f034d068e02781a2834b013c0d240fb809a03ea07ac04d01e903de02680f681f3013407c40f3809a) (ReplayFast.packedGroup 6 0x8240ec51039b863b42880cdef072d43fe05981e71b6d43f638385b69ba708641328dd2a1f7105443850cda19a195283dc18d20f50fa61d583e89dd73cd477550f9859643e21f4c3e908a143e61648b389e8b16842dd82611e8917ae2f586d2a1ef023c36584729287062c4a150f58432167c35e46898d121b6a83dd07b13a543ce16084dea1e3130429650ef83b63c3c876c64b0db943ae0c487c6a1d306347a350e7833a13c235ac4910682118a1f4c6b507d14396361852aa1c700a41e050e1831a41ba86fc2cb21bb3f3481bd03709c12f365e685d717a543268648844a197432c42450db812e128286cc54508d241a286bc0a304024356312849b0ba5434e2d485ce86a30e241a850d18772162a867c33305820d9a866cd8f08a1432e2098870a193105c42f50818432061c84050c788d214ac2a29068a18b0e241a750c3858a35da860c5450b9942fe28b8bde86c30e9419a841d058a0e4c1e383610d2a1aaa85ec01d00520bb285dc1bf00e2076a771c41f0842212256bc5950b222b5a5cfcb9f08462d42577caef083a2b32554c2190b2a08ea545cee314de2aa420e8a8a9dc742ec771842314c542ee534842115094056569842115892ed64458851083a21aa5c5cb8b202a42ac4354b8b971642ec5da4b8b97162e7420d8b46a17710542108b54976b2db42098bb4a173040c12a50b78832299285ac35121670e241c59068a16316542c98a42a15f202c20c8806a15b0e446aa50ab8832108c42350a99092106c43850a7812e126a852c4cb0301428e1328822a07f0e842bd903f07ad42860c38226a13f0ebc21683d086a70ac41a946b58d6a1b0275cc5751d71427620c842316b1418e0c69062a13715e41154bd3979617645e95099804e007c07344cf8b62133c2c550958b0a160484a5097831625224b6c26504d225b24a1c18d128542560d48514a127175c4714b898b1e16445c450919e6e08b2847c3b10096011c1eb508d8b723392845cb9714163c444cc5023a046072a844c3ab140d421e2a282090add42161d18baca10706ac28a4bdb8bb62f6a811c4cb204542061318226a0cf17645b64ab3a0162aca5f6c2cb20ce1aac1e34be197da175c5f0507f84ca3e5278fcf1f079941f67d38bf6a0a7414c36d507b8316253a83cc5a704d6095a83bc2cb09b141d632d86d91da141ce10c859d0bcd41c62c88a4aa0df0864113506d9e6a08b2835c421083e24127a7c3b71e9d41a62d085cca0cf1b647ab50658086020a7bac2bb1ee9418e0c58944a0c314642918b70a0bf105420f8baea0b700a400f905a86c701cc1b1500b8bb6402a49bc5db126d417632f822a97cf0e2c0524bd997ce17645ec4e959d2a3a2a82dc2bd05623f1a82cc4e90a420bb238ac23b0e2a3cca82bcf35045541562bd83caa0a71ab41e6500da01a17642ed8ba897c317645f04ab395661764554505183163b42827c5ad0ba141361658d74a0970ad41c3834e976710545d950498b56162a818c095012e40c2823cded0452086455d50458846106c5d9504385b6039c1eb50418d8a09d281fc0df045140f61dc802aa0770af41aa5039836e13c281bc6ad0db540d63618454a06716a428a5031839600a41aa502f883e10845b5411b8296046a816c7090cae1a9c114857b079140ae07187c2998b331438450298776162a813c38b0add409613487dc9d233a446cdcd9b1bd1408e0b884e8a0430b246bb42df85be0dba80fc143014932de0268cb6a03b038c3dc501b8cda09d280cc26504d21f227d8cfb10799405e2d085d081df03340775015883a107c2088b5aa02710742088846a023106442f500f8bb6204a806cb9d0bae2e7a49bc5d7126d402e2eb8aaaa013163c2ca8a4c9dc7107420f8a6e87e30fc477142f380960bca0adc0a902b518fe09c863e9f7f02bc7df50078176016a7d9c0b304213bd61bb8ef4800b02ac0024f77805e3eca77ec13b1eed38f61c18efc9c6b02b471e41c383d6070a381c0b10e051c060578e348def0dfc38046f386f61bda11fc1ed0de505e60bc823e9fc70dcc7f15005829e3f227dec02d1f79400e0a281029f13034c7c44edd840a3b7273ac0d31ce936fe05e8dbe9c3f02f470f4fd989f63f6222cc14f08b134fe0fe8d3ea0030d441a783b105620f5a7ffc06300ca3a427fec391040202927fdc38d07da0c7a7fcc18d03b53fde21a84b49d2b3a543774ff58b4210dc2dd4ff38da2136a7f8c5451fdf0a147bd4fed84ee3dea7f5c1f7036108fe11f81ae9ee305bc0d7449f872205542e5849e999305b47b84c29891a3b2260dcc1b185233225f5c59b0b2616645f54fe994d62d24071890692f70b2c164897a8c1b183407c4d4d807635327f3c3b108c13f960a780f09fc70aac1ac83369fc313fc7c14d7d82ee35f222ec0db08ba36aa7efc0bb1f1d3f7626883470a793f6e7ed8fdd1176062c4644fdd830e062446f4fdb914622d40c688a48483032c12081009fb315fc2c28da31faf07dc0d64fd5808a01f27e9c0bd1f1d3f4602d8059012e007c18341a389da068a7dfc1231f7d3f3e2428f5e9f9b0e941e34fa782d23e9a7e5c44909353f2622d8daa9f8f06442744c3780c2019c61b4c1b8246047460d4fc5894a057a7e1c13f1f830f9407a4fbf83ae01d27dec123015201da7ddc29f09753ee62c283d69f6f0ebc1eb4fb58b5e))) (q (ReplayFast.packedGroup 6 0x483e2328fe508bd483678081ca9e8315147a0520b8082020a904c2851b511cde3f88da91ebe05542ad8517110a1cdc3eb9209111247fc8c8520983123c3c369866304ee3fbc4118837043e45ba903c0bb02c9481617183d0a407158c83452018b56125c2e851ff87220e2473e51fd833a087c11d415d895605728f9c3af1d5647cc1e845eb874a130416584d9066a17aa793cf310852362602483d099af35d41d18d8899830eac7934c71899a335a609cc7118260484660519b819a03442304cc38aa639f2638c12318253046091811d182106960f781a498db04cc058860098d708040e54c23a30a174260acc15024204746114c15982a048c6614c5f98be300a62ccc5917ed319e00f805698c73024631811f18e1317662e811f18d5317e636811f18bd316662c811f18cd30866008bf718060e0c0b482a9062a466a609cc21023a304a4f0d1fd1492061c4f051fd831606244df51fb804a35fa8fcc5d7112947de06380f4a27f44fc07351f582ae12ea8f9c0cb0092039a8f8cf010391368620d859304d216dc6d090a0a3df0e247bf417782ee38628f6cf011afd47ae27d858aa3d30bbc01380e6a3cf16542c98ac0a3cb01cc3fc51e38226476e00d91da84e7087c13951e1829e044a8efc153020947760ab803f097610d402c4c5186f20e0c62851db804e0bba313c1310c4e03ca8ecc06503c236de0e88db6a0af415c7cd46798cf217d2719c0b11c65475e0bb81fd0355338e0698ce281db00ec07651d5870e0ad418751d39d0e0bfc00ac00f002a1c2a8e8cfd91e0613a2724c3171c91473e15890c4a39b0e142a845e3847a470c02685e2a39711fc23051c9840a06c28e3c47d096947160718f329d7315c475c51c3847608f409e80f4a38316ac2e6848d237f0e241a65131a2621fe273dc28305491b162468e7a88a31b1422851bd81660e628ddcda3035d46e61ba83e11f0946de03681fd014946d61bd82ad05f905fe0e681c902fe14f2802c0d32009381609f8e04a3670aa418a83c5059d46c6263853ea35f155429f51ad833a13d2691c2391a4546ae6f68f1d1d9d3c6613b8f18a3531a046b080f4833f067c27851a78a720d3a8d2c5870afe096a8d1c21b0bcd468676684f2a33f0cac1eb519d9f7213a27dfc02d1f7d3ece0f38fb29eef02ac7bb4653809a194a7d0c04d1f41466e27686390345466609891629df7018c77d4d9d807a36728cbcf611bd9465624284b681d335cc07445698b5215a42e7519381c637b28c8cd830add463e24584b6a31b058c8c24e9b8abe3a6a8c5c5610ba546261a0845ea30f122472e518585120a1c052518388fe12da817d02f169a108c5cd51818a7e34fc28a517f80d601bc232517d81fa10248bdd157080d45e60e08e3ea2ef1cdc2118728a1a3161c2bf825897d7163c5f5450f8a1e162a80ac3a507952b6680a8ad8a0b30ec41da8daa9ec7012407643b98996416215fc3b9057d34762d990d083eb15640fa856e83b307040ec4d1792aa108c4af4d158382453c689cf630a59338617d8bc299b70b641d983d699af154c29f4c399a26335c0eb8c389883345c68e81d3189530f661e8d15188207546704c3d99b607440eb8c3c99b730cc0e98cdaa2eb416c1aa5173a0b60d3a0fac1f503f614fa8b8c1f5039145be0e082709a3700fc02c4ce38296040a621cd1b1886075c6714e35806238d28b6c5d722c145ae0a68daaa2d307047484e83804a3a0a8b0d1611029428e851880aa2a3454458184211629454620f9150a0b300740149058a2cf26640ce8b98a2cb03d4005868aa2c7030c07a516184d21f828afc0b92289455615d834ca24f096c12b81510205405680a842322a94476049911c97d72fac893515d888612ea8adc20303594566103856aa2af0e34184425d84ba0952842d0c508c92e4e5c990851729455655f8ac5083e2b328a9c5b117ca162a855c1311b9542a685590a8a2a3108c57e514f830e37a28a6c25b2297035c2c551499a3a33ac0e88d16a05316cc81451478a8615640e44be584422f928a2c56f226f025404b856aa19344dc5da4a29946628a42358a1e97cb088c0154ba9840a06b25cfc845083e21225b7c5b30776088c2c543e7875611c41f34aef97522dbc5cf4ad995de2b625d4cb81175210745f24b6f8842107c5b75013a02643228a1c2250b1503fe07f8eb0a283169c89e513f819e03442c5513d8446095a55cc21b04322ae289dc1491d0918fe0b6863e9a6b0e4c162841d1a6944e61de834ea25b21a420a88769d0344b4435433f86d63a0419f8d58a26f1fac21087e8a26b21a4210884ea267108442f51318fd610543f64b919722108420a8b5897232d3420d8b90a25f104c403512d90a2104c43c512b9f52089a894c2630fbd39462048e510805449e2cb8bbca24b0abc1855123898214aa890c21921d1446e165911aa23f10bc25d50dd85924372876cdef0735077687681dca23b025c2514bed87462fb288dc2c9168144661638f3ea1130b2c84451178912174a844c2c9166d34f61d2908897270e941d58b928d871b0c69e496d92da203288ac41910e5444e2bd90a0971b10645c651118a56114e36184529d733ae426d510f85b60d9a886c471142d442e16a83d6a213106420f8a06a18311a486050f38da21964116822701be15e487983d6a20f11a4199844ea20b) (q (ReplayFast.packedGroup 6 0x69a006c00b001a03ea318c0b303be080c0ff8bf717f20a9c7348bf51baa18c4105528b826204cc5f7824d17fd452e06a914aa5130a5c5ff52878406009406c92870b1640a42d781b2a50f0094101850903594a161bc8c06a06305542e585391db311942514d97852e2ff21fdc459071a055476c9285180a356c22d903107f636ac29d8d96a50b0e340aa8ed9014e07fc026806706e61804348928518123fec1f68c011dd20c1c155833900523bca942c0a7009a0dcc033808f0c5212bc0af5283807a2fd40da90e517f5459634e86990c164592940c32900b549fe19485051daa0c2293ec01900de02446028057180e0ca40f18c02a4f702f4052527982660794345527782262fc293ac06503d617ea0f1cc6d03c512760968131025e2fbc5f883ef01a6040a0f1c0b100a20dcc033849d17f605dc0f1869d0bf604d4098812f18162fbc5f880d324b649c66fe8c08893b12746058e771dd2300405e80b106e63f4c0298c090036392434e867f236a46e41ed8bef20fb054c081449d9cee3ba4058837309560e5c34e867f236a0f747e98c0883c70dcc058805100ce05dc0f18c0b026a12720f1c67f236a0f6c0f18131025e2fbc6718bf083c705dc028806706e602c42fc868d0d161a6433f81e301620dcc6048e491dd2378e1978d1a83c70dcc03383311ad62fd47108c0303c612946dd805b1802024c04b83131fc646d42248de29c433b4c275850520f9078e1b986991b7630047748313072d05de0ef81e103c6079c5fc8bf702ee3032636c3131843300401f8c6c8c73388404b83290052141418440f787322fdc0f180bb1fbe351c6048c0101ee2ff47128bf502d206d460391b90d0637040d082390c7103de0f181b9046a301c8dc86810d0635846e080f7002206821ccc2a3181a02ec102850105ef38840d642a385460e645fd42a39cee3f7c60480bb1c46016c0298bf5003a0a8c0fb851b03590a8e17b8bf7184206dc1518bfc873302ec02980bb1a8e30049388383003e00f45fa927517ee3f7c02d8c0906223e14603867d0cfe02cc6ed869d07320e741ab8cad094e302c0a48389218a46dc29381c517f149d60da8deb09da1a0c6e08f6ea4e738247068bf7184208fc5fc527187b63f7c60483e124e549be1ed926f24e249ce5f78e1d828a3872938c3db07c20f946048c0b1a9e0cc42598d551d6610fa937c3db01420e4460583dd07ca30245f78331020649b600d80549aa300fc6a8420b83a2082a22ec38905750a0e117828305362fcc22e81311dae03ca7d6c2ad0556300c6008ea586460172749c0651f5939a60da8dbf97ea301c153c4ed070602cc6b58e2518122fcc92d83170d3a19fc17f8301055a0a9c1ee8c0505e6302a636c31100b11c2e1ba8c068d43078c3858fa702da2fd47498bf88c8715341ab8527069d177636686a085e704c40978bf1200a2fba153c2ad180a0aa4600800f054e079c059837500a218042ff85dd0d4619cc3218357073a31b42a684eb09da2fdc6df8c0b23de115c1798bf5038a3c145fc4dbf81660e7425387031812353c5f94c6d86ae0ab460282a70a4e43142548c0a98a3054408283ef18120c5c603463985322ffa11fd0e5062239dc60083291806314427682a90c7239dc60080bd00ca07c402784ed047e0e0c154822f1c362fcc7348bfd1b7e2ffc02d831105fe31b46034e69845e386c5f98e7718020aa405e804f036e2fd471d8e690622301c60482ff016219fc34e85fb1c9204d40978cad181640145f84deb89da0aa41c1830289fb3a946f544f789fa13da771c3211fc12ed674d856e973f2ed45cf8ee30846218a64bc7b30f72107c3e04c5b9826316a648cc7b1922074464b526b897e13ca934c5db1465499e0498052a4cb40ac43652638802162a930cbe51d5d497e3f587a901c61f8a92ec3ab18c932a67748ca8995b4974656835d180d49761af8359180903e609883e101f1496e1ba84af062e0e7292cc01f061126ae2ed89aaa4af1f1c3e880e30f4d49566f78398a4a7372c7d0925180260bf2815d02b1029493e06c8112a49b0f1418a8844a497098c3e650e5817a016a797c21b0986042c78b4dd3898232f62ca8dd298c70e8c20a83c89837306c6314c77886a12ea632c33521ca113a62fc1d503a631da1b2c07306c9315e7978c56983b307465e812118c9026604e80991e3610dc216849a983f048460f4c17982e317a924c3cf05e1491e33f82fe98db1a1463642258052009c1124fb985c63ee475343bd804e0ef48f0c46523c2117a721c06d00de390a10ec48d0e21038610e80e1045149167828fd90a7d490e2eb8a70a4831ff491fc81d01c61eb291ec2690fb148ee2ed880aa473176c52352378bb61f5a91ac0c3027e03d2919c5d7102548c622d8d54a45f030c07b522d92be2a940c489cca457418c5158187135548a62bc8226910f06244e347378e6e221a26ccdc309b1489e5a380e3120935161ba8d452369489609e9162a447038c4865221892a397290fc5d911414876409818d1125486e20f8886a367201c3da80e310bd00d601a91b2a06b16c412f452fa2220cd429785772069444619a9110a433086c90bc1c104e9439e2ce90e6a42b08642ce819d04c6428427886df0ca9484e0c5826304323d1a7bcc5151ef2091c2c5521187da356a7bcc2031ef10aee15d845706a9) (ReplayFast.packedGroup 6 0x77c01281ab03ce2fec0f98bff010a300c0f481df004a09345f781ad09d6068460340858efa07a46db8c05011230340f9808517fd022601380251dba144429a82231bf102160ef81e9004a06ac6038db7180a0e1c3be81ed17f214ec0f4808d011202140608027045e088c126824f2052162c5f78307077e03cc188840b0c220d5c7cb4db78efa07a40ef8025066636dc1118e0917fe09347068e7d03593836013851107ba0eec94380dc9c13088c3be81e9004e07cc0f58c0d17f2144429b8df9a0520f726dbc1e903be32de01281aa8efb07a42878c0d03da35f45fc450f83d2077c0128e188a13142428741ef8b9640c41df84a283d32fdc0f78bff03d247ec5fc46398b7a0a3a306c29717f513e61c585351df112760088102860b1274014801d060a133e1948308860b025c1828056893b00a4194830a891f04d46fc439f8442425426742bb97ee1404782424786f207cc2fd403798060c4412384eb09da2fdc1988f0318122fd401b8702848f300c154837506220bfc33f869d0e0506ee6008c0305520dd4028806f0622389c00883890ada303407b8bf3017a49ec7048e0d03f22fdc5fc8bff09da04cc9239274834b0e3c00881fb24f6006470f415187b61124239414b9c4e013c07b8bf3066236ec600812d0626302c3a78df8825b03dc5f981e3180a0e240378011025a2fec05e8e090ada2fdc2768c0c825b13ac07c8d6b17ea06d45fb805b00b2025412340f981ee2fcc24e808702ee13ac07b8bf303c630141ba8e2700a204b407c8bf9029630342768f0517ed052e04a83890a7244dc15d85c5241904b61c4806f06ea389c0288011014a04b45fb84ed181a08048ec8bf8825b00448db820517f2303403281d121fd03e60328db681eb3e8417e405380a6007c70f8bfb02ee03dc5f980af056a301403382af1802009c6038369195a0dcc07a8c09095e0c641cb877d0d361a64346868b24f23f8c0978bff089245ac5f840f581ee2fcc057849d1c42021e6b58bf480a7455c029850517ed014e1c6830707fa2fbc1fa83db22ae13ac07b8bf30022301c0298e2709f213fc6af8c0d03e23bec07d808717e22ffc941806b01b2015c8a98dab012a3df2043d15709d60e3418383db07fa2fbc098808717fe389c7498efb17f20fec5f84053980e0de40294087847218340d240539fc23032008c011062232da008cc0700220dcc6028377181603e4601805318120c9c908405380a62fdc603801106ee302c0aa8bff02a62fbc0a48bf3029e3b5c07c8c0306e6301415a8379181a389c2578e730c221a8c1cf83572096102c2a9848f07b90046603812d0c722fcc0088bff02a205340aa8bef1dae302c0dd8c0907be03d430886a30e0500466038e271c4a021c31c8bf300a62fdc027812d03de00445f781531bf2302a008c05317ee013c6038e27010e04b40f785fb0c6a08e40d380110ca5021e6038e2701f2300c0298bf70142019c0318087180a2fc415a814b029a053c5f78bff181603ec1ed83df060e0c9c6044639980e389c0298bf7025a05140a181470c722fba713c0b10489389627580f918060ca407c8c030142024c633830881f303e465b4d638626391a07ccc0701f22fbc0a58bf100c604b40298bf7009e05145f980b102a22ffc0f7815318160c446fc463997fe2fc476b81ef0472389207cc0f9181206ee0498f8e81f3091460380b101f21844351925a81f3014c5fb80f9037618e265bc09300b518e611c8bfe85ef02bc122c0f717e506ee0968151029a05545f78ed71f82302a029c1bb012609140a8815317fe302c9338053003a389c7aa8c0d0b821f82125c377180d0916933822f048a30345f78093013e092c6018cb709d606b400e80291ac6015a125c09f0c7214140d642459fb2389a0ddc093013e3e3417b8bef012609145fe8053007a2fd40dd824b17f50bde17b9267813e06ac7ecc01d24cd3e160a785d085ef0bdc27585010a0a30346018cb78126351c600822f01ee2fcc6038383055202c41898cb705fe2ffc340814d02aa358476b8e0518150bde049809f05ed358e07b8bf30662351c93f8c091802300c60380f91ac646e2713c09f1c310ade15b83d686030f941804cb7825a07cc1c18cb707ca302c0a78bf11dae38960318652996f3e8465b80651c37003c5fc830309d63c122f0c22f03550f761c7830e87330544083424b980e39dc600825304963f642c580f717e609345ff928b045e02c41ee850507320c4c60143dd817a07dc17b439989d614142808c03181a01441ba82a903e60bfc340867f0cde17ec13f80630b82302c22c8bf0854702fc713428386e60aac19c4037806e0aa4058837500a21a74351867f23723e1417f8bef07b60f742758c0b1e0a054c5fc806502d607b42f0860101824a2c0834247803a06b20d0cfd9049e091c2c58e7718020aa438580f717e6078c1898c0505fe1a046b0828281ef389460182a3181a4a447ef8c090e1602ec6a38c0107322fdc1518c0d02ee49bc7c280f70d062fbc6e08e1b045e0682712c329200d06867128169034206d4948c56d17f538967128bf4a51f13ac946cc0703fa2fe403281f717f60814606804d03be028c04f80b306f218042fc86730c2a15342a785290b7a17046028c0b0946112422d8bf11dae3756137811081f704f40268239001a17ec6f086350022)))) (q (q (ReplayFast.packedGroup 6 0x18c06b8085004e13b41c180f717e604bc2ff827d0e0a1b34285822f0a4e18e42a8408f821a30340d18021002204e405280a703d22fdc02780d317e2018c042802506fe070c2de808f180613b407b8bf3025e17fc74986cd038f2fe47798550811f070c09c80d701aa009c047830f0b52359a047c1c30b7a0434606837f0042004409c80a5014e07a45fb804f01a62fc403180d5010a0f6c6b78c0b0276112c04786cb08f1070e008810517fe070c07e828e8387070c601810d181a0dfc19981a30042004409c80a5014e04145ff81e917ee034c5f880d7010a009c18784eb04a23b6460541c3821a30340f48bf709da0932086c1a30042004409c80a5014e04145ff81e917ee013c0698bf100c6035c06a8085004e084415585270642301419d81c3070a162c29b828f17f208bc07e816d1b7218cc31a8ddb0d1a17ec0e3810d047d070e008810503862ffa19dc01101aa035c0828bff05560c84602821109d614341268c02864314d40e1858a8557084409c810517fe035c06a84f722b109360d18021002204e405280a7020a2ffc0f48bf701a62fc4042837b04a2302c126827d80c61c148e9822f18a10946031813b04971c14121c22f051d08460d18021002204e405280a7020a2ffc0f48bf7009e034c5f880d701aa021401385c70b96162c605813b0486301477b864d1b0608445fd423f8a4e133419e83dd055a300a0d1c13901ae035401381a318060ca46af41a38042004409c81e917ee068c6068e6924f62fea0d1c02701a6035406b81390042004405281e917ee13dc1c280a7020a2ffc0278bf100c602140e1858b047e172c605813b011e1804365869103463014121c5350a1508fe008828f0ada090c5fd81b917f9070e2e38251051d068e09d82ad08960cf429391590b7a11d42548c06827307a45fb804f01a62fc4042837103da092c09c81a31806070c60683910716301c6058c05027631b477b8e1283872fe4734823f17f5068e0f48bf703da092c5fc8371012e013c0698bf100c602141c68387071e302c6028c0d0276112c30086911f5a1bda09cc1e917ee07b41258bf901a62fc406b81a318060e341c3838f1816119c6028c0d0276112c2948139134d068e60381e917ee07b41258bf906e204145ff804f01a62fc403180850022068c60683910716302c602813b0896023c2ff86cb1b8236e4117828f0b7a382a0d1c16d06e2034c5f880850036068c276863b1d261a1409d81c318160ab41c48c048497034c5f8824b049b04bc122424b86e207a45fb804f01a62fc403180850bfe1804366869101e630341258387180613b412685270a99093601281ca83870dc404b81c305fd092e0698bf100c602141b881e917ee013c300869101e6009409c81ca83870c4402b4139980a30341b88063010a013c30086910bfe1b342938ea30272112c605838d180613b42a6413986e2009c00d833d06760ab415583571806300419082ee81e70dc4012838f07220e2c6018c0b180a112c15680f2820b07a45fb804f01a62fc403180850182009409c810503da092c30b824d06e20e3c1c8838b0c02300c6058c050d22112c77e82ad04de070c19e424d820a035c06a84f70496185c08281ed01a62fc409c81e917ee035c06a80c1004e00941c28401049a301428481cb1ab22fe42248dd4849b009c0828401049a300c0f680d317e2018c042813903d22fdc02780d501ae0e143008691049619bc01282ad09f2072c2b58bf90b7a09bc13e44f9809e0044293833d0892143c2c5853709f1143e2e283ff0945100608281ed01a62fc40318085027207a45fb804f004e035406b83850c021a44125861701820094605850f180a112c77e826f17f2072c29b85270b160cf41568c0308020f72287cbf10a12142e23083548a13013c293853909f318fc5fc4385870a302c1c0837d180630141ee84f924c50e1612682538e16300a126c3fd07b9092e08281ed01a62fc409c81e917ee013c03180d701aa0214047824b1816301c1ba8373180630141fe850d23a904160f681048387149c0e58bf8820b30340698bf1027207a45fb804f00c602140e1824d011e17ec365867f020a0f6c1298c031bd6308471e425387b6034c5f8813907fa0fcc6058c090b823bd4603410581a62fc40318085027207a45fb804f049a180434885ff0d9a37040138253181604142768c0323aa0c2c6028321180e112c7f18c00820b17040f48bf7010a009400891cd0a4e072c5fc8cc9045e0412129c24d004e396c60191df03d22fdc276804f01a62fc40318085027217fc6e0822f1992069c3828bf902d239a45fa8eed17f5093606a80d3070a0e0c1bf8c0b180630146b791d4838700440e185af0b6204120e1c4eb181a034c5f8813904ee07a45fb804f00c6035c06a80850182009c00d80250b16133426281cb17f205b4137824d0386071c2948c05250a023c7498617022206542248bf51ab2062460585d50b822cc2126c063010a03043208ddb0c2e17e4088838306fe11246018d69180907a60698bf100c6035c06a8085196e08bc129824d0b162ffc09c81e9180601440448509099a30346be838317f207b40f9c5ff0ce209ea0f6ce27180d07a665b80d501ae094c2c580250a1606b20d0c50b0a26162a079cef3067902362d791ea810b02142878c0c811300940d6408583d2) (q (ReplayFast.packedGroup 6 0x6c00a8d6d17f500560f48c03011a2fdc27681ed010e023c5f780851cd2068c00a4089810e02345fb81e91806023c5f7808503da022460684ed01f62ffc0fc8bfb0c62301a044c087011a2fdc0478bef010a0304103820117fe2fe409e82390bed021e0f6808f17de068c0468bf703d2300c0828bff010e07e40ff820717f62fe4606806502da13b47348f8a810f0f6c04380f301123032043c08f17de02345fb80dd046a2ff40828bff03d2300c1f08c0901ae302c07c860d1f4e021a07cc19d052e301c07c8bfa81bb023c5f783db010a030406e4105811e2fbc1ed808d17ee0214060823901bb041406e8c0d01e6194a06ec105011a2fdc0f48c03011e2fbc026808509da02242fd87050c6a39a40d38bfb02d2388c5fa408983d2300c0468bf709da151406b8c0b01122fc4013802100220194033873d17f230141c4845b06aa029488e853b2065023606e808f17de04341018bff027a02245f880db01b2023494740dd81ae302c08681fd17f208146068065010a07dc5fd82f7011e2fbc026820317fe04f43008691025a1a2c31180a30182009400880dd17e604e409e83db1f8a126a096c08917e207a4601844908b61bcc60240dd821a07f45fc8065010a07dc5fd82f7011e2fbc026820317fe04f43008691040a303405180d7181602245f881e9180604b41ed83e1181212cc06e8d55180a1124379412d821a07dc5fd82f7011e2fbc1018bff027a07f45fc8065010a03040128138821b02245f880db004e006c0108025035606b427d915281bb0e2491840d7804a035c5fb80dd0406178408641119eba379a086c0d717ee0374101808f17de04fc0f48c0307ca02245f880db01b2021406080251c0a184434281ed1bc20194033800f17f2301418184eb1afa06cc29d824f0b1503765ff81e9180603040478bef01ba381430886850c16035c5fb813f07ca013404281ed1bc249d470d40dd81ae2fdc117808f17de04fc0f4846901122fc406d8025035e06ac7da928e81af023c5f780d7047203745ff40d783d2300c06b8c0d09da023c5f7813f07ca021406081ed001a378206ec0dd17f6023c5f782351b2d035e06e8bfb03f6035c079c02500ca019c5fc8fa51809035e0f680d681bb023c5f7813f03d2300c1f2808501820bdc0798c0d1b96009406e40f385ee023c5f7813f03d2300c1f2808509da39a400a40dd80ca019c5fc8c0504023e9206bc08f17de021409f81e918060f940608dca802b3a1c00a8302811307a4601808f17de01340428063026e04445fd810d05ee13ac0448c0b07ca0e04300868506020c0c18882a91a363002044c1e918061c2c06b8c0d01e62ffc2e5811117f60374008824300c602245fb808f17de04dc0888bfb05ee04342758fa717ea07a46018085018237841f08d6b181103ce0888bfb01122fdc0478bef047203ca088c0d7181a008400881fb03da49ec06b8c0d011e2fbc09b806303d2300c026808506e20e2c1c88601180a302c6038685055a0f9463682fc821b023c5f7810d01122fdc11c8bff046a0a445fe410d83d2300c3858bfb01e62ffc17b80d7181a02245fb808f17de04dc031810903d2300c02680850182008400885ff1bc237041ed83e507c2302c60483911aae3e040f78c0717f20cc40968cc881e7037417b80d7181a02245fb808f17de04dc03181e9180601340428021004a004408885f90bfe1bd40f9868d0ce20f6c1f28bf9181603cc0e580a50a4e14e460282ad067a112488e85bd04fd037617b80d7181a02245fb808f17de07a4601820704022ffc5fc82390e1607ca06bc1ed03d2300c1c1808917ee023c5f7813700c6037406b8bfa81bb023c5f7808917ee037411a8bfd04724a2206ec1e918060e0c09d4089804a037404482f71fae2fea044c0dd0222009404481fd04062fe45ff810d03e5022606e8088822307a412940dd821207a4601808f004200940088111040607b40d5822f044603741df83bb02760dc41c18381014a303460582118b96447209dc08f17de04dc03180850182194a088c1ed011e2fbc2758bff0a02303427d811103d2300c1c18137010a018c0608de107b604ec01281f303922fe20f9c08f17de018c09b8085009a07ca09dc137251904460f48c03181a0e0c0478bef026e018c02680850182009c0128011045e04ec5fd82f70356475c2fc85ff0c02028c5fc86150d9a1a141378111089214fc1aa8c05055a14a477e83030aa2302c1ed8e6683d30ca40e3c01b00b1070e0298c0a834704c4122413b83ee00942f041399bc2043611781ae811f023c082c0951c9d035e17b84ed1f4e36fa047c0d317e2035c06a80270272070c601808f0276302c1fe8d5d061d023e0108011027202940478bf31dca043460682a317f60de40d180a7020a2ffc0f48bf701a62fc403182110d41023e0868c0d250a034c5f8812f0422043460681a30042004409c80a5014e07a45fb804f00c6021401285ff0d9a023c74981c68423070c6018139004e13ac267408f81a62fc40978063010a00840088139014a029c0f48bf7009e180435181c31806023c60280d5004e16f410884eb23aa0c246b7831118161c0c603421183d22fdc0698bf100c6021401080110272029405381a3020a092c5ff41c3811e30140868c0d034600840088139014a029c0828bff03d22fdc02780d317e2) (ReplayFast.packedGroup 6 0x941f885070a4213522d7c7af01c620c22c7c47b096915ae1db848d185216ac73c840686e316941b84567879a3c7415545599e3a08aa2a8c3b7091a30a42d585d1209215360a6924e8a773d4c29bc3ef1cf23b22295c5550439144e2c185892419144652384231479143e24a8ee6873303541cc40d981b20462286c5950b1e2b92285c3ab0bd10c062cb8300877b02c492d4345868a0ef2284c3792379127604f849c8a0b0dec7ce428386b20a0a27dc3751ac513e62de8bea89ef16ac91044cf875e3c9a254c2232299127614390d685ef0bdc740447984ca44a216fc265155101ee03d82de856f0abc15b407f816e01fa024c0e701d601247614477826e47da101c20303610db625f841506d90c6e344831a88eb10b4233c2411b4910462cf82fb097e067427944038b3a47f2153cf55050a09ac6cf83ef054e088c7574401892239721b6c36d1ae906a60848464830306a40c043fb8b3e0bec8d6438f88421c4a1c2c4bf21cd0e0e28f82ea86ff0a842b7437d82c612ea1b8d1f308110db678986aa867b12fc277433b891612246c185cb1d36058c152432181c60f32178c0e30249011617582f1008a0daa182c4db1e6a0aaa180c4c30a8e13c217fce6b08c50bde17b841b22650bde4228415108d0bce80990cb10c50aee024924885733a0c76f42b38812032c72840e980920f3c07442ab843608aa153c5a71b3e09ac7aa8fef050a14646fe825904aa08845d4425b84b2096c101800c8547080c0d9427f866a1b0c295427d897e41da120c3af1d560f4402482ef004e0acc15784030812054c08082411eb509be312853f04ee05b212bc21f0df5094e01882cf0cf201da128d09b09b5093e0c686d50cae48a426d424d9a4233d40da8d108497426426a8d811ee5091625f859b0af9090e10d912a847f0ec41a4920f07ad035e26380f3010e0db40b8804301ad08e68c292011d35082e28091c883e716a424485670b9907be0f781f31321081e03881d3187107f6731830683ef29ac53082cb14c507ce4c781ef058a26120f7c97b131d07b63de886701c6203a0f4c0b70101078e2aa8fee83bb0df477041c381a240f20ddc18b212106e601481c9039e08047ee415f8316057c11641ab869239320d3c0310152047c76d810e834b077426d4155893205546d441a3953a25744e58f11153d05e62aa85ce82ef1564722416d837e09c20afcf3509b905462428f54829701bc1028be68283486c433413b80de0e247784139809a0144629412d825a222c435841110f104b609690fb10c504b620f9010822316042c48258821b086c0c6921903823fe4090822a820b038c7c883cc81f7181407240f9882a413207bc155094103ce1a4854281af01f404a8d790395023e2c3857f04ad02361bb81410d1502260668daa80a702c472b4037895611da00ac2af060d004627f8eee801b368c0d6400b801630340068c0306523f8400f8058801b002c606801117f605dc6038e2701ee2fcc00a8bef026201341ba800d18120cc468d8d6b18022fd418980370bf619fc04480d717ee06d40a5403780ca1d3c5fc81b5057500361ba8131062e0f84006800f24a5002e0088bfb02ee301c71380f717e600545f78131009a0de40058c03006e302492d83e122c900de6018c07011e2fdc734808c801b0c5c079400b980e0de42a2801117f605dc71380f717e600545f781310652002c01b8bf700a60194033806317f230145f88d5b1b9a0f6c275800d01f62ffc1fd822f0221014e19481c3180e389c1bc801517de01340088bfb02ee03dc5f981310c021b3c19484ab1b920d5c0298c051ab605442054053980e346c77440378652141493f8ed502f20c1415c830d1a3a06ba005c329180e0de40088bfb02ee389c07b8bf3002a2fbc098804d17fa014c60584ab01f218ac31185e50d163ecc032800b03722fe43138bf7045e475a008c0f717e649f405e8011181a00dc02d4011980e03dc5f98011034a04b460181e3180900de73b8c01180e03dc5f98329180600dc0f18c0b0376301200ac015180d03e617b815e802b005407b8bf301f204d460583fd1806078c1798c0481f3005407b8bf3002203e45fd8e77017a49f4086812d020a303460583ef07120ff460481bb24e638ec5fa410d81ee2fcc60281e3021a300a082c46901f22fec73b8c0101ee2fcc93e8105002a00440968c0d02720ca41f98e1f056a302425c927f0632260c9418bf6827303e45fd8e77180202f407b8bf3006e016a096c38b03f649ea00ac0150939043607c8bfb017a4a0207cc10502ee03dc07c8c0317e6389c00a801102060fcc1fe8c0b09720ddc39a87330c6d03e607c8de31801041607b8bf3002a12ac2579271181503e6154831306ea05dc7138051002a004408183db05fa19fc2fd806324ed03ce09883e101e9037601e805881af0dd41898dbc811f0cc407b8bf303c630141ba8fd300b636ec02c808917f6025404b8c01003a007c341867f03ce0c4c0d686cd0d3a46f42758642811b300c0f380f717e60dd4713808d17ee0a9c2768bf51ede18ec31a86730ca21534380820b0a4e2ffc0cd8bf8811b0cc47d986510cfe02261ba805b1b76016404a8c01003a0c4c15481ad09d60bfa043c4c709d102161578ee2802b07a4601870b048a022400a8c0d01e607b4043808f17de021406090aa802b))) (q (q (ReplayFast.packedGroup 6 0x2f9c0c683708a5314a447e45c194d63fa42e0826913092806132863a93e72da49048ac491fb2c1458089e311ea293c128c18d01c6094437e47858bb624123c0c55b0a491dfe2ed8b5c8d7b072c63581ff0b9d1a167fc8ea91d1517ae25a84bb067e02dc71886050ae7007c6ac4565899a4602294c7e910021ec45f880e306e30dc415543ad88623992128c6ab0d5e1b6432f825084e306fc29f41d99ab646020b4c1d91e1d005e0b48565002e2cfc57d8b33167613045ff89f2802f05a42b28271168a2bf45a48b4d09820eb47aa8fef0a3211a42a28b4b18ca15cc00b43ad92fa2afc1a6d21314c509c60b48565216a0bac1d68271069a2d8c26085291b3e103c30685d5120514a6138834d16c613042d089810f0a0b2c561851916c2303c0ce8f9907420e8c36991bb16a61b7c68784f70472439c04a8529241a33e21a6c2cb0bd626241a68acb1b3e103c86f818914010d361d28c0f06990eb65af8b0516e60e9419a868508d2418426183ad18ca3fc456346859ebe3d545b88ac7075b130c1d645658b4215540bc906902db15940b641d983b21b722b2c1ff02fe15948f643ad843e167435e8e5f0dd6431a1a6c51916f109c658085eb161105b67268bc7235d05a60b48b3716822bec5998b3b074a0eb40b6855b1ebe36a41618fef08d209dc59f8abd0982165472f84c10d7a199c138834c82db0eb41d28b3b16822cf425f859102da2cfc35e85e7069a199c38385451fde2af434285cd0b9e11a413b8e5f04e314a413846858b562cd420a85b704ca29821d6c21b14c10d3635e86eb21e207044f9416d96822cf42c88b3b097e0e940f18abd043e1af4333816d08d2186c47e416d83c62af410f85551c56173413b857f02da46ba161cda90ab616a42668c09198505a6600884b0a4a16a42ad8f5f1b523fbc143816905862d8c5a28b6521122b0c260821f0b2a176c26c8b5d07463f3c5a942c39ebe11a42ad8fef05862d345a78abf066a130410f85951cbe0eac5a18fcf168d0b0e1618acc859b087c2ca86bc858716a460285db16d63f3c5c890df140206244c44169899a330c8ff840b181a0d3200bcb4d09820cd43bf87810a8a302c89182c3059a1bac36886d71da213bc2788169180e0eac1d680170d0a0bf41c09111021623fa603cc0718c92b365be84c1074a0b2c7ab8c050da616342d685e7043e2b325a3c5db168d303e25f821f0b3a1362606c0292105302e19a8eba9813102c2b28f7898032c1457e8b0116160b2c1d28c0916120cd46058b070ab63d7c60084691b21302e165836d15fe16ac6024c0995fa0e942aa8c011f9a1a946c785db16061c6457f836d160e3d7c8838cc2980f1af4234821f1eaa2afa2f5c2cb066a17ac86c8eba980b0cd416585eb21823aea601c02521c5300657e9151082a1c6457f45658b0245542ee856497ff298447e8bfd831a038c1824bfb96ba176c5b24bf996ea176c5b34bf78bb62c0a5fac2e91eda0f5a022c0451af12fce5a7911b16e92fc6400818d10952fbe469818d120d2fae71c858a97cf488c5a74bdb88fe17325e3c4d1237d2c6622185ab1d9239d47a94ae587ca190a554c4cd0b46480c2e58e7d0bba356c7bc4a9f8196040a51dd14b02050b3e15482ce942f086c7ca49a7999e33b42558ce8931f10ec6cf497b818e1124087496f88f63d4a114d055045113b62768ce68efb168c2dd44ed89da33ba3a7c10923951cce06f83d88e271b4c36e86630c96197c086470b87161732382c5910b2a25ba100c53d0a8608048f84703843e086c5234239847246143124701a212285c20a8a0a8df7176c4c146f78bae2f6a37acbd703822c9a379d22b24591b2e3658c56823b0474090811f18dd0476005811d184d1b36035901e8d973074091811d181d1b0e048805683b3192c0ec46a180e6002a348c1d118590a3e2e6828e8d132f1c7e68b9881eb0c840718558801f494c00780f48bbb115c1c491548a9f1a1c2ee837903ce153a286c5930a1901e61b9835b072e37bc03c468786f20e72341c4bb029212d233ccdf1097519ce76f8f6309d119be82e8244863b1a1c18e465385f6305a09bc653025e04dc6594653984a32c2326c38b234d190e27d8e7f1cd901b60368ffc8c83018c6b2463f897e062c26e463b9bf616da31cd07d04bd18de83d89630c6b06240c589d28c6720744158415103d18c662f800a8c5711f42314623a152214230bc18d1f2918462828e0f23691836165905320ed18161b58fd506cd17fe84c900084ff0eac085827e8bf747fc24d45f7897e3d422b1c5ad08fe1742287c1fd0a290ed61da80e6883b48142c28ea686e33c7437e42d59002202c20e88048483148c28f85a5075e10b484f83711b4a47cc12082d522f506860a78116823316ac157850f061103fe2b18e7c81b7051c90040d98232036c01385b301b2045c08d80a1029e03fc0a681a10611134e5f2802b09a63d6a2f0c4c321cd114648f8421121d0bc608591931b0a0bc2139c45104e5026e04d8be50bc117a651d88e501c62ada2f2ca5f11f6038c58c45e18b66371c93045d590c2038c40445af8b5e1ffa2e0cf910df9154643587c101c6204a29ac58704b5141e9278d8702250416164810489ab00e422fcd1b06dd06860d0825e87e316cc1db848d043a30a42e88551051a15ac22f838b1cf20af429a81131d62) (ReplayFast.packedGroup 6 0x17fa3b9c4291cc104968ee81248bff005c4294515866639c2172c5d916cd07fe00b85d716ed03fe0ff88fe8133145473e4017802e03fc2d087850ee6078c1358d9f050a3d547f78da51b2a36a404c85610ada0a940a48d551d0a0ec428384650bfe0d141b782e517ca003483c45ff8bfe4312120c51904811dce42187730f99210e3a780fe8f0b10dc7dd8d4a8e9f16840bcc55502f2185e149856e8a530a4c5da434d9e02073a0ecc4c103b1091610a856e81ff21441a680fe83b31c4c26d40ff848a03fc425801717ee176c0ec41a9866606a20ecc9fb16ba1c0c5628a690f0a06341d88265021243cc30b8c2908ca1bac0ec833310862daa122c34d048a03fc425874f021614a42ed8785843e27ec5348265031a185c7a18dc48e9f03fc3c2461793f62da430b8a688afb176c424424597ee03fe425882f01fe0d3400b87e91032087c122857d043e063413282271f2a1954331874f0b52156c6d48bdb04ee45e45b1474f96f22d8490c83b10e9d15f6408898114cd09167b481d91002087c0c682651f2a09145b041d98aaa16a426681d9198509161d8847f239638ac0848df281ff0d34425882f002e3da48f38245130e03fc480810b0afa0eac5328b59031a09948b4457d8216087c4aa857d10222de4484c18d20fd2406469890117de242c1d58dd281ff20bc42580171ed209144c3821f01fe042c48483ab14ca06341328f9512763712484c10b1212099440049099002063465e89f91d2103fe2aa88d312022fbc13283ab197a3e5425e80ff1211261e8f38a3d11ce2b0410d818d075625547658ac8848b479c4e188bf13ee275c10d83ab04ca25544ff84bf048a41cc20790fc930307041d8847f23963a7c084833304ea3c54745457d898207042be497f84323e521a6c2850699115619a83ab0216410422a4971871a07f24aac10b1ebe36a423482771b2509162c9821b097e09122fdcf5f02aa17ea49dcf4316ad15f680d857c82db05e40b685cc9207042c86640ff81fe16a40ec48fd8da61b9c87848f59d6e11fc8cd804890870704745453b891a14ea2b4c56901491e0610d90e88ee7212c40088192426213a1aec35d0e671ccc1ad835918891cce693835f188d0d766248d2f06ba34a237fcf232309183624585d08a1f143c4aa45678ba242b42e74245848a136432f82c10e6637b2287c18d12750db62c285890a1d03e607c87b08677085419d434d9b52149211cc4f704710cee6c18e9b222d07fe4868415120107de05c8080821b151413b862481f3038c40040db8596210a00bc01701b603e40868b4906760d34531897d0a322d2c25f818b043610fc7a2410d9096036c19d8017069a043428c836d03ee07fc5608b5912fe484c53241ff8ace24244c38a6d1592038c0ff45678b3612fc1d185670c1a086c0c58dde8c1b12fc4e18a3d1e22087c6e14567874622ac4b3895520e6038c3528ece86db24145b5898316d227ec53487131e2107de21f8d9e821b005c06d884b0b420cec0f181ab02f22aa41488d4b081e043425f81f712022cd453280e30c1904365368909167a04344c341f787460cec25f859b06da07dc10d8f9318d20b2c55e41f7867607dc6078a3c86db0cec0f78c0f12cd0d36795834c83ff098c8d5412b88fe472c89c8462821b0b2c071818b0acd036e00b836d002e03e400b80db035604ac19d81ff0dfe2d6c5b68b7d121a29bc0718ecf0d561a9435786490cc6197c0868a028dff176c5aa8b6b14d20e8c2c984c10436489c37f843d8d5a318a0ffc01702562fe20d5c555069206ac7cf817f0afe07fc0bc40db802e036c1b6cb4f02562d1a06dc01701b603e62468f5f0a75036e21e80db06762e2c5fc80f916822d6c5f68b7c81f3176c59c90f916aa2dac1b683a301f2164c26089f30d4a087c2f3443d8256005a06dc2eb002e155429580db171610f45fc862b0f02176c5a08bf314061dcc4864781967243e448289fb0ee701cc627462b810202e42b745159ab6145206dc55508fe3d7406d453b8b5614ec2b5461b897e2ff22e0c4bf0b36440a06dc47f01b50cee00b8773160a2bf419d8971069a146458188f513c6293c58380e31e221b6c36e86ad0cbe3b3c8408aff07e22ad21a6c5a108fe405c7b58289184642cc735862a8677005c5858bf7025711fc7af80db9eaa2c6425a4017802e04ac30d8f230a32036c19d8b45169225f447f8abf169617041d58b4309ee08e410a856f0aaa0d345a6433b81b6005c095861b0676212a06dc0db15f9186e0f1826b050a3d547f78d950ac215b4152913b1ec90cee28c833b1206299c4c08b610316038c25f830486770e9428c88190f9a20047c9884c81b704ac00b8773160a2c044b88519074a2c1c5278f93156a078c1358d9f050a3d547f78d950ac20cec2b68f65054a10fc06d8e848b8312fc10f859d033a186c86c8e14825704ac5a28afd16922d3c4fa88ff14c6042c0c685c104d225f22e0c21b1f2a37147a18b4a825704ac2e08b8b09ee23f420f878b0f0123f62e08b8b09ee1e243c0c239042a1e042b745c1881e0dc673282f6825704ac5fd88fd06e223f409585c10f0a176c4fd825114d127e625e81bf235d14a62ed8ac48257005c47e852916be2d944fc890314ce0634071821b01ea0aac160865d06de188435680710256318c0ab919516a50dc65ba8a0314de)) (q (ReplayFast.packedGroup 6 0x42da66dca91083629a2461c8d7118642044754b5f8bae2d7a664c081226e18aa5afcb5f10a52e865d18ba11992267a139c10b04e533267888a148a5f07042974cbf9ba20da265ec42f0a4932ee2908b9e996f36ec65b42f78a420bda65ccdf118ee3d624b8c55b1ebe40cc28d8970995332a43fc4cb79ba20dba659c093214d32c680384ba98a707a425d450b85f6142a462c881066a216a04cc5550b52146c04c48bf9186230446290c3117d23f647e8f0e870b176c463410d880604341c24a09941a28245078d3d18a514be085852e977b16740ce91a11e21246678086bc922f2ef448b83ab12312bd657a88369367130426189b2995b176c5694c058bb626625dec3a50746248257ac4191065167e2cf8ae30b362bd22cfc59d0b3e2ef25f3cbe718092ece5d98b9a967b16dc38486d503123c447878b3c99531fc420c87ec994f06bc8eb817b235d223e6b883b903911eee05081128ca71eec447865310e52e066708b8098bb2eb47678bca868f0bec1a3435386a6476c8f04c15885a352a151c5ad04b241f42e84205982a317400541b383660a8c1024c6d9a82066c2e74c6b828e1742203c117029a3e120e1c02b0386032c2034c6986de010403e8367012e40ea631c21f1b19317e3188c7498b3183474d4c4fa2be01f25edcbdb10952ede2c98591176d312e6278c4a958b2b1420a841f1635315e2b5842b0a7505b62aa85ab0a5605b2629c4bf04ad314605181b2989f00948f04099899a0262527c893059221aa268cdcd189e00a462840db908a036c425435386a6473c5279000868f12fc2778ecd09b506e626881b9068d31462688c4a962323ec588807313e1313e1848f831b9a028c0bf4c4ba28e14f2624c5db11190d1e1a38542881b101c192840c988f176444a4c45933211b44cb4c41816e0da261dcc3b1bee2e0261dc78520cd309e2ed8a2e890f121c2418d828ad315a44de4c258bb61f7a610cd570add1ef60ce87bc983f32b46548ca696eb48dc3ef41ff83fe2dd22b2c5530ac9303626584e88c4730343114c1d82ca0a92606d0a91819150629f854100de38e2608c1631d352e96260827e846b176c4a242338bae262a007c13d001d08c611982311a4632e2118c235046232ea119c2331a192e465c88bc1174a104c5be4ae58a0607f20b2c095013e0592518cc41197234cc6258d2d1a622b946954a13942628c469a8a04981f3d347874c0d9116105c43c4c0b9d7e3bbc834456993260cd44d4429983e612ec34182990ad1302616490372041301e7508be51eb51cbe397841b0e5130167dc82e319b60dbc021807d012e30061aa8d7a8cf319e41ec4bdb883621ca095c60d0b5a11fc5ed82ff07160d3c095802702252ffe36a86e91eae433c8914bfd87622f64158846497f70d145f24b5b9d6e2d6c75947378e6e2232568c18303b52afe568841b157d081610285ce97f3130c8d14bf79196038c5084bf38aee0f2a5f8c4c30a8e439a5f7cbef0842106c5404bef94ca10545314bed942a42044cf4be785c63aca5ecc3b1210a3f9a22ec2db08b92f1e3dc84190f692e360c5906e96f316442db4b77844e15d42db4b73835e2db600e805896c73fac5a8d1c90add1a1e00b8b5088bb3ce41b3845d1fed152e2ed8aa4833f130c2a5819e816702cc34341198232449201bc377006d02c60588b6282bb02c40ae46f78dee2f625b5c14d022d2d9e00b8b76873309241cc43b38766442a23ac5a508e906ee13481ba840f082410340af815e49e2029c13500a500de09a803696c70dd4724415d826a0572554c831082a20ca4ffc41b10ed03c64ff834f014203c45544b6185920b1c42a4a4f8142293a5afc42110d92d7620d887a96b70b6c22244958c4a12548c24b59a22a22125abc21f242d2cd621a8ec31d8a471c59a82d3069d15a60b1856896ab197c8404add96aa2b745694b55883e10645684b538b26165456f471185b60dba24bc4970e212bce2ca859115e52b7620a8adc969f130c78b4b4d98b2304460f8cbe93af417c4eb4b4b8b2a41c25a3cb99087a2ec2570c59115c12d1680c87c689030584240454f8166153a023c04700552d0e2ed88ee968301cc6194b3f85960c82570c5930b2a2b8259ec5db17b92cee0718f1e9673176c5534b37843e07046c64b3593fe3ada58cc4871ecd2c4e0e0807318752c26075800a960f394c2428f6b23092bc62eb85db15e12c0e2eb8b018bb626c221ed19301c610f432e4aff819641f231cc5930b222a521eec3dd1cb61732174c5ad0c723d52145c28b0ac23dea16cc2d905d1278e2eb87e085d3131417489e295fb0a8425b4481890212da57dc4c716dd2b367828ba90a7d155e2ab8f7e9597176c4594ac59626106458a4ac38b6645f2306c5ad051a1832480c90110e52af63dd885900e61fca432c885083e219255ac4c124b90446088800c95533f9c1c489fe8497092c89f417f82fe1502530d09d16d5293e75991e31fcd27fe1d8920e93f7176c37949f9928625724fbc09321b527ce91e880c93c734ec8a949d7971a2e5a4c3cd8907a526064028415100d255643d841510d923fe1d888fe86fb0df4052493b9eaa0e447f7490b88f63d3a481c9031bd9240620a886491ff423c0cc44a98952449a2acc3a301c615641e441259e6210a473080df0249210e6cd8e3e8f0b175c6fb45ff8bae) (ReplayFast.packedGroup 6 0x1d21a6c2d91ae642f403a800f042606b41498255096e37f425d42d9853a01d20c0c56d1fdd01d628b807482fb131416c817d03010c8625b84bb08524472180c0f11d650be610d8da0833712dc1f584ba830308840c0417d8b62066c6be81cf039a35041a6817d01460e7c81a83f906d901d667c807485d3346c274420f8bae31220b5c3af1d56261c0b5418f8bae1fea0c2cf31099e0ebc214816ba1322b0c07340aba27a41f412a40758b6a003c17480750772111c055828b050a06b41528d5304a902ae0fa83b9039e45b405540758b6a0ba4223826103ea0ee40e78dd100e902ae0fa8cc900eb03ac26b8c3d24be002c6408c95193600bc0b581e10156083c328864f0c5e17bc0c7807504760612174c1c71a36003c0fa84e90b0e132c16f828b050a05440d682e885bf451402d42c58fc220548a78840848f0b8468d41f5810e06f62908d1a81ff27345ab8a5881c316d45f0400f801e2d140708d21001d0386007826504ce1f1a007cd270a2e003c56b80e1148225a42eb85db15b62b4c07f840f0a42399455f40ff93b2061c31d8ab681c3091c0078d2701c203fc28b83b9035e175c0fa81bd081e176c4cc85211cca25f420d8994837b14846938517077206bc00780e101fe091c2eb81f50b6a0b148649081030e196c2ed863d22ce06f2162c40f1a4e16d41b841f5999207d2123c0e101fe003c28b8d27077206bc0438f4b0f86175c0fac99f1706247c50a8d171745067e0ce8c2a81ff349c007840f0bae2a342ed8a850a4239945f740e1833e03fc28b8d27001e2b5c2db87090cae07d429080e083eb230c45740e18b6e1c2432b80e1030a420460241858bb6282a070c5b70e12195c2eb8bed20de3ccc01987d10bc627d42db87090cae038410c87070cc21c3437285e3030a283c508875d05f206742618545047a41cc279871907c6281a0cfc0ff0a2e349c0078ad70b6e1c343728959151220440ce84c317e217842798a8d0a8a176c54287190a422a0417d8a6281ff145c693800f15ae16dc38483b9035e16d40438f4b01fe131c32b85d717da14440fa888e81ff256454488d714e6067c4e3400f81fe10542108d27001e16d42eb8521081e2b645608e65159d08ee071824681ff03fc00785170476148412380e311d20b1447342479e4240b42db423b84761c242db85750b222cec479423b8cae1a9c19083c7114e444c45e40ff801e03fc210823a81ff003c51f88cf247226fc28b8a4b0b2216dc38486a70d2603fc11dc521147903fe1628d771f9a0d8c52185151489003e693800f0b2a03fc16f85b70e121a9c11d8087058235d47e685b50bb62acc548852b153508ee2ca8d270a2e003c07f82df0b6e1c3437287090d4e2044290823b11ba238446a88a511a6130c5f890e706c20b146bb88da847714846938517001e03fc16f896b10222ce480585950b6e1c1c330870d0dca1c243538693033a130c87384f30a8a014411d82c109d215fc2e782770806176c52c423b8a8a35d41e3857b047609dc312824713910b7e2da8521151503fe693800f07720b7c46a80ff0f86424a07fc8a50a2e23840ce8595102203fc2db87090e1a1a9c37285210bc20c04469854511c60b146bb871911b10b7e693800f0a2e0ee40d785b5070a021c3e18f4b0bae0b7c4b14385801e1f1c0078d2701fe16542db87090d4e1c3437285210e0e198434988110a2e0e141d485e10a8a1c641d389c51386430c4e443a994f629b416281ed07990e9e0ce84c30bc213cc2a280510e32091c16084e90afe173c8c38395848a1bfa123cd75078e29d453287670af60ea41b2823d0476470c1ca813d0c16091a1c2c00f1a4e0ee428b81af0b6a33242eb82df94fe274c558819f80e606741368c3481ff103c21084150a4229947329242801f08642ca8d270b6a03fc0078087098e148416082df0aaa14f415891c1171616dc0cf8b3b0e121a9c22842df915a10843c2400f81fe16541d3800f0b6e1c2432b91c51596067e2f185950b6e1c2432b91c50709003e10c85950a2e349c2da8421083e1054290902f171624145b489830f1247140ce84c30472196c32a80a70dca19840cf85e109e60b7c11e8549001d0e9e07f8595074e22aa456c595115716dc3848657238a24da1d3c4210a421e1207fcd27077203fc3e1852116be175c1d347c38a2245c478340ff8b2a145c69380ff0b6e1c2438686570dca14842eb83a70f861c642a291c51e6637940f685e10f4d1f0e2ca85b70e12195c8e286a708a2178c45f4451915a22c486188aa874f16542db87090cae47143e140ff8b6a103c21083a70a4203fc73285d708a10e9e210840f0a2e16d48e2865b0caa175c3728521074e2e447328b7e874f103c2da83710cc2105421082190b2a26345bd819d0986178483984f305be08f42a483a707520bf409e91a891b7151446c88e3043a236a68bc19d030e01cc61549678bb6277a2f1c5951ec24202288c555236113d627a826904ca259a27acd1704ce14421fdc5db13990be60ce87070cc21c3437284f507f60be42f1496b8bb6257a4b3c96b0846259a693c52119f1348e5a282671a4309a43fe4d1d85420a4c8c7833a9a232a3c08588d8982305846084d0f8ade12ec341817782c605da686c48906f933e668d8cf59eb24672078d09901e1338678091ed22e20a9266dccdb0846))))) (q (q (q (ReplayFast.packedGroup 6 0xb0a0f9c1e324123d542348fef0a8a07cc0c585db04e60b0c2bc857b04362c34594827f18ca2c82161d0e91f2a2f7213fc3f12412078c58d859315ea2cf2139c9eb142e28b20f9c81107f6062447e85db03e3070452c416d83d2013c142856302a23d542348fef0a8a03c400781e3015205b40c6818b128624f44a08ab5129505b6145920903c60a142b181510c1a3fbc2a2816d049e1c240f88f470aea086c2db840f15520be439383b883e320f410d8f95112d05b60b68f47181e086c4f2416d93de285c51b40a990221304054816d1fb606244ab895b12ba09fc4a9416d91fa303c0e08a51066a295a054c9c5117627244e5827f1381013e02780f103d207cc05481f1046a063487485db1f2a26bc0b689ac8153062c2ed8ab91e8e3e54113865b0caa197c36c86490cc61c3c26d84e1097a15c42bb82c10b6e103c054833b1ebe09cc2468ec30a2a2eca139cf5f08d236a413b82c317922ca4576827312650cee0cf8b87126246bc03981bf1ff102a655c89eb015228b42aa826f0a2907ce027896b009e07a407883fb0312176c52c8a7711ba291c38180730b2a07cc5538f5f0676123428a8811038243ba19dc5a911ba29641618a9b080e2044636829b8216070466541f3897e3c440ce8bbd0da6198436f85e7047a04341f18a90833f2bb44bf8bdc8153277c9098a2e809f3c8c0f481f3009e067c0f880f10b6a07a400787c5031a43a40548f95137107c610c821b12c9067e3e3804f8b6a07a4078800f009e15d42ca859113c202a44148f4721623f3c525404f9e4607a40f980f10676062c791819f03d216d40078f230a4a013c2e58c11066212e2027c31104060a24791856f03ee0a5c14d8d8319a6333c6168cef19d2122402781f100c202b42478cec833f16d40f4819f182215b420cc26d0549067e2e9848909164642054cf230aaa067c38c862b05120a1c28a81b11e0e0a5c14d8d8319a6333c6168cef0912013c0f88525015201846768ce90622123a19dc1e91e4607cc0f48543102203c43f18f2d0db21c3419d85b6877334347fb433b881e3994791800f0b6a260429a8c110a55067e715848b06763c1a095c21f097e1522078c1e9001e03c40cf81e31356152c2ed8a2b0de62e144978b270256453a0cfc00f01e207a44d5800f033e176c51586f3170a24bc20d812b8dea04aa0cfc00f0aaa18ac2ed8a2b0de62e144978073033e05b60b68514833f2ba4653819f17a904ae0398e3681e3003c2a181e901e23fbc7aa8151025648242a28469077210645db8455132226d445a89a1134a26cc13f44558516183449d87f3030e18ec207873b06f910665978b0f165a2c7459184c324b90ee64e78a7911be204452d852f153903c60f48f2301e207ce0f98da90ab60ea6144919081e3003c0f4854315e6155c1d4894712ee26444da88b5043607041dc8f691342115407889a4877322d44cd85d5087a26821d4caf307523da441c821b0fe6061c8a7863b0caa103c6c7866311ea0ee46d080171fee11a44488859198221fa1dcc92517722b7c59b8baa87530ea42ea8419077218bc48085e28c5f286421e8a0c8bab39942078d8b232d0ea64f68abb0752178c2078e648aaf003c0f48543139e29e446f88111492296c0e0821f0aae3da4549845501e22a722abc00f0b6a07a42a18a5b1492087c4088aad09862bcc5438549152632f47324549882a0e8c7d1454383d23c2c29ec5550a6b34742b74515813234fc638441991e22b5421e8ade8773232448e8925082a178a1d4c8f9162e2c7420a823a86a716d40c58e910bb624dc0858bcc81e30ec459a80f106a60c02162c889083221da0f4c5d710ba07a41dc85d720f60b1493485db16020ea436e865f1bd22caa1d4c5db20f63b4488c8bdf0a361e12162c00f0772175c1d481e920f61fec12787090a2a1b7432f82c48a2b138426d82c10ae216dc207867883d316d4559800f0772175c1d489630c6a29fc4e985b503d20e1461685150dba192c0ed81bf14be07044088c71053e14ae63b85248a2b3b4488c8ab10a3629c21d4c81510ba41ec28a852b0cb61b6427083a90596267a295d26504590ea679f83a90596146c5d04515942a233416580e31f55144e2da852483d33d2c0f4920b01023acc19044518542343a20dc6f3154a41bc57443eb96aa1b721dcc5d7001e22521d4c2cb058e1a1a1d3c5b50bb62bc45598bdf073f41ec4bf438591c601cc53f41bb897e06ea0bdc17b0a7d08961128f7480f302b403c4371a08a29821b6c4c70a86155c8d8434d8b6625bc29b890a84bb0f347e685d50f6d03a62c2853480eb35f428981cb004a0972007c5210a2e03a40078075081e16d45cf816b215103a6007807501d205447f782f9881e1cbc0c7cc11097505f6211888c81d303a403a840f03ea003c0c7917721520ebc0b5817d07a1063e03a800f03ea03a40c785d705b32d74429418f9e62133c3b9818501ce00840be40e996be01d628b8075001e06041078075054201d4149800f00ea0b640fa829d069a06140fb836d01d20dc42eb818f022e053c57e418fa2c2316c0c788fb124e22e448782f911c50dc614e821317fa39e412a81ad004a1204089434d854212ea16cc00f00ea0d3416c83b9042613a40d68293011d0db627491d1011d0d860a28254869b0d3403a800f0302083a1a6c34d0542) (q (ReplayFast.packedGroup 6 0x3d52169d14121710b3604b83430c09096621b8d9e830b400c12c40218042061213ac5a70b0a162425441958592065212bc2c7063617da111c47d096d07c60c681d8832b0bec2cd8d7519ae1aac23486e503e21732024c04909ae0064011819500d202a2024d16d009209847f78285127618346c18c110549052e0c690ea809301241dc85bd2476176c39b87f10f72218c30d883680930ee4024923b1fde15142de85db0e6e1fc43dc887d106e12fc085821b1e2e078c44440498b6a135c13083b1077216b47f782851eaa124c1f888ff01522d6c54f920f04b209541118bfb0296012403d8444846b0a142b141f18a8a0cf20d4c1c11a3105ee6618d5b0ac905b60b08e7a82d3369c1da8ec6808b0d24022413b89224622092c13b0e1503fe0c9804e8133348c04c40e1835e3c140bd4099813203fc070823481ff03840b68f230bae026407082d3024a1304295923902d2176c4e688dd14b21c0c07f8a9b04ae042c3338f17059a15141d5824504722a4207fc1690bb60ec407f87090b6e103c762856b19b503fe33286e901fe06a474541698bb607c44e640e1824a05a40708f6905e2164c2ca827513b50bc679180e1024a0264293852b08ba0bc2070c1690132175c07041698a56026409281691ed2149c22e90b11e460bc629385b509ae0e7c2f5840f0b6e1c245ff85450a4a15bc14990d282d302642eb89d314be07044b1863502d2421c47e412581320494178823585f2259c909823485f343a42ed8ab885e3175c04c812505e23c8c26084d7247216542ed89cd150a29640e087030a922a4411c82450a8a1bcc47e42f1a0162bc48909268824b0be4092852b1e460264260839f06a60bc42ca8219242643a449f823b0a92103c73287ec85e30bc4874818d04363c3c2f4906c85e327744ea853513b20bc420791f486a70d4c10c921321d2228a1a9c8bd0f02239217cc099098214ac7918125033e0be48588371073e0d4c4e38a5315022a0c10f810b07560e9a1a9c4c108aa087c4e08a55082a16dc384835312a511562a48a5513922a3c68883a5074f37fc5ab439f8a960d021b8d0b1137e290452184150b6e1c244a883538daa3cb217cd0b111a2233c46b88d9043e15220cfc4f7160d049604c85d7102a03864168219242643a44a7409981323c8c09282f906a60384613824f031a09d42ed8709033e16dc2ad8f5f0a360dc4122849486a714ac2da84d706a606ac0bc85550b0215fc2d4853f093a072400e8025208614921a9c5d70a560e9c2ed84cd0aa631c45958b011f3e06fc1a942f9824a14ac04c8f2309ae0be47b4853d08ba20a42ff859513fe16dc384824f0fed0be604c852b024a3c8c2eb82f9096a12ec34181630c0a0e2409d8d831a1e15bc4148a390aba08640c68f9517d10be620784290a1a16dc384824f0ff509d60c68eb8824b14ac04c8811024a402c0d581790aaa16042bf858d0b5614fc0df849d03920074012904319b616dc38486650bb6095e46e8a4714b2318c54d41258a563c8c2eb848f0a7a293409287090ba9049652f821f11c61b5430e866505f22a8c085812504ea2a640df83ab18e2095c25f8ab085f30d0411f855305823e64558412b919608ec5084099873e0be40958099184e135c0c685db033e2e6c28d80f10bfd026679185d709ae11542ca8557013249a42aa824504721454380823b0b6e279c5048708813308642ca8f23049e43840c685db0e12196c7ca85b70db2136c25e85e30aaa46bc1228d3f047202645a38ac48bc716d41d3851b15dd155e2eb852b03560d2466183a688ab3c8c5788555048a08e456e823b195904ae1cf8f23102248e42ca900b0aaa091411c85150bb62a1452c8a9102562a9a17cc455168608642ca85db1236231c47b82f9031a146c835863a873f155c2eb85e31022379441485951e66197c38785b7081e44b489a8e650a360e7c5f445e39e46175c29e881510da3c8c29e84d701e217fc28d889b073e20b22abc7bf0a563c8c3d585570e121eb42ca85d58b6e103c2bdc4b51a1e12ec1098215027618122abc657049e497c79988bc8a9730448c145438cea1ada1a0c48100d209142b786050682360a29ac8bd04762762297cc5b1fb514ae26b841a89b31884094417782c205da267c545181d123e5a590b11f9e402222ac5db11b9106e0c980a887f701cc61842c38312076a06dc21909b102a606d800f009e02a416182690a950b0e00780db015226aa06dc04f07f609a405482c301b616d49048ab287f702a406d82c324122c0a1a6c4bf0da21b5c81c8ed081b7013c054800f01b60b0c1fd85db04d20d34459894512ea1c4c0f189ae87f73fbc2a285db0de60d344af8aa7139a29dc46e86d30b2212fc03986df1b5a06921dcd00b04d22c0a1a6c6f31da226b41348aa68677176c44242f991de24c448488c685a7176c55541c3831a01cc61740a9809e0b0c00780db1eaa054423f8fef03c615144f980a904d240943e987cb0faa1f3c5d287a681b745b402740cb96c2036a04dce711b9a0d32010c4350b661dcc58c84cf1d560b4c07380250042032c0e1809b09060df2161cd23009d06de0db81ee84ff0f4c4c391e907a109ce1318b8c834f04bc0d341f38bae49920f4c5b504d905b62ca923881e3108411d404f83d203c4027816d03c648240f9896b046a06342ed89750436) (ReplayFast.packedGroup 6 0x5b44288261096e1a0c2348153081e095478291d106da05ea0c2c049008a08540b68c77011e21e46c1856d096e12ec4288469071211f42078ea302f72264440885b0a1622720b6c2e306de37746d98fb8822f31dc1528117064212ec7ac8dbb1d65045e61084b681e7011402480e982c6148402d408f8a3e0116024800504c2011479d8892808b01140028519112501160248261011e011422a8524811f00144c78892808b00140228893009209640028d8b01d6023c6648abd0015023e1308049030a03a4047816c81d30124268826104b20014075818501d2084c6c1856d03ee03cc08b817a81d309840248259000a362c07581850fe6169c0c982a5038e044c08180e900b200e400e8631159a35fc0db8c74808b14940248261008a061425b8221223a0cfc3028573189d08861a082230ada456415241859b3e169c0b084b315fa0a542b782d3030a2ea2022c259008a0b340bb84b7011e05b4251417782ee0dfa03ac2210ff1012603a82ab009101d62ed804980ea012400285211125088642d80eb0aa2020435087c080eb01d411085db130609a4534422180ea0124428407580ea0884155c80b04b709a43eb42218bb601d20d4c34923c101d603a8049111501d611082ab07e20c4415582210b5a100412d8517061a0a2c0248261050a0bc40f187f90c46111443c8899107e01d40d4889c85570124409822104b6145c0248fef03c61fe444087c11132151441f8f2f1139096e024800511250886024921e83530bec0d4417f8b2616445d840498a320122079c34b02fd01266cf826100923fbc1428f55051615b415280f307de0882006c1ad180600320bdc6531095012628f80050091023e2d3856d248a0ecc0474049988e2212002c00500921d0c0bd41ef9e5a070436988fd0cc615147f68e3e82f705ec0028049102505ee0028049063a062c0f7817b0aa220fc43584d705560c1432e8577097e1ab41e58899149e083628d885082f7083418e80050092096c06f8f3102f60d4e21a845118ed05ee00284d70a4a16c40bd41ef83de1fe212dc7f9031620fc15583050cb612fc36c889904b63cfa18ec00500921f7a12dc5b10a36330c2b282c10ee6356a106c0050092222c3fc85d91142078c0f7c353107d001613085a7000a14640f7820d0b7610dc21d8f3b09ae115412d840f09aa135c17580eb0326052c0658c7b09c203e436d8c090d5a201c42b8b3f0f69096e26b819306c2135c3f5880510ce20c443687b310be21140f8825b068e21a42a280450c560bac42a80cb038507be1308005041a169c2dd84370876103c3e8831d09ae0b040f782c906ce0d04022850f13120ccc267431d8f8e1f2c10d83b8808b0d14022420d800a08341d3826109ae11541308f3b0b4e16ec28c843b081e0dc418e83c705920f9c53343c789ae0f1c35586d91e7e068c31f8a22863b0c7440083e78fd22134429882f097e3c442cb821b1b850c7616483c70d561a9436c86b11e7e0c7426e84bf0fe90c7631b818b063a0f9c4e443a784c2135c2d380051e7616ec21b8519041a10ec2078861074e11562d385191e761834145828503c60ed619e80f2874f0d841d383b514c50e9e1d383ab10bd0ed64e38a8115122a3478886b307cd0e9e433883110da086c12d8eca841b09840028519041a169c2dd8519086e10ec20787cd0592097435586d91f3225847cd8948841b09842d385bb086e10ec2078f3b132e25644be8995133a0bec1d5859b097e25cc10d8e17041a15142388fef133d0dc61d283a310dd0d860c58886869b062c604431da12e274216fc2fb0503408418e86aa84eb27e44a181891395096e2cb8599171d04463eb87d30fb61f3412b87ce800b367c7e9800481e7169c0888254800b00141308495054a0a1428c852305bd0366005863103ae323a002cd9f1fa6125413082751b4a03ac1ed85190a4613440f184d70326367c2d38e7b054a09dc140800501b20edc29b91f106c2469412d8eb10a7e03cc92784691ba236ec2a281b7074e07b49328597069a1c6c2e140d9892a098415282751b4a03ac1ed85190a4613440f184d70326367c06c8371196e37446dd8059036e1b2c00e8d7f074e49942ec87b886e309841da400584c21254152828104ea36940f185230a32135c6cf840f0b4e0dc400283b70a6e47c48d2825b01e6085c0f783b982961152002c2610a46078c13a8495054a3694075852709ae064c6cf87e101b20ee465b8dd100b21b2c00e8d7f00090dc613082a504ee36946cf840f0b4e3c141b88361003a00941db85410fc215140a587d10f9a0b2424744959fbe367a247c4550af215d426e86d30db61c5c35685c304ba311222ac7d10f4e03d43e343b989ae1764379427584c214642d383b9042615b4922827523e2023a1dcc2610a46367c21f83b904ea3d646dd83d6882b148c26a43b984c2146429183b596da0dc2110c165052a08821b0cda306e108862d38185035a0d841694185804a08840c2400585d607bc66c8c2f000a337a1cfc7cf05961f420a5c14b073d0ece13a8ce0874f002c63a8c7d18fe31ec3188642836f0bac7ed8205036e2d321cfc7c503161f8a15bd099056d0a8e01282210545023e149853f248a023a1b8c1ad22b630721a9c89d03e21f021a1c5d924c90cf651d8d8102050c6e84c83b285f3355415242f18926))) (q (q (ReplayFast.packedGroup 6 0x1dc01b811f089200d60448ccc801302ec66880b5186a009c682835f006202c434e867f0cee46e41678035196a0f0c6a68c84800700040048d01016a30d46dd8cff066234141af80bd19f6009c0018d0b0a121a6c2f783b280070144682837506be011c67e8027014e000c24f8211094a0f6c1cb8d4309f5011e05d8cd1017a33ec03080af0bda0eca001c0311a0a0d7c15480270892011c666845b1a063f8c308868f07b619dc00183a705a1011e682835f0176334401380a7023e069c12980c1018a0f0c0768c84800702ec6688d0506ea009c053809313ee44742528449072e1a6c30a868d0bde00dc2828fbd0006340c642845b019a2bfc6668137021d00de05380931f7a01dc28282ec8013000404b83ed064a2b9475f40018002341468484ab00f1000668480011a0202d461a8079001201840288d0506ee009c0538097026a00dc02985f90d32376c1cb835706b60d7c05e8d0319fe33ec01f832f038900de0048d0506ee009c05e8cfb03c233dc026869d0d3619fc34685ef006e340c156835b236a077419b83e5199a112408d8cb4806f341404a8539006e3ddc7478cd2806f0d5c1af864d056233fa004cd0b03ca01840288d0506ee009c05381e701661a64345808d0c8204fc67e80d3199900060428d091a0a0ddc00085f50d460132000cd090002002468182b5012202f405d8cfb19a2079c0f08d0b19ee193429c83571ad23ddc7de8cd3190a466c0b88046801334141bb80370d361a3400481e5817a33ea004cd0503ca079c67e8d0b00123f8c224844b16d6333201bc0271a0a029c1cb835b06b230d467f80b919f6079c01b40018002021605a8c34809b009c68280a7073900066828d0906ee009c053809700c2000465a804d027e1a2c30086990d9e0e5c1ab835f06b633fc681840b089211cc1ed83df063e341a000c00100f302ec6684037810a342a004c08519fd00060308d051a120ddc0138095006e0f6c141867500a6000400480bd19f60a3c681835b00f20ce40eb81d30a4e334c7478cf6851f0ca46ad4283804e34140538699072e0d7c1ad8cff1a060c8c6ad40379a1204d40308d0506ee009c05382830d1643dc34c8449072e0d5c1ad80368507055c01383290f061e1c1f984b8804f341404b8311004e341c18c831719fe340405e80b501760abc0428cfb186a33441838d0b095e0f6c0f382ef1a120a3c09a8d5f05060fe40268cb485df34140138d07017a33ec18b8d01063233fc0428d0b03ce0de41888097055e0c1c1ed80bb19a212bc05a8c3500c2029c0498e41196a01340988dc9078e380c1ad82ed990a0334681428f9a0a009c683831919fe00fc18b8d01055e02ec04b8e590a06021405e828f05490a0e682837700c2029c6e490f706ae0d6c22480378816340a013c2ed0622341404b8027010a004427f8cff07b60fcc1f68dcd196a342405e80b50176340c3998c37009a33ec61a8cd1076617b433a86c900a60a0c01b81e10a4e16f44f48cf6804f0bb418880971a16009c68482ef19fe0c7c1f98cb5009a04fc1dc43c7824636d48cc428f812602540488be5051d0ee66828379014e02f405a80bb19f630d466881e700c2376415d42ef804e34246828379014e02f405a80bb19f630d4668835f076612ac87640279a0a0de41768311014e025c0498ffb24220fb467f8d03060e019c1ac8027003e015405e80b51f0e334467d8c35196a0ecc0f3804d02623762176c3111a0a34041898d1b19fd0716158864d069e0bbc67b852709ce071466942bb807e0ecc1ab835b1a060ac415d82ed079e32121d9cf771ad6334a15dc2bb1f7e139c66940cd823e33340668fc8874f135c00b4385953e32d2069ccb501a63a7215dc2ef05760d5c7de8c848703001404c896c86ff131c1a483b718950dc611c855504890db63568bf286c3362c04c855081f303e4422434b932629f40c38a048683116c8df40458756011206cc0d918bd0c8600e8e54863b111c5cf8ca2862b33bc68f81d718990c16290844485a7492c0028818859b09e420142bd8382344c6f642b780321b0a150c51f10a109561c289d28427084c28882551dda3c1a12ac213098e38ac1c4806f09d23dfc2498d831e0d088e290822109d239dc2b742219c7615ba109c21305620af411084e88427084c1a742219b5e45cc109d0c50716174a0fec3090a06357c1fa81fc840b1fe40e0883e84031f4420f87d683ef181c33d83e5070249447e141c7980605ca0a3c1470292405a0dbc4b31cde11820cdc7bd0f5906160fc8d9882f7080c8e48d9882ef0c34185809718cd05b615b830a815716b414280ab1ea904767dc800e822f48743fc40f3a33e0f4a010cca1193a0c4c64f40058042001438f874304d21c8a002c51f000a1cec010409b8872367a047c205182e0c4c08e8cc7023a30646304049840a306c18a8c16808b11ac6324021809200841308044804345b40248261004201160a88fef050a3d542d682a31c5202aa010c0210a2e0112010c0450a420984024804501e6008408b816d0b66023c04d8075042a45140cd84b7098e080482d91be82db447c26a411784c20124010808f008a058c03a81630a4205dc302809b20b60d54150902681e7023c0248045022e03cc290915c822f023c45084f9009209840798117052601140478049030a120463b8879042a) (ReplayFast.packedGroup 6 0x4c0f18555162a2b4c10f8999005a145c28f84c717322e742c88267150a453c0c386550c76198c1378026805b004c0f1899915a62e5c04c8b9d0a322e6454283eb2115004e5cd899900262e74542818704d22c5410d8de91e8e19545cb86630a2e45bc5cc82770b22130c31d8d150a8a1894013c5211715004e5cd8a85030e147c5cb921315a607bc58a40098fe620340c387d8800f154460f80d91409000e2d7822c8003000403b8001065200d46428cff004e340c6828359000e341c1e2831900062ccc01c83688007001c01a83d8800300040168cd11aa63414001802d19a2000468080271a0600d464284a51ba230d400980ad06b635140908311199a002401f400387b600b46688e1d000334040168cd1000232d400183e507c234247178d06800700bc65a80271a06340402391b5000618243468505089200cc684844b199a00b46688143062249b46d540339a02009c68182ad06f632d401780470606000c304868d0672130c29385050892183c33884eb005a33440008149006601b467b804d19fa01440d08ccc80a315140138d03089a09ec2ce82371c2901361c885cb22b100ce68080271a060ab41bd8cb5005e011c00186090d1a0ce429391b5062200d464280c300a2019c0008f490bfa334c01985df02ce073a001ccb5006a32140168cd1244a000a023c035190a030c0138d03055a0dec000867d0d021a346b08339245e3f0c23b92250a4e08bc6848ccd19fa01ac6ab8f4908b2379c2e48918805f34141ab80271a0600b4668835b06b230d403f8cfe805b00040168dd71869009e00380271ba230d2013c035190a00bc0138cd0805f011c03b8cff070e341c01a8c851a0a004c1af8121199a00bc65a8053015a0ddc1ef804c808f341c6808d05062e011a01fcd07006a3214000814500ae006c01f810319fe3ab492640479a02341c01a8c851a0a004c0908ccd005e32d403c80851a12129c023408588b60e2422c817480f300d464284a5008e014e684845b0341011e1f08375027e07dc02386b90bae109a017d005096a354a016c035190a009e09180139a0a02b401a8c85005a00bc683805319fe0c641e28e35004e17c400980fa80ef000475240538002351a017cd05006a3214016805300ee00bc6804077815a00d4642802d064e0fb41f98d09196a01e406186090bde180c71a807701ca33fc1ab83c3007e381a029cd05015a00d4642802d00e2014c68083271ab6340c1ad837300ee17b42fa86750d460e6c0428d4f1ff633442558d08810b12941938d5b1a06341467f83691fc611240428d0908d6215a042ced3071a055424d40539a0a00d4642802d005f0dd40298cff06be0c4c0174079806a32141ed83f3246a32d2029c32b00020172026c061006a321400080c3027e372c8b181df0c121b342f78fbd19a1011e06183e51f5e3f0a01bc149240d00d60008dce806303ac07380d107a100be056925500ed009e1af8252801300046a38cff19c60f6c7c483311ad63f4c680803919a633ec61a81d70c85001e198805b000302140038d090176334468284ab06ee009c053802f072e1a7c314815d0012321405d8cd10002024c08f8034805f34141af802f19fd002668280071a1202ec66884ab06ee009c053802d0246002467f802f220201da017c0011a0a025c1ab835b1efe340a000c0070002162423080010126493a004c35f220238d2003c0bb19a2000404980b5186a00bc0048cff1a0a02d461a835f017a33ec00080070176334401880271c6a17b42fa86130d4614246858037073215341088cb512f6333201bc0bd01760a92004c0bb19a200fc05a8c350012341c01b832d017a33ec0008d05014e0a942a68ccd02b20aea01bc11f0246333464283cf01dd002605a8c35000202ec6688093001200be08f924f1999002605a8c350002001c05d8cd100623414719862d0d46002401782af05623404681835b0161002668280bb19a200040038031095e02d461a80bd19f600240ad4031826604c467e8399196900be05a8c350002160c2c48091005e00b46698c85019e3672004c0010b06162404a81d30011001e0038cff07b6009c68280a7016a02ec0188c3519a234041f683fd1a0e32d42578131078e321401d80370be2182c35d8477084a33341e180ee806f341471a811f1fca3332018c00719fe02d461a80311a0a0d7c1ed84fb0cfa1a342f78036801347c467b4007800e36ec6834007800e103c00085830b12009c6828091017a02ec01f8cfb19a212bc0048409055e0c8c5f291571b6213ac2de85cb0a9e342a004c0010b06162412480d507fa3942003c07902ae02f41524003852a33f2000c0031a0e00040138d05014e024c05a80bb186a3344257800719fe0d7c0048123023e321466680cd0112340c22483730a863f8a004c0b5186a34140038cff06be000c68380bb19a212bc01380a71c6a17cc2fa86290d460e5c0458e32800f001c6808001012e0abc19181fc800f02d461a80bb19a2000c68380011a0a02440048cff007e001c1ab835b1a060ac42ee91cf23de0d042248ccd023e04bc023810f0182031c5f58cb507fe41f2023c6190d460ef2003cd0506ea02ec66880b5186a000c6838001004e024c058869d0d3619fc34685ef1f7a321401b800705fa0f6c1f08384806f02d461a80bb19a23ef464280a70126)) (q (ReplayFast.packedGroup 6 0x3360ff8b67158e2614166851916e102ce4c2818713f902861358da4813703c4009408b8516168414281e305e20fc41da4085843606346f4865b0caa1bb43318f290b7e45ba038cf291e8245ba02ac2c703163ea413940459e5611fc022918302c246340b1918b014901168c180a1012e028c23f82ff024a12d42c081b700360cc402a4033887200cc2158879086a222c2908893022e011444e807105b6443c11f8333110234dc360851b0da23b4444c4071806610e4022889d0a42045c44987f9086a222c0448071097e146c44c40718bb222840d282091e0d011621c80330a42045c44987f9005e1f0421a842b10f2222c2608071008a0b0426f8713107d01c621c80330a42045c44987f90e22443c0388333040a3a52022c527005e1f0404480451d66037c84c808117b2197408484d8808b216c293888101860eac0228d370a8a1b042ec90f511423fbc4154081845a08ac00282191055011e753800e806b001404c40338bb610d40198521110a175c04c81e3111900ce21a80330a422212019c435087201ac21588710b26103c2db87090daa22247879063005d00c620e82e309ca0f647b68030805f00cc406802f005900ce021880b0a3e403a016c815005a00cc023880c8067201401988130a4620040428081006a0b2401988130862163c40487c71f9a1aac36c8f3f0fc5021640280331026148c40082c9100e44bc28c82df101d011e0218034805b20540238803011600b2023c8152466148c400809b0e46010c4068033102610dc28c8047101d00b6400881506ae00b44058043101a0214019880f1026165c25f85f708ea1b4c40386df05f6096427987fd033a1f1a056c55f1d36124c611409b806a2052040c0350116200404d8813081e146440787230102011e2bd80468103022c400809b10261464407851f0102200a04dc03308462034021880a8117148c9194085901a00cc28c8812810300d440680331026148c40085f70da6198479d843104c21f1c6cf87fd059a1ffa01fc0ab05462ea2017c4d7005d00ce26b85d7102a00be01f8803001202043ff880d0066022c40287e3059600bc27085450da61b9c04d403381021ffc4068801058e138436986e7010a14643f180330a8a026e2b68f071e522042042c80d10020b1c27086d30dbe198404087ff0f8e02143fe809b0822201c60a82610219026e28c880e811702042d087ff0f8e203404284390a3a1ff42dd880f043e09842ce819d1da23b2c36986610dbe043411e926b07c6201a042c00504d6026c12c88011016064c004839319d102061ab8813009a03fa021c0cd010203a4042804280ff00144de80b31021010e03f852100860a8203fc08b0086147c2908517113202b417d8b8100fe28745e0854709862a5c90a8ae3000a345458f40ad8086147c45080ad0a3e022c021889c815b145c021851f113202b4261854709de1b8437482050a59033604080e9230503260c387f8818f03e40f682fb2365031649c892d066a2452061c8c51139020604080e9096d02060748081097636ec06140818102147c29080e922b9030e6b58cb92339010e021800f01d235ac25d40819e46010c045835101d2120c2428517090e451404080c3001e15bc0c18e8322b20a9413085d709ce13943b986730976103c932800b183e09545888b890c75030e28f84851e46121c021808b0a2e45140748075085212ea060c0051a4502ce1318af8808703a404584b70976010c8ca91830a3e148403b8d7b088501de82d8d588087147c021852101d212ec25b8517011603048af807d00ee36cc00f83891f7202cc1aa40c18a420dbc17180e9097612dc045833f0167021422140438116010a058cb0b16fa280c537898b09863452057c34b09d902b62cb859b178502362a383148117022c01e81f48117148402c408990b647943e0408588f612da03fc89913460bec4c5404389ce145c1b78043189d01e631b89b7146a061c55740098296002203bc36b22be1812036c12d194501ae00290a31115014e2ec882c80a31544584404d800a348c40984791055011e188804721ca15ba023c311007e13ac89b805a807f011c78388110ade151401f851f101a1f8c0a588fd03821ffa01fc813007e1c8c0238f07102208bc904893b1eaa3fbc40784690a8a1644261923b094a2c1c11a8c59182212ec3ff880710123d9405387e30f56103c08583ab00e20fa478b81270192189a01fc047007e01344098099101a145c40787fd0f8e09b40ce8b51000101363fe8519101e1674023851f0f8e20340ce84bf0ade15142aa84f110222ffc3704047807e15b40c087fd008e14646cc880f0f8e05ec0ce82970001011e0c087fd007e204c04c880d0a2e1f1c7f5826d101e0674000403f807e147c4068519101e12fc00287fd0b3a1f1c0ce8047048a151427886e10daa3c443f140478a46016a01fc0051a46204a01ac5d9101500be0178033900a203c0198807006a148c40040358b4244bc0ca40338ffe201410e8809074a12fc7f787fd043e167437c86d91e221f1a017c805029600bc28e8719043a200416a90dd101100be403814b18121474400402d8bb22052013c51f1b15004e5058013201a009c4cc8a85005a2b4c0028519162a2e648a78f35211500b60138b9713322a140c490810cb61b6428c8ed11731009e28f900d0027) (ReplayFast.packedGroup 6 0x3fac00e8025054a17947188541142a30e40e08ba682430234081877d1b3e0484000819d0fa104861058d3904063dc40d78feb003a00941528e310a8204842a38d25062a09e44f34121902229745fb82791885041e3be8d4b1e12367c0ce8263000234e410181b1035e3fac04a809f014600740128029054a351c250830f020e38c4518408d811a352c815408d805e0f0c081877d1b3e038c027819d04c600041058d3904063dc40d78feb003a009415285411c621efc046925e8207037c3be8f091b3e148c28f81031486292c51e8a4905f6047c0908a40823f16ec2c083d28207037c2dd858107a6367c081811f11d5040e28f85230efa3c246cf80e311e623b408188e705f6048620982c90501047e0178d9f01c62072081ca4901c623c201ac103006a42a42908b58806b040c08f8043006a117420d41038206048408182c501321834207873f096a1224145837c8207040c2da8bc7215e32a40f88af482472a649048a948207175c091810305b1048e04c840f02061cbc0c78fee820700d422e852a806b16d48968035020624044c0913121d2086c55441038b6a0bda01ac5b5000a00d4319890104ce040a090c5d7113d047e0218bda817f37b441b40b7823e12dc24480b70b8a463c0349190816f048c8c38069024202dc05f8cb7097502de091918700d2048402284b5096e049405b8f64817f011425980bf1e0e17aa092cf07065602e41b74123891631ac8c741219d3602942e781f90add047e6e880bb1a8e0dba08dc1fb030904461d782b28097012c0cc410d9bc63d6475640fba29e20da077c2190e2900660118019032103b6859834e811700cc222400381da20e4001883f0bb6175c41b8841008a026441a802f011605444188aa90fce09443d74003809e000c28c883a800703b441c802f0116062c76886dd0cbe09cc40b80050005022e045883901db03b428f883e81db176c021883681171c9c26b808b107e176c2eb883710823da404c88331fde482400485930a8a304441d834718ee033a045c02f01da210426b804f031603bc28c883b1da21b7432f8273102e02847f7826b050a3d5449d856d01160be2077c18b01da21043938437075a01147fa8259106620d440b83ab0432170414c883a81db176441b82590a32205c41d804f097e09cc0c58f368023033c28c87f5009e052c07680110fda10c4658401189ae064c28c83db01de004475f8afd0add03be17d8cb10b72339a076c00504c61f9206dc18b045a057c1b6865c819f1fa407d801710a600bc2ec88490166036c428818d019e20640778f3b0a320984076884c81df033c40c80fb002e214c01780ef109e036c42885d9109202cc3948519109a043421b857b04fe0e847c9804e821b036c42880fb0a322134423802f019e206410c80b3108a03e41d1866e819f03ec00b885301b621442ec88490f6200bc1358d9f04b220bc79d840f108a086c06740ef821a03bc07d801710a6151c28c884c821b03ec05984c1009e1fa401782d31a2a20ba07dc51f01df214406dc5d710a6005c021857c80e3362c18880ca809f03ec08d804f081e036c2dd826100e2040c3ec80ef073e1f443e7802f04fa1b6c36e86ad0cbe495c11440db80e2040c3ec80ef073e1f44017858d0b4616942d387db0fa61f2425f83a301b503be07d852300e2013c20785190fb6040c3ec87cd01de04443e982fb0f9e1e9c0b687c50012064c62983fa81df040c027840f00e21694233404f81f6013c03887cf02061f643d392570a46090428c811101de1f14004819318a62d0207dc0710fbe013408180fe809f040c3ec8071005e013c3e8839f01f601340048fb081f701c407d85190a46047a07dc07102061f64027839f0fa20f3435586d9005e3ad478f404f81f6013c3e98f310fae176c79287de809f04841308071005e04343ef8593009e16dc0c18cc4821b048413080710f9e040c004810c8243048c09087d2824703ec79887d71b4a3092090c0fb02061f6403881210a321f7c2eb87e124120262090c12107b6040c3ec811f0a4a03bc65141218066328c291804c823f1f3401780050f9208643e781030fb21f6c2fb86dd0cbe002411540fb80e203ea08dc5190fb50436017822d1e6a040c3ec84e11da20b1c08640fb81d6040c37887a70f9e00bc3ec87c50012482c0398c3300660f3c3e682c7038501c63e287cb005e040c3ec818d021e1f7c07d87e10b42086c28c87db097e3fcc33386eb00e205e43ee40fb821e1f7c01781030fb21f2c10d87c5001203ec113865b0db2146476887da81f700bc08187d9031a043c3ef85d90fae1f2c3d382611e76148c3e981f10f9a1f7460480fb0fa1043e4f181030fb202643d385ad03c61f742ed87d7008a31b43ea84070f8a00240c9829b0f9504363ed851d0f99040e021851f16e903ee29182410a32040c07d830b00223f72081c71f086e15ea07dc0fb0e9e1f8207dc5230f9a09043e987d70a3e14643ed82fb0b7a11bc07d849913ee0d2430240fb8012064c67940ef886e10e408840eda0ea4382074cf0b06e103966f18cbe81ab2b842cf40d38b5225c2068c0e3074a042c4818f1909f903364c58233131a005c02186fa816702cc0028ac714d6098c4c240b3960a29ac0ff80b31bd21954330890704362d9c06682e51b3e103c13582591e762d24067c559108d)))) (q (q (ReplayFast.packedGroup 6 0x2262062c0c50193145c44c40c580ca222c90f806389d615540f18063105501f603e802f0192013a03ec0030ff201340278065005e37a432d86d9018a0d2466188991e22224c06b852106fe3b0417180eb088e01f2062c0651116487c0278065005e03a40f185fb194e20ac136813111310196017804311260194027804d000637a432d86d90c921fe4033cf11113231c42a981bf220a15ba032c043022d018e017804f04da03840984061808a32ea02fc06300ca040402f8067021603f40304067818a019c02f806300ca026407c800510223a443bb406780be0314031806500ce026400285d703c61dec748876e80cf040408580fd00be018c03280618ed63a443ba405f80be04040628067013203643d087710b2a03f403085b70bb6103c01a8e650f2d017e08080c500ce026406c87a100be176c29e879680cf03ec062806300ce01942eb810b020e1da43b78fef1eaa078c2a284691022114c878410b818a175c08080fb00c6019c03287930f423fbc7aa81e324121514234879d0e7a130c2298532820f062c0c687468203010c06285db0e6903f6062877104ce1d4a07dc0c500c6019407d80050bae041c3b787590bb61e6c021810103163a443bd40fb81fa031407d826704ca1d2207dc0fb0e9503f6085804301fa010c062806300ca176c017875f030e3a4441b410b818a02640804107818a001403081e324120fc401a8b790e7903f607e80c4820303142eb87a10bb601143cb40fd8bb61d4207dc0c5000a09a43b140618e1203ec3b2864700c201943ad8ebd0e9903ee38486651ffe00ba07ccf0f05ea3a3206cc5d7018b031406c800b086e1cac005840f08621c7407c861f0d5200bc07183c907461cb207cc06300c23a5c01740d9818a03e406c87a30ec23a34377864b0eaa018403282c281b31db43a2876100c6018403287791ffe19a433586490d2a18847fc8e970f3e1e4406c8ad1010d03e6021879e818b031439a87410016018c39880fb005e1cac216872d01f237d207dc02f00ce018c74480f98d8e19b47ff872481df15b415240c580c60184062876d0ef23ffc334866b0c921a5431087451d2e04a43c880df1d661d8406cc2c100ce01840328ff90f3e0d8c171878c818b00bc392872100c201947ff86690c923fe428f8738817f176c05dc7b90132176c05d802f09ae1bcc002824f0e1202cc0c980a90132078c01a9209005e135c2da85251c96004c100814101c606ea05dc5db0bae26c404c80bb17c63cb436e865f000a03ec01740bb8bb6175c4d881890132001441b80bb17be3c4436e865f1bd200ba05dc5db0b6a20dc2eb89b10312026400284d718e206fc017819304863a4405482c1021635e45e640b3800a16dc5bb85711e6d00f6207816b0c4500ee05f802e8053316c062890d122a24d41c98d2e8047089c01740199bd220da003cde30052008c14282130076006400384e5007a02ca01dc4c9057d001e290801900460a142d68c0d010e1af427b84e909920d3c2c3851f001e0a2c28b80b11ef6413c12f856d07de03f4750803b1ba2043400340b1835a3bfc60640298a2e13dc2908119061200a400f84c91f8d008e0118521007101be05888988047148422f401980d23c34290828b0046145c0d6851f1c8601bc7f7856d0032003c3cc87950f4a1e3c3c58757066a0e4c12640b396de16b45f2802b0b1605bc12f83f71ea9023604c886480fb15440968c8080930ca47e8400b805e047c291808d00fa013c00583db1b3e0bcc70880490a3202cc640924103da03e417d819d19e2049466a40b3830e497c64d81b516e63232046c0eb00fb148c08340419d363662005c04f0a32002a013cec7008205a2005c52301de002c06f8d9f1d56009a024c29d0119009e92f802f004e196c840923e804f1b640f68f11004d002e07785a5011a09846cf800b1a7206bc7b881b11fd6007401280290642025404f80a302020c24204840507420edc234807d01b200bc00187a912061fba005c0ef001604846cf85a50166346c01c805b00b2024c05d801b1ca20edc08a80cf0092066a005cd1b0242002a059c11101d5002e87280391eb20374641800b0166075c639412180b6016404b925881df367c0468261103e21d42ce802f033a049c077812f108e346c7ac8120825f207c0bd812f10f5049e3da802f108e037c071812710bd04be13c8002824f346c01c805b02ee0f5404980bb20b2023a090cc8b191a0c6464341079a363d641ec40b39916002c6448643190d023601781270b7616047848523011a047c099408d8166013c0c5851f024e02342dd858107a203ac0c98c808167013c28f8523016604843be8f091b3e041c0978ebf0969041e28f8d9f104a148c09381210b761604784810702670f441794131833a098c000412f90e6064c17d88250fb200241318ce6824f367c6a58e771aa2351c6d882a4824b0c2c186802918a1048628f811f005e02343be8d4b1e12367c0c98121177e2bdc5ef89bb00f2098c67584170a462dea090c1930bb22bac4d6922b0242098c675852316d20c64674412195d62f545168219031a415a08fc5231961040e1a791e0811b047c046877d03d90236046811f02061f4208fc0df023d040e090810304c600ba090c5bb01be16041e9808d02061df46a58d9f0242267c0ce8001041634e41018f71035e) (q (ReplayFast.packedGroup 6 0xb7422384e30ad600dc02e85ad05ce03ac035829f1c6205940128c3d24be01b602a806c804b07240e68025035101ae2da841880bb04ec2e38394806f003c00080450b6a015c16e84470ad6162c01b82930a9a1184061856e806f003c02285b500ae0b748bf82e7068a2f942e8826d1a9200dc1524057801e00042da8061008a13a42c2857f0276015c2b5805d0ba201ac00391de80d701ac00381e880d713a42bf84c5099603ac2da90d1036608c4920806380da176c035405d8dfe02d41b74057808a1104223848d0a6e1032028c3b11b5e3a0c03987bb17b100ee2ed803a8053005c027400d916e229445388a90e0a2802003c51f0052148415b81bd0a4200e400680a30b5a31b402180070a2e00045c5800500a202f42b7854500ae13941b78c3d001e284c0374051851624ec052400d8b5a010c00385210a2e00041458093051a413c2498153001a097c2c385fd00ba13a2014c0430002001c2204001848e010c28b800118ae3b0c290851f088900062908f591f6e01fc14285170002157c02180a3013e408c28f80d522ea01dc6bd8521080e0a5414880af233a060c832805100c600a2057c5211eb101fe0008043013e157c03b85670ba2126c0a98517016201fc28f84e5015e0c141ec40af80ee3db489f407f89d2161c28f856d04be106203bc57f00af148403f4051806a0142000c04300ae13a4791851f000201dc05785811d06039c06440af8b9e17341448cb30a51015e03b8001008615fc2e685211966015a03bcf2309ee125c8c840019e4602fc2bf85cf0512000427b91908003028c05f857f0b9a01dc2e78289003e3c8c28f8043013e145c058902307ba32cc5da82971af61394315800f1132018c1ae80af000102fe290822109d1018e00b806280a3014405f40c9860a0f5205fc02f0c760322051c555098e088a04fc09f01460a1c2b090d48167175c03c409d9b5e3a0c1e0407f81ba0ba201ec03d008601fc002809d085e135407f409d80fe00f404e8043000a03fa04ec0690b1e12d42438d0f0bd500f601e85d7013a16d42ed8a33017e1bdc0be85211875027601e85b50bb600142eb8a33017e1bdc2db8591217d01fe01e85db0bae2234002807f0bae02742db85930b22287c091818d0165027601a895505b20d4c63b8ff7013a3c6c716407f808647e201ec5db000a078c904803d006a16dc2ba85930b2218e40bf8a1b1776010c8748bb6807b3d5424280072412000c2ed8f55090a00bc10d848d00fe16b42da800501fe48ac113865d0d5a0364725803d0c7602cc2c88bd481b300bc2da8013074a40740688c97079103262ed8836809705cc025819707a9017e02f8dc881870e442e580f680a700bc4218836802f030401780c30a3e098c00288250316014c291801704c2352c13180050a32209c06484371b4a208c40f825709aa206a064c005102e086c1308d4b081e207416480f50f59014e0648263000a014a064c263000a208c0058263000a098479d84370876207c40e88190a3e0d3441240c384c6001441540b98bb2220a048c5d910f901060208147051236642b680c4808302e40208d950526024205cc215012316f478380830a32002c207827509ae024412088610592097435586d903463c3c7cd8a248123030c2d084070b7a1464048800b01060c4460580391bc632dc7ac808f0171024606185a1230e01040488215018a46442e584b6818b002c2dc82a480831bfc791804081873f7c00540bb829a053c80b40b9924224ac49482571221022621b800a8107220c0418089002e148c28d8aa1179e22644d480650316414436e865f1bd22c9205bd05113510226290808881172a8444c892d175a2c945ca8b930b36038c8d186a518b9022628f8b648107020c3bf85210106176c03f40838086005c040c081016e02a2040c043032501fe5e280bb144100fe1428fef04d600fa03ecc39040e075466e406d888201b2011c02f1572008a03ac4910926360a039cdaf1d06040a032c0651351015602a804c80cb001457382631541018e45b894d10b615a403f8b1312f101561308d4b1b3215b47ef82a480a3176c155403180c6222c90f8065112601440318055113a00bc08b803100e6022c75b8ec301be0b04775808080e700c4362833300e500c602a8031018601ce0398031011101ce03280550ff22274449802f040a1a12032c055113a0814017805100621fe403280550112013c0c3807d0602030a032c06311161f040188089005e1fe442d805105820b84067839306ca1a5c325807300ca076a039c055040a2272018c0631116487c02887f900c6015444e802f00061f040188893022e0762018c31b0a2e00c40458c5709ee3002028c02f0aa21fe402886af0cbe0194040405180c6222c2ec88a100a203ac2a880c5066621ac3a18ecf10f208e43628881202a1bf416084b1095a310463740518ff2216c07585510f82031402a807300ea014404a80b91e964194041801d039632441ac8c7f1932074464940c580aa227410287f9005e01940178055113a032444980c51d1503260178055113a145c44c84c30a62031637586590aa2020203ec055113a076c32286e70a62130c0644065830e1f7a031c0030ff21f0403180431125018e02a889d03e200ba02ac0651116487c01780c5112601f442d81e31056013c0318055041a) (ReplayFast.packedGroup 6 0x662ed801880c3010c024405f804e0ec490285b50889012600285d7009101562908000800b175c04c803d0e12195c002800d09ae01544f880791bd2274a02ac09900aa001401e8709049e191c36a800d09ae01e407f88111da2138455882c106de42ec6384055813200f438486d5001a135c0598f0e809b000c514846d2219012600688948083010406740398876002a019c4330015008601984890916002c21d82b70042046c93d4021801610ec01c804d082a033c21b85b91ad60124010802900b6016400a8095003a072c0438035801200d2024c00b08620122010c00b0b72013c005843b009a033c21b80171eb2497c010404d8016105421d8437070500ce2d08e990ba1009e3888033004d0006060802d019e010c0008041801a16d42ed8ab3013624da000c02d0002010c107403f8aaa1732016c5d7001a026444a402b8592033a001c003008200aa008ce4315f6131c1d78bf509a5000e01f802d0016103c00880050a3e148c067843f054e000a025c03901ba401c2978c78807f00b400880a100460244441402384d602ac011803e805b00444c780cf001610c421b840f000a147c28c803f000700b443f800310c204143db402b80222c940158bcf000e0132015c02b1132289c5508011000a06346f4865b0db202da015ca2715420044002920911062c945e98043179e06346f4865b0db21924015808517a100ae0218bcf144e019c4d44011808200ac0258011179e00445738a27031a01944d4906f0cb61b64324818d1e5a019c5e8402b809600440208043179600ac00080b8805700440218bd3125a2e540718a2700861e5401580a30a2e2f4444c8b250986022c27b805d00ca151415e404b80222a84020c00d00950046017800b008210c4437800b00820154207805f0f6e208410c851f0ab221fc0c6801080bf002c020843710c1010604888830082147c43f4055801610ec1888091010501360218bd28097175c44140378aa200340f9403581d633940388c78805700342d08030804714047f74015987201f43488c3e801b012c003800c80272f9c3718062801b012c290801500be01540308045001a0d9c025800d006a3c8c0cf8055002a017c03080451af631b42da82c105ae0b9c01b82610026145c5b1805d0046138c27385450b6e1c2438686570d4e1b940158217009a03342ed802f013622ca026c5db005e1a24850812b0bc2277a015c58b214a0eec01540378096003401a8f23033e015400a805f00c201146bd8036802745442ed8013084201aa01bc5b5006e0134075831c80c313dc01a40578716011201ac04b000e012c00a800d00aa018403180350086148402b4063808e04741718c6880c30154025800d1d0601847008be680c3012c02f801500c613940304063800e012a02ac0a30095008e2ca859115ae2d2c47980f11591003602580430096003c832805f002a101c0c185b51b5e018c15c8517000e148427284e700c213dc1848023002e015427a800d0f9a0a5404740238bb6003c0c1802f106e004c011865d0d5a01ac04d8929071e244a035c02f0b7a020c068890480c7000402540619d06071c04e914280bf012c021804b014616a42d5858d0096005400085db005e20dc1558013006a16dc11d8707122e24c45fc89328097012c0f1806d01320cea025c06d070201bc00a806d00c216f402f831101060264579806b009602a472589fb00c5012e0c180630b5610ac025406b81320e042da808d06c216dc38486570d4e411c035406f807a1c2432b85db0de6006600c802e80c700d4031406d8102017a035c6fd150d018628d805f8a26014e6d4855b0c2d012e1d7804a808b08941aa40158b6a0054029849300be3c6c02285550b8a156c74d88ff015214941d880f300f6092a022c05300be3c6c03a848d008a3c1c01a404580a6123400a8fef01322d4c02285db0de6018202fc05f0152060c0228053091a005403585550ab600d42ed802f106e05fc1c0863a80d7005402f80a903060114029848d1fde02645a989d700c7176c030c061005d017e0228053091a005402f8fef0132176c0178ae9106e004c4978baf04ca10f202fc053002a124c0d58069091a0d141ab80450b8a3a6c061855b1a82029c72d80350b6a03ac2208037067a325462a8ca5195e04e465581eb027a0dd42ed805e80bb0ea42e7403b81be00ea029cf550132005402e80450bb600bc57481ab0aaa38ac13280a90b9a09dc0c1857f04e2014a02ec01500ba106a030cae9140220da02ec06100ba15142e985cd048a160409d86fe80c33d5404c8015008a3f9c61480350bb600bc4978ae90026099411d405d9ebe3d5404c8015008a04242ed8bd514562f5c41b8703169d015e2ed802f00260aac41b87030476231c48289231b4222ca00ac045000200dc00085b500c200540c180450bb600bc009825b045a3c847b040378bb60096017901d00250056007805705ce00942c08007002a38c414a85d108ae0daa00ac001001e16d403080eb00ae0b7402284470ad600942c08589077e00dc271806b05120a4408986b5002a018c920925f005e09948a48d2d1a7e034c0634037852617447918074804b015c271800f000201142da82dd088e15ac07580610276005401b85a90b5a0174012829d005e01b492080c704ca34b2012c5b50002003c0308057008a))) (q (q (ReplayFast.packedGroup 4 0x400580050a46004427b843e802300042d08f2300ba00042d0800d0aaa015c0728001001e147c0c982eb019e002c2dc80290069003600085230002002c00c8001001a004400985a10a3e014c01083b10a0e1192010c001001a004400986c5000a10fa00cc001001a004400980bb0926118a009c5a1044a03b2008c0110ade00042d08069015a024c005800f00a614ec28f800d000a004c28384610b96401c0624013876210fa008c06900021684200856d00b9003e2918000801b1d3c000400580420006000803080070ec400140018092003c00085b50146010c5594001821e00040c9800d0022061c06080050b6a03ac6c5822d18f2197c136870f0079004600080050fe5003600081930152009c2da80130a490006021810f001a061c000400d808600340548183000303042908001007a1c2432b8018801b003400784c70182010c02a803d0e1206e432b86bf0082011c17180111d82035c81f804d0666113c00140138a2e00b42eb8517001a00f438486570182001403c8aaf1bd22cc2007c063001e019401e87090cae018402480c1002600ec08e401380c63c6c032806100923a0c6d7908f00a2301c02f400f80c2019401e87090cae01240608013001e060c00c401380c6004c024406580aa0122031c0490083018406085210081) (ReplayFast.packedGroup 3 0x40058439000600040058d6b087233d2004c5190001000e00585b9005202240048dd1200e3d6402d8de31fa6037402c82a50126025c00e801b02260f5c6bf8c5b000600544638fdb1f96269a004c2410001001e0038039002200da003c011008600dc00580290012064c26a8d8b006e0bac003908c80230224000400d8626033a003c4d7019500160028053000e003c29282a70045001600085a10022148c005842d1e460034002801300320a246c1849b007e17340228407052a002c2dc80290a3e064c6a08de306ce37447ac804b182600541ae88c08033002c2dc85a1000a36642b380ee8027002c04b8f8e8023)) (q (ReplayFast.packedGroup 2 0x3cf2004c029000603ac004800f00190016001801110be00040198004802300042918001009e000c017800b002610fc00380110a3e21ca009c001000b000c002800b0862004c1a180248027000c07580290012003668d805b00b232746508097003e00341848c9e8023005c01580da8007000400584391a36) (ReplayFast.packedGroup 0 0x1001616e40008003001600141ed8009000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24449 : (runProg 6 (evenMask 217) (s24449,get4 s24449 0) p24449).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h12 h64 h68 h76 h84 h94 h96 h104 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s24449 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4787 u12 12) u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z1171 71),(R Z5254 u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2235,Z6893,Z2235,Z2235⟩,Z3390⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4881 u12 12) u76 76),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u96 Z1584 96),(R Z5373 u90 90),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2431,Z7091,Z2431,Z2431⟩,Z3647⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4993 u78 78),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1790,(R Z5524 u93 93),Z1790,Z1790⟩,⟨(R u116 Z2646 116),Z7590,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3840⟩,⟨⟨Z859,(R Z5130 u84 84),Z859,Z859⟩,⟨(R u7 Z1995 7),Z5707,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2956 121),Z4475⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4805 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1276 121),(R Z5285 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2256,Z6936,Z2256,Z2256⟩,Z3456⟩,⟨⟨(R u71 Z331 71),(R (R Z4903 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5395 u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2452,(R Z7132 u104 104),Z2452,Z2452⟩,Z3694⟩,⟨⟨Z657,(R Z5021 u78 78),Z657,Z657⟩,⟨(R u116 Z1847 116),(R Z5559 u93 93),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7718 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,(R (R (R Z3983 u12 12) u76 76) u86 86)⟩,⟨⟨Z938,(R Z5159 u84 84),Z938,Z938⟩,⟨Z2083,Z5778,Z2083,Z2083⟩,(R u121 Z3045 121),Z4691⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1370,(R Z5317 u90 90),Z1370,Z1370⟩,⟨(R Z2291 u76 76),Z6988,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3522⟩,⟨⟨Z387,(R (R Z4926 u78 78) u86 86),Z387,Z387⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z7297,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨(R u7 Z725 7),(R (R Z5064 u84 84) u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1899,Z5661,Z1899,Z1899⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4043 u12 12) u76 76)⟩,⟨⟨Z1032,(R (R (R Z5194 u86 86) u90 90) u93 93),Z1032,Z1032⟩,⟨Z2131,Z5812,Z2131,Z2131⟩,Z3231,(R (R (R Z4749 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4860 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1394,(R Z5352 u90 90),Z1394,Z1394⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7063 u104 104),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3572⟩,⟨⟨Z446,(R (R Z4947 u78 78) u90 90),Z446,Z446⟩,⟨Z1752,Z5476,Z1752,Z1752⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7518,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3786⟩,⟨⟨(R u96 Z794 96),(R (R Z5083 u84 84) u90 90),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5682,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u120 Z2860 120),(R Z4247 u86 86)⟩,⟨⟨(R u7 Z1132 7),(R Z5216 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2198,Z5848,Z2198,Z2198⟩,Z3321,(R (R (R Z4767 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4791 u12 12) u76 76) u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1182,(R Z5269 u86 86),Z1182,Z1182⟩,⟨Z2239,Z6897,Z2239,Z2239⟩,Z3424⟩,⟨⟨(R u7 Z314 7),(R (R Z4885 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u96 Z1589 96),(R Z5377 u90 90),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2435,Z7100,Z2435,Z2435⟩,Z3658⟩,⟨⟨Z599,(R Z4997 u78 78),Z599,Z599⟩,⟨(R Z1814 u67 67),(R Z5528 u93 93),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2652,Z7594,Z2652,Z2652⟩,Z3859⟩,⟨⟨Z877,(R Z5134 u84 84),Z877,Z877⟩,⟨(R u71 Z2018 71),Z5746,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2963 121),Z4488⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4809 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5291 u86 86),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2269,Z6942,Z2269,Z2269⟩,Z3472⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4907 u78 78) u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),(R Z5401 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2462 64),(R Z7147 u104 104),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3710⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5029 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u116 (R u68 Z1854 68) 116),(R Z5568 u93 93),(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨Z2735,(R Z7743 u104 104),Z2735,Z2735⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z958,(R Z5170 u84 84),Z958,Z958⟩,⟨(R u57 Z2093 57),Z5788,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z3055 121),(R (R (R (R Z4734 u12 12) u76 76) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4842 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1379,(R Z5321 u90 90),Z1379,Z1379⟩,⟨Z2295,(R Z6996 u104 104),Z2295,Z2295⟩,Z3531⟩,⟨⟨(R u1 Z401 1),(R (R Z4931 u78 78) u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1726,Z5449,Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z7303,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3750⟩,⟨⟨(R u71 Z740 71),(R (R Z5068 u84 84) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1905,Z5666,Z1905,Z1905⟩,Z2837,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),(R (R Z5199 u86 86) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5819,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3256,(R (R (R Z4753 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4864 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1409,(R Z5356 u90 90),Z1409,Z1409⟩,⟨Z2401,Z7072,Z2401,Z2401⟩,Z3594⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4955 u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1758,Z5488,Z1758,Z1758⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7526 u104 104),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3803⟩,⟨⟨(R u1 Z814 1),(R Z5092 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5688,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z2869,(R Z4283 u90 90)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5227 u86 86) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,Z5865,Z2212,Z2212⟩,Z3333,(R (R (R Z4772 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4795 u12 12) u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5273 u86 86),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2243,Z6919,Z2243,Z2243⟩,Z3430⟩,⟨⟨(R u71 Z318 71),(R (R Z4890 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5383 u90 90),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2441,Z7110,Z2441,Z2441⟩,Z3670⟩,⟨⟨Z625,(R Z5004 u78 78),Z625,Z625⟩,⟨Z1818,(R Z5541 u93 93),Z1818,Z1818⟩,⟨Z2658,(R Z7618 u104 104),Z2658,Z2658⟩,Z3866⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5142 u84 84),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u71 Z2023 71),Z5757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3020 57),Z4583⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1346,(R Z5296 u86 86),Z1346,Z1346⟩,⟨Z2274,Z6952,Z2274,Z2274⟩,Z3498⟩,⟨⟨(R u7 Z343 7),(R (R Z4912 u78 78) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1692 65),(R Z5411 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2473 64),Z7175,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3716⟩,⟨⟨(R u7 Z710 7),(R Z5037 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u116 (R u68 Z1864 68) 116),(R Z5576 u93 93),(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7759 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5177 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u121 Z2115 121),Z5797,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3059 121),(R (R (R Z4739 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4847 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1386,(R (R Z5329 u90 90) u93 93),Z1386,Z1386⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7017 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4938 u78 78) u90 90) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R u121 Z2550 121),Z7413,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3763⟩,⟨⟨(R u71 Z748 71),(R (R Z5073 u84 84) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1921,Z5671,Z1921,Z1921⟩,Z2851,(R Z4163 u84 84)⟩,⟨⟨Z1077,(R (R Z5203 u86 86) u90 90),Z1077,Z1077⟩,⟨(R (R Z2183 u110 110) u122 122),Z5833,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4869 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5362 u90 90),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,Z7078,Z2413,Z2413⟩,Z3611⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4960 u78 78),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1762,Z5493,Z1762,Z1762⟩,⟨(R Z2635 u52 52),Z7548,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R (R Z5103 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,Z5693,Z1977,Z1977⟩,(R u57 Z2939 57),Z4347⟩,⟨⟨(R u7 Z1148 7),(R (R Z5234 u86 86) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2223,Z6885,Z2223,Z2223⟩,Z3375,(R (R (R Z4777 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4801 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1239 57),(R Z5279 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R Z6927 u104 104),Z2248,Z2248⟩,Z3449⟩,⟨⟨(R u71 Z324 71),(R (R Z4896 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u96 Z1638 96),(R Z5389 u90 90),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2448,(R Z7123 u104 104),Z2448,Z2448⟩,Z3689⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5013 u78 78),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1829,(R Z5550 u93 93),Z1829,Z1829⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7669,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3881⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5150 u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z2053 u56 56),Z5769,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3030 57),Z4668⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1358,(R Z5309 u86 86),Z1358,Z1358⟩,⟨Z2282,Z6972,Z2282,Z2282⟩,Z3505⟩,⟨⟨(R u71 Z363 71),(R (R Z4920 u78 78) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1701 65),(R Z5424 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7253,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3725⟩,⟨⟨(R u7 Z719 7),(R Z5052 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1894,Z5656,Z1894,Z1894⟩,Z2761,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨Z975,(R Z5183 u84 84),Z975,Z975⟩,⟨(R u121 Z2123 121),Z5803,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u116 Z3117 116),(R (R (R Z4744 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R Z4853 u12 12) u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1390,(R (R Z5333 u90 90) u93 93),Z1390,Z1390⟩,⟨Z2334,Z7055,Z2334,Z2334⟩,Z3566⟩,⟨⟨(R u65 Z430 65),(R (R Z4943 u78 78) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,Z5471,Z1746,Z1746⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7504,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R (R Z5078 u84 84) u90 90),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1925,Z5676,Z1925,Z1925⟩,(R u120 Z2855 120),(R Z4187 u84 84)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5212 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5841,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u64 (R u62 Z3267 62) 64),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z270,(R (R Z4874 u12 12) u76 76),Z270,Z270⟩,⟨Z1566,(R Z5367 u90 90),Z1566,Z1566⟩,⟨Z2427,Z7085,Z2427,Z2427⟩,Z3641⟩,⟨⟨(R Z518 u12 12),(R (R Z4973 u78 78) u93 93),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1768,Z5504,Z1768,Z1768⟩,⟨(R u116 Z2642 116),Z7570,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3833⟩,⟨⟨(R u65 Z851 65),(R (R Z5113 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),Z5698,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2946 57),(R Z4415 u93 93)⟩,⟨⟨(R u71 Z1163 71),(R Z5250 u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2230,Z6889,Z2230,Z2230⟩,Z3384,(R (R (R Z4782 u12 12) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1172 71),(R Z5256 u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2236,Z6894,Z2236,Z2236⟩,Z3413⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4882 u12 12) u76 76),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u96 Z1585 96),(R Z5374 u90 90),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2432,Z7096,Z2432,Z2432⟩,Z3649⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4994 u78 78),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1791,(R Z5525 u93 93),Z1791,Z1791⟩,⟨(R u116 Z2647 116),Z7591,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3841⟩,⟨⟨Z864,(R Z5131 u84 84),Z864,Z864⟩,⟨(R u7 Z1996 7),Z5716,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2957 121),Z4477⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4806 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1277 121),(R Z5287 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2259,Z6938,Z2259,Z2259⟩,Z3469⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4904 u78 78) u84 84) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1649 96),(R Z5396 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2453,Z7133,Z2453,Z2453⟩,Z3696⟩,⟨⟨Z663,(R Z5022 u78 78),Z663,Z663⟩,⟨(R u68 Z1848 68),(R Z5560 u93 93),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7737,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩,⟨⟨Z940,(R Z5163 u84 84),Z940,Z940⟩,⟨(R u57 Z2086 57),Z5782,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3046 121),Z4715⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4838 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1373,(R Z5318 u90 90),Z1373,Z1373⟩,⟨(R Z2292 u76 76),Z6992,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3524⟩,⟨⟨(R u1 Z389 1),(R (R Z4927 u78 78) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1718,Z5446,Z1718,Z1718⟩,⟨(R u57 Z2518 57),Z7299,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨(R u71 Z733 71),(R (R Z5065 u84 84) u86 86),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1900,Z5663,Z1900,Z1900⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨Z1044,(R (R Z5196 u86 86) u90 90),Z1044,Z1044⟩,⟨Z2136,Z5816,Z2136,Z2136⟩,(R Z3237 u61 61),(R (R (R Z4750 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4861 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1396,(R Z5353 u90 90),Z1396,Z1396⟩,⟨(R (R Z2345 u110 110) u125 125),Z7064,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3589⟩,⟨⟨Z459,(R (R Z4951 u78 78) u90 90),Z459,Z459⟩,⟨Z1755,Z5479,Z1755,Z1755⟩,⟨(R u116 Z2589 116),Z7522,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3787⟩,⟨⟨(R u96 Z804 96),(R (R Z5087 u84 84) u90 90),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5683,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2862,(R Z4255 u90 90)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5223 u86 86) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2204,Z5849,Z2204,Z2204⟩,Z3323,(R (R (R (R Z4768 u12 12) u76 76) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1203 u32 32),(R Z5270 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2240,Z6898,Z2240,Z2240⟩,Z3425⟩,⟨⟨(R u7 Z315 7),(R (R Z4887 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1597,(R Z5380 u90 90),Z1597,Z1597⟩,⟨Z2437,(R Z7102 u104 104),Z2437,Z2437⟩,Z3661⟩,⟨⟨Z609,(R Z4998 u78 78),Z609,Z609⟩,⟨(R Z1815 u67 67),(R Z5530 u93 93),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2655,Z7596,Z2655,Z2655⟩,Z3861⟩,⟨⟨Z879,(R Z5136 u84 84),Z879,Z879⟩,⟨(R u71 Z2019 71),Z5754,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4508⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4811 u12 12) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5292 u86 86),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2270,Z6946,Z2270,Z2270⟩,Z3473⟩,⟨⟨(R u7 Z337 7),(R (R Z4909 u78 78) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1666 1),(R Z5402 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z7154,Z2463,Z2463⟩,Z3712⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5031 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u116 Z1858 116),(R Z5571 u93 93),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7744,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5172 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u57 Z2095 57),Z5790,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3056 121),(R (R (R (R Z4735 u12 12) u76 76) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4843 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1381,(R Z5322 u90 90),Z1381,Z1381⟩,⟨Z2310,Z6997,Z2310,Z2310⟩,Z3534⟩,⟨⟨(R u65 Z415 65),(R (R Z4933 u78 78) u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1729,Z5450,Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z7308,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨(R u71 Z742 71),(R (R Z5069 u84 84) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1911,Z5667,Z1911,Z1911⟩,Z2838,(R Z4131 u84 84)⟩,⟨⟨(R Z1072 u86 86),(R (R Z5200 u86 86) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5821,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3257,(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4866 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1427 96),(R Z5357 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2402,Z7074,Z2402,Z2402⟩,Z3595⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4956 u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1759,Z5489,Z1759,Z1759⟩,⟨Z2613,Z7527,Z2613,Z2613⟩,Z3805⟩,⟨⟨(R u1 Z817 1),(R Z5095 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5689,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,Z2877,(R Z4291 u90 90)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5228 u86 86) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2216,Z5868,Z2216,Z2216⟩,Z3341,(R (R (R Z4774 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5275 u86 86),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2244,Z6922,Z2244,Z2244⟩,Z3441⟩,⟨⟨(R u71 Z320 71),(R (R Z4892 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5384 u90 90),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2443,(R Z7113 u104 104),Z2443,Z2443⟩,Z3672⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z5005 u78 78),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1819,(R Z5542 u93 93),Z1819,Z1819⟩,⟨Z2659,Z7633,Z2659,Z2659⟩,Z3868⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5146 u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2041,Z5759,Z2041,Z2041⟩,(R u57 Z3021 57),Z4627⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1347,(R Z5297 u86 86),Z1347,Z1347⟩,⟨Z2276,Z6955,Z2276,Z2276⟩,Z3500⟩,⟨⟨(R u7 Z344 7),(R (R Z4914 u78 78) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1695 65),(R Z5417 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,Z7189,Z2487,Z2487⟩,Z3718⟩,⟨⟨(R u7 Z713 7),(R Z5038 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1871,Z5653,Z1871,Z1871⟩,⟨(R Z2745 u61 61),Z7763,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4021 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),(R Z5178 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u121 Z2117 121),Z5798,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3060 121),(R (R (R Z4741 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4848 u12 12) u76 76),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1387,(R (R Z5330 u90 90) u93 93),Z1387,Z1387⟩,⟨(R (R Z2319 u46 46) u61 61),Z7046,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u65 Z424 65),(R (R Z4940 u78 78) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1740,Z5466,Z1740,Z1740⟩,⟨(R u121 Z2551 121),Z7491,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1922,Z5672,Z1922,Z1922⟩,(R u120 Z2852 120),(R Z4167 u84 84)⟩,⟨⟨Z1079,(R (R Z5207 u86 86) u90 90),Z1079,Z1079⟩,⟨(R (R Z2185 u110 110) u122 122),Z5837,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R (R Z3261 u125 125) u128 128),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z267,(R (R Z4870 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5363 u90 90),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2423,Z7082,Z2423,Z2423⟩,Z3613⟩,⟨⟨(R Z514 u12 12),(R Z4961 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1763,Z5494,Z1763,Z1763⟩,⟨(R Z2637 u52 52),Z7549,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3824⟩,⟨⟨(R u65 Z845 65),(R (R Z5105 u84 84) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z5694,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57),(R Z4376 u93 93)⟩,⟨⟨(R u7 Z1149 7),(R Z5247 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2224,Z6886,Z2224,Z2224⟩,Z3376,(R (R (R Z4778 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4802 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u57 Z1242 57),(R Z5280 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,Z6928,Z2250,Z2250⟩,Z3451⟩,⟨⟨(R u71 Z325 71),(R (R Z4897 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u96 Z1640 96),(R Z5390 u90 90),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2449,Z7124,Z2449,Z2449⟩,Z3690⟩,⟨⟨(R Z651 u93 93),(R Z5014 u78 78),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1839 u52 52),(R Z5552 u93 93),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7688,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3883⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5151 u84 84),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨(R Z2054 u56 56),Z5770,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z3032 57),Z4671⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1363,(R (R Z5313 u90 90) u93 93),Z1363,Z1363⟩,⟨Z2285,Z6976,Z2285,Z2285⟩,Z3506⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u65 Z1703 65),(R Z5425 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7261,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3727⟩,⟨⟨(R u7 Z720 7),(R (R Z5061 u84 84) u86 86),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1895,Z5657,Z1895,Z1895⟩,Z2764,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z981,(R Z5186 u84 84),Z981,Z981⟩,⟨(R u121 Z2125 121),Z5807,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z3120 u122 122) u128 128),(R (R (R Z4745 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R Z4857 u12 12) u76 76),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1391,(R (R Z5334 u90 90) u93 93),Z1391,Z1391⟩,⟨Z2336,Z7058,Z2336,Z2336⟩,Z3568⟩,⟨⟨(R u65 Z431 65),(R (R Z4944 u78 78) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1749,Z5472,Z1749,Z1749⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7508,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3782⟩,⟨⟨(R Z780 u12 12),(R (R Z5079 u84 84) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1928,Z5678,Z1928,Z1928⟩,(R u120 Z2856 120),(R (R Z4199 u86 86) u93 93)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5213 u86 86),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2189,Z5842,Z2189,Z2189⟩,(R u64 (R u62 Z3276 62) 64),(R (R (R Z4763 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z286,(R (R Z4875 u12 12) u76 76),Z286,Z286⟩,⟨(R Z1574 u32 32),(R Z5368 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2428,Z7087,Z2428,Z2428⟩,Z3642⟩,⟨⟨Z519,(R (R Z4978 u78 78) u93 93),Z519,Z519⟩,⟨Z1773,(R Z5521 u93 93),Z1773,Z1773⟩,⟨(R u116 Z2643 116),Z7578,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3835⟩,⟨⟨(R u65 Z853 65),(R Z5127 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z5701,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2947 57),(R Z4419 u93 93)⟩,⟨⟨(R u71 Z1165 71),(R Z5251 u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2232,Z6890,Z2232,Z2232⟩,Z3385,(R (R (R Z4783 u12 12) u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1174 71),(R Z5266 u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2237,Z6895,Z2237,Z2237⟩,Z3415⟩,⟨⟨(R u7 Z305 7),(R (R Z4883 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u96 Z1586 96),(R Z5375 u90 90),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2433,Z7097,Z2433,Z2433⟩,Z3651⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z4995 u78 78),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1796,(R Z5526 u93 93),Z1796,Z1796⟩,⟨(R u116 Z2649 116),(R Z7592 u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3854⟩,⟨⟨Z866,(R Z5132 u84 84),Z866,Z866⟩,⟨(R u7 Z1997 7),Z5732,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2961 121),Z4484⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4807 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5288 u86 86),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2264 u12 12),Z6939,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3470⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z4905 u78 78) u84 84) u90 90),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5397 u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2454,Z7141,Z2454,Z2454⟩,Z3707⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5023 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u116 Z1852 116),(R Z5564 u93 93),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7740,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨Z942,(R Z5166 u84 84),Z942,Z942⟩,⟨(R u57 Z2089 57),Z5784,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3047 121),Z4716⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4839 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1375,(R Z5319 u90 90),Z1375,Z1375⟩,⟨(R Z2293 u76 76),Z6993,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3527⟩,⟨⟨(R u1 Z392 1),(R (R Z4928 u78 78) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1723,Z5447,Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z7300,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3739⟩,⟨⟨(R u71 Z736 71),(R (R Z5066 u84 84) u86 86),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1902,Z5664,Z1902,Z1902⟩,Z2825,(R Z4115 u78 78)⟩,⟨⟨Z1046,(R (R Z5197 u86 86) u90 90),Z1046,Z1046⟩,⟨Z2151,Z5817,Z2151,Z2151⟩,Z3254,(R (R (R (R Z4751 u12 12) u76 76) u84 84) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4862 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1398,(R Z5354 u90 90),Z1398,Z1398⟩,⟨(R (R Z2346 u110 110) u125 125),Z7068,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R Z462 u12 12),(R (R Z4952 u78 78) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1756,Z5480,Z1756,Z1756⟩,⟨(R u116 Z2590 116),Z7523,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3789⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5088 u84 84) u93 93),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5685,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2865,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5224 u86 86) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z5852,Z2207,Z2207⟩,Z3326,(R (R (R Z4769 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4793 u12 12) u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1205 u56 56),(R Z5271 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2241,Z6900,Z2241,Z2241⟩,Z3427⟩,⟨⟨(R u7 Z316 7),(R (R Z4888 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1598,(R Z5381 u90 90),Z1598,Z1598⟩,⟨Z2439,Z7103,Z2439,Z2439⟩,Z3663⟩,⟨⟨Z615,(R Z5000 u78 78),Z615,Z615⟩,⟨(R Z1816 u67 67),(R Z5535 u93 93),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2656,Z7601,Z2656,Z2656⟩,Z3862⟩,⟨⟨Z882,(R Z5137 u84 84),Z882,Z882⟩,⟨(R u71 Z2021 71),Z5755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3018,Z4547⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4812 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5293 u86 86),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2271,Z6949,Z2271,Z2271⟩,Z3475⟩,⟨⟨(R u7 Z338 7),(R (R Z4910 u78 78) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1672 1),(R Z5403 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u64 Z2471 64),(R Z7158 u104 104),(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3713⟩,⟨⟨Z705,(R Z5034 u78 78),Z705,Z705⟩,⟨(R u68 Z1859 68),(R Z5572 u93 93),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7750,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4015 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5173 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u57 Z2102 57),Z5794,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3057 121),(R (R (R Z4736 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4844 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1384,(R Z5326 u90 90),Z1384,Z1384⟩,⟨Z2313,Z7000,Z2313,Z2313⟩,Z3545⟩,⟨⟨(R u65 Z418 65),(R (R Z4936 u78 78) u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1731,Z5452,Z1731,Z1731⟩,⟨(R u121 Z2544 121),Z7322,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3756⟩,⟨⟨(R u71 Z745 71),(R (R Z5071 u84 84) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1919,Z5668,Z1919,Z1919⟩,(R Z2848 u56 56),(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R (R Z5201 u86 86) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5822,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4867 u12 12) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5358 u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2404,Z7075,Z2404,Z2404⟩,Z3596⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4957 u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1760,Z5490,Z1760,Z1760⟩,⟨Z2632,Z7528,Z2632,Z2632⟩,Z3806⟩,⟨⟨(R u1 Z823 1),(R Z5096 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5691,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u120 (R u116 Z2911 116) 120),(R Z4307 u90 90)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5229 u86 86) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2220,Z5871,Z2220,Z2220⟩,Z3372,(R (R (R Z4775 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4798 u12 12) u76 76) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5276 u86 86),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2245,Z6924,Z2245,Z2245⟩,Z3443⟩,⟨⟨(R u71 Z321 71),(R (R Z4893 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5385 u90 90),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨Z2444,Z7114,Z2444,Z2444⟩,Z3675⟩,⟨⟨(R Z647 u78 78),(R Z5010 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1820,(R Z5544 u93 93),Z1820,Z1820⟩,⟨Z2665,Z7639,Z2665,Z2665⟩,Z3875⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5148 u84 84),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z2043,Z5766,Z2043,Z2043⟩,(R u57 Z3022 57),Z4644⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4818 u12 12) u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1349,(R Z5302 u86 86),Z1349,Z1349⟩,⟨Z2279,Z6961,Z2279,Z2279⟩,Z3501⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4915 u78 78) u84 84),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u65 Z1698 65),(R Z5419 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7217,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3719⟩,⟨⟨(R u7 Z714 7),(R Z5040 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1879,Z5654,Z1879,Z1879⟩,⟨Z2757,(R Z7808 u104 104),Z2757,Z2757⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z971,(R Z5179 u84 84),Z971,Z971⟩,⟨(R u121 Z2119 121),Z5800,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071,(R (R (R Z4742 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4849 u12 12) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1388,(R (R Z5331 u90 90) u93 93),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z7049,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R u65 Z427 65),(R (R Z4941 u78 78) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1743,Z5467,Z1743,Z1743⟩,⟨Z2556,Z7497,Z2556,Z2556⟩,Z3776⟩,⟨⟨(R u71 Z751 71),(R (R Z5076 u84 84) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1923,Z5673,Z1923,Z1923⟩,(R u120 Z2853 120),(R Z4183 u84 84)⟩,⟨⟨Z1082,(R (R Z5208 u86 86) u93 93),Z1082,Z1082⟩,⟨(R Z2186 u122 122),Z5838,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z3263 u125 125),(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z268,(R (R Z4871 u12 12) u76 76),Z268,Z268⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5364 u90 90),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2425,Z7083,Z2425,Z2425⟩,Z3620⟩,⟨⟨(R Z515 u12 12),(R (R Z4967 u78 78) u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1764,Z5501,Z1764,Z1764⟩,⟨(R Z2638 u52 52),(R Z7552 u104 104),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3825⟩,⟨⟨(R u65 Z847 65),(R (R Z5108 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),Z5696,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2941 57),(R Z4399 u93 93)⟩,⟨⟨(R u71 Z1158 71),(R Z5248 u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2226,Z6887,Z2226,Z2226⟩,Z3380,(R (R (R Z4779 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4803 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1245 57),(R Z5283 u86 86),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2253,Z6932,Z2253,Z2253⟩,Z3452⟩,⟨⟨(R u71 Z326 71),(R (R Z4899 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5391 u90 90),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2450,Z7129,Z2450,Z2450⟩,Z3691⟩,⟨⟨Z653,(R Z5015 u78 78),Z653,Z653⟩,⟨(R (R Z1842 u4 4) u52 52),(R Z5553 u93 93),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R u116 Z2700 116),Z7693,(R u116 Z2700 116),(R u116 Z2700 116)⟩,(R (R (R Z3975 u12 12) u76 76) u78 78)⟩,⟨⟨Z926,(R Z5152 u84 84),Z926,Z926⟩,⟨(R Z2055 u56 56),Z5772,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z3033 57),Z4679⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1365,(R Z5315 u90 90),Z1365,Z1365⟩,⟨Z2289,Z6978,Z2289,Z2289⟩,Z3512⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4922 u78 78) u86 86),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u65 Z1704 65),Z5443,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,Z7293,Z2507,Z2507⟩,Z3733⟩,⟨⟨(R u7 Z722 7),(R (R Z5062 u84 84) u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1897,Z5658,Z1897,Z1897⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R (R Z994 u4 4) u52 52),(R Z5188 u84 84),(R (R Z994 u4 4) u52 52),(R (R Z994 u4 4) u52 52)⟩,⟨(R u121 Z2126 121),Z5809,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3211,(R (R (R Z4746 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R (R Z4858 u12 12) u76 76),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1392,(R (R Z5336 u90 90) u93 93),Z1392,Z1392⟩,⟨Z2339,Z7060,Z2339,Z2339⟩,Z3569⟩,⟨⟨Z436,(R (R Z4945 u78 78) u90 90),Z436,Z436⟩,⟨Z1750,Z5474,Z1750,Z1750⟩,⟨(R (R Z2584 u52 52) u58 58),Z7512,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3783⟩,⟨⟨(R Z782 u32 32),(R (R Z5080 u84 84) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1931,Z5680,Z1931,Z1931⟩,(R u120 Z2858 120),(R Z4215 u86 86)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5214 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2194,Z5843,Z2194,Z2194⟩,Z3318,(R (R (R Z4764 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4876 u12 12) u76 76),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1577 u32 32),(R Z5371 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2429,Z7088,Z2429,Z2429⟩,Z3644⟩,⟨⟨Z535,(R Z4991 u78 78),Z535,Z535⟩,⟨Z1787,(R Z5522 u93 93),Z1787,Z1787⟩,⟨(R u116 Z2644 116),Z7588,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3837⟩,⟨⟨(R u65 Z854 65),(R Z5128 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z5703,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4469⟩,⟨⟨(R u71 Z1167 71),(R Z5252 u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2233,Z6891,Z2233,Z2233⟩,Z3386,(R (R (R Z4784 u12 12) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4790 u12 12) u76 76) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1175 71),(R Z5268 u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2238,(R Z6896 u104 104),Z2238,Z2238⟩,Z3422⟩,⟨⟨(R u7 Z309 7),(R (R Z4884 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 Z1588 96),(R Z5376 u90 90),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2434,Z7099,Z2434,Z2434⟩,Z3656⟩,⟨⟨(R Z545 u67 67),(R Z4996 u78 78),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1813 u67 67),(R Z5527 u93 93),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2651,Z7593,Z2651,Z2651⟩,Z3858⟩,⟨⟨Z875,(R Z5133 u84 84),Z875,Z875⟩,⟨(R u71 Z2016 71),Z5733,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2962 121),Z4485⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4808 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5290 u86 86),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2267 u12 12),(R Z6941 u104 104),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3471⟩,⟨⟨Z334,(R (R Z4906 u78 78) u84 84),Z334,Z334⟩,⟨Z1659,(R Z5398 u90 90),Z1659,Z1659⟩,⟨Z2459,Z7146,Z2459,Z2459⟩,Z3708⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5028 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u68 Z1853 68),(R Z5566 u93 93),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2719,Z7742,Z2719,Z2719⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨Z943,(R Z5168 u84 84),Z943,Z943⟩,⟨(R u57 Z2091 57),Z5785,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u121 Z3048 121),(R (R (R (R Z4733 u12 12) u76 76) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4840 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1378,(R Z5320 u90 90),Z1378,Z1378⟩,⟨(R Z2294 u76 76),Z6995,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3528⟩,⟨⟨(R u1 Z398 1),(R (R Z4930 u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1724,Z5448,Z1724,Z1724⟩,⟨(R u121 Z2538 121),(R Z7302 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3741⟩,⟨⟨(R u71 Z739 71),(R (R Z5067 u84 84) u86 86),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1903,Z5665,Z1903,Z1903⟩,Z2836,(R (R Z4123 u84 84) u86 86)⟩,⟨⟨Z1049,(R (R Z5198 u86 86) u90 90),Z1049,Z1049⟩,⟨(R (R Z2157 u46 46) u58 58),Z5818,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3255,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4863 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1403,(R Z5355 u90 90),Z1403,Z1403⟩,⟨(R Z2347 u125 125),Z7069,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3593⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4954 u78 78),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1757,Z5486,Z1757,Z1757⟩,⟨(R u116 Z2602 116),Z7524,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3801⟩,⟨⟨Z811,(R Z5090 u84 84),Z811,Z811⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5687,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z2868,(R Z4279 u90 90)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5225 u86 86) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2210,Z5862,Z2210,Z2210⟩,Z3327,(R (R (R (R Z4770 u12 12) u76 76) u86 86) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5272 u86 86),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2242,Z6918,Z2242,Z2242⟩,Z3428⟩,⟨⟨(R u7 Z317 7),(R (R Z4889 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1605 u93 93),(R Z5382 u90 90),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2440,Z7107,Z2440,Z2440⟩,Z3665⟩,⟨⟨Z621,(R Z5001 u78 78),Z621,Z621⟩,⟨(R Z1817 u67 67),(R Z5536 u93 93),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2657,Z7606,Z2657,Z2657⟩,Z3864⟩,⟨⟨Z889,(R Z5138 u84 84),Z889,Z889⟩,⟨(R u71 Z2022 71),Z5756,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3019 57),Z4548⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1341,(R Z5294 u86 86),Z1341,Z1341⟩,⟨Z2273,Z6951,Z2273,Z2273⟩,Z3491⟩,⟨⟨(R u7 Z342 7),(R (R Z4911 u78 78) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1689 65),(R Z5407 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2472,(R Z7163 u104 104),Z2472,Z2472⟩,Z3715⟩,⟨⟨(R u7 Z707 7),(R Z5036 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 (R u68 Z1860 68) 116),(R Z5573 u93 93),(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7754 u104 104),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5174 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u121 Z2112 121),Z5796,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3058 121),(R (R (R (R Z4737 u12 12) u76 76) u78 78) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4845 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1385,(R (R Z5328 u90 90) u93 93),Z1385,Z1385⟩,⟨(R (R Z2316 u46 46) u61 61),Z7012,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R u65 Z421 65),(R (R Z4937 u78 78) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1734,Z5453,Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z7401,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩,⟨⟨(R u71 Z746 71),(R (R Z5072 u84 84) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1920,Z5670,Z1920,Z1920⟩,(R Z2850 u56 56),(R Z4143 u84 84)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R (R Z5202 u86 86) u90 90),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2177,Z5826,Z2177,Z2177⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4868 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1461,(R Z5361 u90 90),Z1461,Z1461⟩,⟨Z2407,(R Z7077 u104 104),Z2407,Z2407⟩,Z3610⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4959 u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1761,Z5492,Z1761,Z1761⟩,⟨(R Z2634 u52 52),Z7530,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3809⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5692,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z4311 u90 90)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5231 u86 86) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2222,Z6884,Z2222,Z2222⟩,Z3373,(R (R (R Z4776 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4799 u12 12) u76 76) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1235,(R Z5278 u86 86),Z1235,Z1235⟩,⟨Z2247,Z6925,Z2247,Z2247⟩,Z3446⟩,⟨⟨(R u71 Z322 71),(R (R Z4894 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 Z1637 96),(R Z5388 u90 90),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2446,Z7120,Z2446,Z2446⟩,Z3679⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5012 u78 78),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1823,(R Z5545 u93 93),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7648,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3880⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5149 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2052,Z5768,Z2052,Z2052⟩,(R u57 Z3029 57),Z4651⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1353,(R Z5303 u86 86),Z1353,Z1353⟩,⟨Z2280,Z6965,Z2280,Z2280⟩,Z3503⟩,⟨⟨(R u71 Z362 71),(R (R Z4919 u78 78) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1700 65),(R Z5421 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7223,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3722⟩,⟨⟨(R u7 Z716 7),(R Z5041 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1893,Z5655,Z1893,Z1893⟩,Z2758,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z972,(R Z5182 u84 84),Z972,Z972⟩,⟨(R u121 Z2121 121),Z5802,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R Z3095 u52 52) u58 58),(R (R (R Z4743 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4850 u12 12) u76 76),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1389,(R (R Z5332 u90 90) u93 93),Z1389,Z1389⟩,⟨Z2332,Z7054,Z2332,Z2332⟩,Z3564⟩,⟨⟨(R u65 Z428 65),(R (R Z4942 u78 78) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1744,Z5468,Z1744,Z1744⟩,⟨Z2560,Z7502,Z2560,Z2560⟩,Z3778⟩,⟨⟨Z758,(R (R Z5077 u84 84) u90 90),Z758,Z758⟩,⟨Z1924,Z5675,Z1924,Z1924⟩,(R u120 Z2854 120),(R Z4184 u84 84)⟩,⟨⟨Z1088,(R Z5210 u86 86),Z1088,Z1088⟩,⟨(R (R Z2187 u110 110) u122 122),Z5839,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u64 (R u62 Z3265 62) 64),(R (R (R Z4761 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z4872 u12 12) u76 76),Z269,Z269⟩,⟨Z1553,(R Z5366 u90 90),Z1553,Z1553⟩,⟨Z2426,Z7084,Z2426,Z2426⟩,Z3635⟩,⟨⟨(R Z517 u12 12),(R (R Z4972 u78 78) u93 93),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨(R u116 Z2640 116),Z7568,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R (R Z5109 u84 84) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z5697,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2945 57),(R Z4407 u93 93)⟩,⟨⟨(R u71 Z1161 71),(R Z5249 u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2228,Z6888,Z2228,Z2228⟩,Z3382,(R (R (R Z4780 u12 12) u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4804 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1248 57),(R Z5284 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z6933,Z2254,Z2254⟩,Z3454⟩,⟨⟨(R u71 Z330 71),(R (R Z4900 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5392 u90 90),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2451,Z7130,Z2451,Z2451⟩,Z3692⟩,⟨⟨Z654,(R Z5020 u78 78),Z654,Z654⟩,⟨Z1846,(R Z5557 u93 93),Z1846,Z1846⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7696,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨Z935,(R Z5156 u84 84),Z935,Z935⟩,⟨(R Z2056 u56 56),Z5773,(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3034 57),Z4687⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1369,(R Z5316 u90 90),Z1369,Z1369⟩,⟨(R Z2290 u76 76),Z6982,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3519⟩,⟨⟨(R u71 Z368 71),(R (R Z4925 u78 78) u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1706,Z5444,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z7294,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R u7 Z723 7),(R (R Z5063 u84 84) u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1898,Z5659,Z1898,Z1898⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4036 u12 12) u76 76)⟩,⟨⟨Z1023,(R (R Z5193 u86 86) u90 90),Z1023,Z1023⟩,⟨(R u121 Z2128 121),Z5810,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u64 Z3220 64),(R (R (R Z4747 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨Z194,(R (R Z4859 u12 12) u76 76),Z194,Z194⟩,⟨Z1393,(R (R Z5339 u90 90) u93 93),Z1393,Z1393⟩,⟨(R (R Z2342 u110 110) u125 125),Z7061,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3570⟩,⟨⟨Z440,(R (R Z4946 u78 78) u90 90),Z440,Z440⟩,⟨Z1751,Z5475,Z1751,Z1751⟩,⟨(R (R Z2585 u54 54) u58 58),Z7514,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5081 u84 84) u90 90),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1937,Z5681,Z1937,Z1937⟩,(R u120 Z2859 120),(R Z4227 u86 86)⟩,⟨⟨Z1129,(R Z5215 u86 86),Z1129,Z1129⟩,⟨Z2196,Z5846,Z2196,Z2196⟩,Z3319,(R (R (R Z4766 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R Z4877 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1578 u32 32),(R Z5372 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2430,(R Z7090 u104 104),Z2430,Z2430⟩,Z3645⟩,⟨⟨Z538,(R Z4992 u78 78),Z538,Z538⟩,⟨Z1788,(R Z5523 u93 93),Z1788,Z1788⟩,⟨(R u116 Z2645 116),Z7589,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3839⟩,⟨⟨(R u65 Z856 65),(R Z5129 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z5704,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2955 121),Z4473⟩,⟨⟨(R u71 Z1169 71),(R Z5253 u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2234,Z6892,Z2234,Z2234⟩,Z3388,(R (R (R (R Z4785 u12 12) u76 76) u90 90) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24449 ok24449)
