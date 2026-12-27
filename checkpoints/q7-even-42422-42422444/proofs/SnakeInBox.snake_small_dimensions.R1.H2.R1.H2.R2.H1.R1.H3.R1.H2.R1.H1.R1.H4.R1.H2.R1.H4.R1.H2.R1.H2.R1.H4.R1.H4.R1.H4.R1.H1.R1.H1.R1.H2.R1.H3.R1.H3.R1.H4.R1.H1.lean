import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s35375 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3383707) (lf 999907981276201030) (lf 155659)) (node (lf 88859811120685952352403462) (lf 524346) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966989007) (lf 1117009263874179136) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735787) (lf 8781397851398063046664) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 918813498284261508) (lf 1008906381149601846) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12282388627) (lf 125358956118106) (lf 12282388627) (lf 12282388627)) (node (lf 52232641470535) (lf 1035951066443415624) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 91268860657676) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408773) (lf 1035951068658057312) (lf 14295408773) (lf 14295408773)) (node (lf 140200551833759) (lf 7896125297933001785398) (lf 140200551833759) (lf 140200551833759)) (node (lf 761941) (lf 9371972926716181774420) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 828750302432985110) (lf 3326231) (lf 3326231))) (node (node (lf 1279072873855795220) (lf 1026904284635660312) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 127008023044291) (lf 1008918473160097850) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930162520133) (lf 891797396467007514) (lf 59930162520133) (lf 59930162520133)) (node (lf 3424599) (lf 107762877497376) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597603) (lf 83572212318232) (lf 114361960628286) (lf 1597603)) (node (lf 58827831894059) (lf 14362001472) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750363153) (lf 1144037459110920256) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017710) (lf 7231979435594699227144) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433735) (lf 116557561364544) (lf 1433735) (lf 1433735)) (node (lf 11437512784544503578646) (lf 139653278580836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631495) (lf 1144042956669141064) (lf 122609976631495) (lf 122609976631495)) (node (lf 206716307161204) (lf 828744804740546580) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7896026205551489900678) (lf 10201137176) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 5570601027) (lf 9150548930943806783542) (lf 5570601027) (lf 5570601027)) (node (lf 123710025195679) (lf 9150611998930776129622) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 7453367393773962166294) (lf 3244331) (lf 3244331))) (node (node (lf 14966579355) (lf 8855392002071987912728) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 1026940568519524410) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143526599) (lf 6272523563778688778248) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375461) (lf 104464611000356) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 1116976279532273688) (lf 130856782774366) (lf 11074183301)) (node (lf 4228243495) (lf 15704342600) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1008918473160097864) (lf 1728595) (lf 1728595)) (node (lf 16174940336) (lf 6051198665889813790732) (lf 16174940336) (lf 16174940336))) (node (node (lf 10805715085) (lf 125353654517832) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 981884780365168694) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354475983060) (lf 8412697194487219961932) (lf 136354475983060) (lf 136354475983060)) (node (lf 14093884496544902529086) (lf 7010483405318030360596) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10268893321) (lf 8412535036313332006936) (lf 10268893321) (lf 10268893321)) (node (lf 55530236715075) (lf 9371972910223507357750) (lf 55530236715075) (lf 55530236715075)) (node (lf 9371950412022486253726) (lf 8855473103149164445786) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3350935) (lf 7674566195271317061658) (lf 3350935) (lf 3350935))) (node (node (lf 88521290481808) (lf 8486511163792654336024) (lf 88521290481808) (lf 88521290481808)) (node (lf 8634058124478159274122) (lf 1144040757645852730) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 59930565173291) (lf 7010438362724686807048) (lf 59930565173291) (lf 59930565173291)) (node (lf 3244399) (lf 107763280150566) (lf 3244399) (lf 3244399)))) (node (node (node (lf 684626317392527492) (lf 15301959780) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4362477585) (lf 123159530176596) (lf 4362477585) (lf 4362477585)) (node (lf 8043744303020015894674) (lf 981902372551442504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 6125012663782550487052) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1008922874092453972) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1053942375476887606) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 9150666036628746534988) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 936849887495585812) (lf 3482023) (lf 3482023))) (node (node (lf 50031738740763) (lf 918817891968090136) (lf 50031738740763) (lf 50031738740763)) (node (lf 125908377182341) (lf 126450682822714) (lf 125908377182341) (lf 125908377182341)) (node (lf 7181475939) (lf 8855491123045232099428) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 6494001599448057430048) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 9372026936926361485336) (lf 11476983971) (lf 11476983971)) (node (lf 936861435992506508) (lf 139646433034304) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315742821) (lf 7674566185375712411656) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 107763951239216) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 999913478834339920) (lf 1138821)) (node (lf 819750800901554310) (lf 14362001466) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 1117010363385823296) (lf 16040714443) (lf 16040714443)) (node (lf 132507192058063) (lf 7010555456314998652936) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647199) (lf 1144014369366392839) (lf 647199) (lf 647199)) (node (lf 1466533) (lf 136354072559706) (lf 1466533) (lf 1466533)) (node (lf 12618104422856248672326) (lf 1144037459110920264) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16712130791) (lf 855785093665898508) (lf 16712130791) (lf 16712130791))) (node (node (lf 84022336846697872777953286) (lf 1035953267681312868) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 139650795946142) (lf 8486421108292781178934) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332690034767) (lf 9371981933915436531796) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 91269531746326) (lf 3375389) (lf 3375389))) (node (node (lf 6375612447) (lf 1116976278525247512) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575395639430) (lf 1144026463994478650) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13134604257418382180388) (lf 855780694075883568) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3440987) (lf 114359947362336) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409392645) (lf 83572212432920) (lf 111063828348996) (lf 1409392645)) (node (lf 129204361715875) (lf 15435874368) (lf 129204361715875) (lf 129204361715875)) (node (lf 123709085573325) (lf 1117018059967332416) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372022478413690945710) (lf 104462731952136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1695919) (lf 126452897726528) (lf 1695919) (lf 1695919)) (node (lf 101717107957911) (lf 139653412798566) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 8043735291414593568844) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712122552) (lf 6051225691885624573972) (lf 16712122552) (lf 16712122552))) (node (node (lf 13745439023113) (lf 119856968712216) (lf 13745439023113) (lf 13745439023113)) (node (lf 6644392003) (lf 8855419040162426601526) (lf 6644392003) (lf 6644392003)) (node (lf 140202833862815) (lf 9372026971011221946454) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359031) (lf 7674755344256643710998) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140627843104918) (lf 8265105198911463276568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129206509478091) (lf 1026943867054456890) (lf 129206509478091) (lf 129206509478091)) (node (lf 135805726941351) (lf 7305541231908302716936) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 114360215797796) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 12214255627) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 116561923440716) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1080976068271767624) (lf 6107619411) (lf 6107619411)) (node (lf 1007735) (lf 7010429357724455305228) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 136348770959432) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 1053942375476838454) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354475983000) (lf 8412724216084984234060) (lf 136354475983000) (lf 136354475983000)) (node (lf 140203773386943) (lf 87970862596116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 101715094446217) (lf 9150404799263056248856) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505183301) (lf 8855491097756464660534) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555735073) (lf 9371999951612480929882) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473729) (lf 855785094605422618) (lf 3473729) (lf 3473729))) (node (node (lf 1008894837821472912) (lf 9371954879332323426328) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535388921869) (lf 1117024657037197370) (lf 44535388921869) (lf 44535388921869)) (node (lf 109412288176133265261609002) (lf 5903651732698609958920) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3408241) (lf 114360350015526) (lf 3408241) (lf 3408241)))) (node (node (node (lf 83572548509830) (lf 16107233392) (lf 83572548509830) (lf 83572548509830)) (node (lf 11879694480) (lf 131955623329876) (lf 11879694480) (lf 11879694480)) (node (lf 51132995510293) (lf 1053959967663112264) (lf 51132995510293) (lf 51132995510293)) (node (lf 135255098540210) (lf 7231817308207136849932) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013756563) (lf 1080980468130512980) (lf 12013756563) (lf 12013756563)) (node (lf 11585104749883086422042) (lf 918834384642572342) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122060489244826) (lf 9150548947436481200212) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178765) (lf 104463537258516) (lf 3178765) (lf 3178765))) (node (node (lf 981871590588432522) (lf 1008889885857677336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276495052932) (lf 112155286896698) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6913024035) (lf 8855491124144743727206) (lf 6913024035) (lf 6913024035)) (node (lf 3457357) (lf 96767761055776) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 12214403126) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1008918473160097856) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 7305649318299359805448) (lf 7315693645) (lf 7315693645)) (node (lf 3506553) (lf 130853695766576) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 123154362793995) (lf 15973417070) (lf 1204359)) (node (lf 8486322024707295297670) (lf 15435874362) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712209) (lf 1035947767908483136) (lf 1712209) (lf 1712209)) (node (lf 140203773485287) (lf 96766150443016) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1187975) (lf 123154362794042) (lf 1187975) (lf 1187975)) (node (lf 12416491669) (lf 128657893703776) (lf 12416491669) (lf 12416491669)) (node (lf 14430134471) (lf 1117018059967332424) (lf 14430134471) (lf 14430134471)) (node (lf 17114783959) (lf 12349177868) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834835) (lf 1144040758250029158) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926223028272) (lf 8265096208204882935862) (lf 175926223028272) (lf 175926223028272)) (node (lf 69825498701903) (lf 9372026969911710318676) (lf 69825498701903) (lf 69825498701903)) (node (lf 3522845) (lf 999900282413105174) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 8412634115505134338072) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1053958868151468090) (lf 40136939708425) (lf 40136939708425)) (node (lf 125909249589412) (lf 1507445) (lf 125909249589412) (lf 125909249589412)) (node (lf 3318163) (lf 7305658340891777351716) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 963853892201398296) (lf 111063962566726) (lf 4630814725)) (node (lf 128654337392778) (lf 17046683712) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556881) (lf 1117021358502264896) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662171728) (lf 107761266884616) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3288473613) (lf 116553870278663) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 136355548954736) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430150809) (lf 8634031101774372962380) (lf 14430150809) (lf 14430150809)) (node (lf 1007675) (lf 7010456383720266088468) (lf 1007675) (lf 1007675))) (node (node (lf 1261025489527685128) (lf 128653061865496) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 15235326147) (lf 8486511180285328752694) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612319) (lf 8634085152666482901082) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522871) (lf 130851950936086) (lf 3522871) (lf 3522871))) (node (node (lf 6509830169) (lf 9371909843336049639448) (lf 6509830169) (lf 6509830169)) (node (lf 120410416439491) (lf 1117015860944044090) (lf 120410416439491) (lf 120410416439491)) (node (lf 1108016365720846502) (lf 76974940848136) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457383) (lf 7305703377987562766374) (lf 3457383) (lf 3457383)))) (node (node (node (lf 581639) (lf 524299) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 125358016593996) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 981901273039798344) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 7674512144379207122956) (lf 1007715) (lf 1007715))) (node (node (lf 14027202705) (lf 954875280517398604) (lf 14027202705) (lf 14027202705)) (node (lf 12416639129) (lf 100060390490166) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905995) (lf 8855464088253328293964) (lf 52232909905995) (lf 52232909905995)) (node (lf 140203706269886) (lf 91269397528596) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10805780617) (lf 981868287690752024) (lf 10805780617) (lf 10805780617)) (node (lf 55531042021381) (lf 9372062982216054931510) (lf 55531042021381) (lf 55531042021381)) (node (lf 1585320401323032608) (lf 8486529217773582450784) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3227973) (lf 12349292570) (lf 3227973) (lf 3227973))) (node (node (lf 2886000675) (lf 9150611964845915668504) (lf 2886000675) (lf 2886000675)) (node (lf 51132458639373) (lf 116553870278720) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411962027) (lf 84671522357256) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359091) (lf 114360618450986) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 17046683655) (lf 614411) (lf 614411)) (node (lf 131953275027600) (lf 123159664394326) (lf 131953275027600) (lf 131953275027600)) (node (lf 102762974726246480931749908) (lf 1008926169741606984) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 6125039685380314759180) (lf 2023543) (lf 2023543))) (node (node (lf 5704425491) (lf 1035945571099918422) (lf 5704425491) (lf 5704425491)) (node (lf 35738356244511) (lf 1008906378532159542) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321755) (lf 8855419056655101018196) (lf 6510321755) (lf 6510321755)) (node (lf 3244303) (lf 108861583835156) (lf 3244303) (lf 3244303))) (node (node (lf 2214813717) (lf 1080947480969347096) (lf 2214813717) (lf 2214813717)) (node (lf 56629748359235) (lf 123151745351738) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789603) (lf 9150666053121420951658) (lf 15369789603) (lf 15369789603)) (node (lf 3342675) (lf 999900283084193824) (lf 3342675) (lf 3342675))) (node (node (lf 15369281699) (lf 119858981978166) (lf 15369281699) (lf 15369281699)) (node (lf 5302214727) (lf 1144026463994478656) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574827) (lf 828753600028393480) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375485) (lf 999903583229689918) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335435) (lf 10201686040) (lf 7674737351848366751806) (lf 1335435)) (node (lf 3288637449) (lf 17046683706) (lf 3288637449) (lf 3288637449)) (node (lf 62127843418185) (lf 1026943867054456896) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 909828288926007304) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302667) (lf 131950724382778) (lf 1302667) (lf 1302667)) (node (lf 30239992635415) (lf 126459138850916) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967038103) (lf 1117019159478976584) (lf 14967038103) (lf 14967038103)) (node (lf 16577650871) (lf 107761535320076) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782210711) (lf 1144050654123114616) (lf 118209782210711) (lf 118209782210711)) (node (lf 175926222913568) (lf 9150539923744552026166) (lf 175926222913568) (lf 175926222913568)) (node (lf 105785658228184424395685918) (lf 8634058128869695373398) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3260711) (lf 7305766419586253045782) (lf 3260711) (lf 3260711))) (node (node (lf 12819112095) (lf 9371864807339775852568) (lf 12819112095) (lf 12819112095)) (node (lf 1477220814650114056) (lf 1026938369496236090) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 61029808136231) (lf 5534653800828964536328) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 96768029491236) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 1026904286984699928) (lf 130855172161606) (lf 13221568645)) (node (lf 7449485359) (lf 14630469704) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322190992) (lf 1144050653250650176) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16175186128) (lf 111059801817096) (lf 16175186128) (lf 16175186128))) (node (node (lf 3288604689) (lf 117656804573256) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841239) (lf 100060390441014) (lf 105015642841239) (lf 105015642841239)) (node (lf 16711950549) (lf 8412679180088710447180) (lf 16711950549) (lf 16711950549)) (node (lf 1711434936395595868) (lf 6051252713483388846100) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10268893333) (lf 819738698957897752) (lf 10268893333) (lf 10268893333)) (node (lf 14161633475) (lf 9371954895824997842998) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 8486529214475047567450) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3473723) (lf 828750302701420570) (lf 3473723) (lf 3473723))) (node (node (lf 53330676293649) (lf 8634058094784834912280) (lf 53330676293649) (lf 53330676293649)) (node (lf 8043708269824413548682) (lf 1117018059967332410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 8191020976244990836744) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3441003) (lf 7231979452087373643814) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 13691347020) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 136353133035596) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1053958868151468104) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 7453160222693544607756) (lf 679987) (lf 679987))) (node (node (lf 5570256915) (lf 1026932874287022156) (lf 5570256915) (lf 5570256915)) (node (lf 136351858475160) (lf 981884780365217846) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584825608357357961242) (lf 9150621000632472748108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 96766955749396) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1080947480969297944) (lf 1269787) (lf 1269787)) (node (lf 125908377182403) (lf 117653516058682) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101206689) (lf 9150639026026098540640) (lf 15101206689) (lf 15101206689)) (node (lf 3408201) (lf 111061009776666) (lf 3408201) (lf 3408201))) (node (node (lf 11208532131) (lf 9150620972045170425880) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082829) (lf 125351037042752) (lf 114912724082829) (lf 114912724082829)) (node (lf 130857655943338) (lf 828750301493461000) (lf 130857655943338) (lf 130857655943338)) (node (lf 3506547) (lf 7231979457584931782704) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1663115) (lf 100064618414134) (lf 1663115) (lf 1663115)) (node (lf 1499315) (lf 131955757547606) (lf 1499315) (lf 1499315)) (node (lf 117112149942421) (lf 1080983764853276744) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 7231844329804901122060) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 1008926172627337306) (lf 10268876947) (lf 10268876947)) (node (lf 69823216705591) (lf 1080963973643829302) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 9150593983432754987092) (lf 6510321749) (lf 6510321749)) (node (lf 3195157) (lf 122055723565076) (lf 3195157) (lf 3195157))) (node (node (lf 2214764557) (lf 954846689523990552) (lf 2214764557) (lf 2214764557)) (node (lf 98530627489893313900199942) (lf 131948912115770) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 101164197568520) (lf 15772442819) (lf 15772442819)) (node (lf 3473749) (lf 8191210140623480274976) (lf 3473749) (lf 3473749))) (node (node (lf 3691307043) (lf 128655075131446) (lf 3691307043) (lf 3691307043)) (node (lf 7449731143) (lf 1026937269984591936) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 7453232278088559411208) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473789) (lf 999906881764573252) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 548883) (lf 3408255) (lf 13289062470) (lf 548883)) (node (lf 100617059360931) (lf 589882) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040730831) (lf 1144030862041055296) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090831) (lf 7231889363602151653384) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 112159850864778) (lf 1035927978913873974) (lf 112159850864778) (lf 112159850864778)) (node (lf 1515699) (lf 126458467762266) (lf 1515699) (lf 1515699)) (node (lf 47834326425623) (lf 1053965465221333064) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 828759097855049740) (lf 7986798647) (lf 7986798647))) (node (node (lf 954846693886673028) (lf 1080987064931844192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015575691422) (lf 8043699250522946633782) (lf 105015575691422) (lf 105015575691422)) (node (lf 761933) (lf 8634112170965712289876) (lf 761933) (lf 761933)) (node (lf 3424537) (lf 7305631311597431685142) (lf 3424537) (lf 3424537))) (node (node (lf 1279072873855795212) (lf 1035911484024619032) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 127008023109831) (lf 1026932871938015290) (lf 127008023109831) (lf 127008023109831)) (node (lf 13134604257418382426180) (lf 855771897982861344) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490135) (lf 8191246169420499304480) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7158066364012550996100) (lf 83571943931928) (lf 122058542137406) (lf 7158066364012550996100)) (node (lf 58827831861283) (lf 14630469696) (lf 58827831861283) (lf 58827831861283)) (node (lf 62128917192721) (lf 1035953265466703936) (lf 62128917192721) (lf 62128917192721)) (node (lf 8855513644349823500462) (lf 7305766411889671651336) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695879) (lf 117656804573248) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 128658296356966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631447) (lf 1117024657037197384) (lf 122609976631447) (lf 122609976631447)) (node (lf 206716307161204) (lf 7305586274501646270484) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7896026205551422750854) (lf 112160387203096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 5033746499) (lf 9371909859828724056118) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162959) (lf 9371972927815693402198) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260715) (lf 7674728322658879438870) (lf 3260715) (lf 3260715))) (node (node (lf 12819095703) (lf 9150539907251877609496) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 1080983764853276730) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143526567) (lf 6493884492663606050824) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391845) (lf 7305793448880598712356) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 1116976279800709144) (lf 13221666949) (lf 13221666949)) (node (lf 7449468967) (lf 16107044936) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1026932871938015304) (lf 5839167571) (lf 5839167571)) (node (lf 974965) (lf 6124985642184786214924) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 126453166161992) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 1008906378532044854) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159665344664) (lf 8486484170782192386124) (lf 123159665344664) (lf 123159665344664)) (node (lf 14093884496544902398014) (lf 7231844334202947633172) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12416393367) (lf 8486322012608304431128) (lf 12416393367) (lf 12416393367)) (node (lf 55530505150531) (lf 8855473083357955145782) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 9150621008329054142554) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 87971265249306) (lf 3375425) (lf 3375425))) (node (node (lf 1008894837821472912) (lf 8634085116382599184408) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1679437) (lf 1080992560946430010) (lf 1679437) (lf 1679437)) (node (lf 61030076801099) (lf 7305586267904576503816) (lf 61030076801099) (lf 61030076801099)) (node (lf 3285391) (lf 7674737338654227218470) (lf 3285391) (lf 3285391)))) (node (node (node (lf 684626317392527492) (lf 15435874311) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7583834161) (lf 125358553464916) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 1008923970718318664) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 6272586616372495335436) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 1026937272333533268) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909034) (lf 1080963973643763766) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 9372026965513663807564) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 12349243412) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707987) (lf 954846689523925016) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026937276964839618) (lf 128649974513722) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6778806339) (lf 9150639028225121796196) (lf 6778806339) (lf 6778806339)) (node (lf 3293515) (lf 828753601639006240) (lf 3293515) (lf 3293515))) (node (node (lf 12013854883) (lf 9372062965723380514840) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260748) (lf 954875276826345536) (lf 114362968260748) (lf 114362968260748)) (node (lf 7315742797) (lf 8191075019440519381000) (lf 7315742797) (lf 7315742797)) (node (lf 3424633) (lf 8191246178216592326704) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 83571943604235) (lf 13960151120) (lf 1204357)) (node (lf 1035923583015338118) (lf 14630469690) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 1144031961552699456) (lf 14966972615) (lf 14966972615)) (node (lf 132507192058031) (lf 7231916385199915925512) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647215) (lf 9328656442) (lf 647215) (lf 647215)) (node (lf 12013838485) (lf 139652607492186) (lf 12013838485) (lf 12013838485)) (node (lf 12618104422856248672278) (lf 1035953265466703944) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130775) (lf 882806691430170636) (lf 16712130775) (lf 16712130775))) (node (node (lf 84023517438318590189256710) (lf 1080990363466727526) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019320927797406) (lf 9150503894947532996662) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 69825498701915) (lf 8855491114249139077204) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 96767089967126) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 1143997876692123672) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575865442438) (lf 981901273039798330) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 125909316706469) (lf 936845487368699952) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 122056528871456) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 918817895927611416) (lf 8191291225207982391364) (lf 2483134469)) (node (lf 95668988559498) (lf 15704342592) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178595533) (lf 1144039658134208576) (lf 132505178595533) (lf 132505178595533)) (node (lf 1974385) (lf 7453367386077380771848) (lf 1974385) (lf 1974385))) (node (node (lf 7600842271574581133446) (lf 136348770959424) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 131957099724906) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 8265096220299510841420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 6125012668180596998164) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768329) (lf 123155503644696) (lf 18143619768329) (lf 18143619768329)) (node (lf 13356277955) (lf 9150566945342316298294) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 9372062999808240975958) (lf 140202699612375) (lf 140202699612375)) (node (lf 3408183) (lf 111060741341206) (lf 3408183) (lf 3408183))) (node (node (lf 1318945) (lf 8486466127796380549144) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 1035951066443415610) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143297191) (lf 7453115184498247565320) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359079) (lf 122056797306916) (lf 3359079) (lf 3359079)))) (node (node (node (lf 73735) (lf 12214951990) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 117661435084876) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 1117004865827602504) (lf 6107586627) (lf 6107586627)) (node (lf 974947) (lf 7231790286609372577804) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 139647037456456) (lf 14026940553) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 1080963973643714614) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354475966616) (lf 9150593979034708475980) (lf 136354475966616) (lf 136354475966616)) (node (lf 140204243271902) (lf 7010501419716539875348) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10268876937) (lf 9371765728147973521432) (lf 10268876937) (lf 10268876937)) (node (lf 55531042054213) (lf 9150639002936354357302) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348688) (lf 9150666044325327929434) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 882806692369694746) (lf 3506497) (lf 3506497))) (node (node (lf 123156108083344) (lf 8486529178191163850776) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928551710789) (lf 1144046255204073530) (lf 59928551710789) (lf 59928551710789)) (node (lf 109412288176133265261412394) (lf 6125012661583527231496) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3441009) (lf 122056931524646) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106507) (lf 16107266160) (lf 106507) (lf 106507)) (node (lf 16107577518) (lf 136353669906516) (lf 16107577518) (lf 16107577518)) (node (lf 12544308438262509879364) (lf 1080981565829988424) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 991349) (lf 7305604284502109274124) (lf 991349) (lf 991349))) (node (node (lf 14161240211) (lf 1117009265149542484) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 954863182198407222) (lf 1564735) (lf 1564735)) (node (lf 122060489179290) (lf 8265123246295321624660) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195149) (lf 7453367392674450538516) (lf 3195149) (lf 3195149))) (node (node (lf 119857371897994) (lf 1026904284635594776) (lf 119857371897994) (lf 119857371897994)) (node (lf 8412670172895966150788) (lf 116553870278714) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023779) (lf 9150639029324633423974) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 855785095008075808) (lf 3490125) (lf 3490125))) (node (node (lf 8338730055520019054755) (lf 112162400469046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465223) (lf 1026932871938015296) (lf 5436465223) (lf 5436465223)) (node (lf 13429734148749317144652) (lf 7674584199774221926408) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3539321) (lf 882809992917844030) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335431) (lf 126452897726475) (lf 7305793463174249873470) (lf 1335431)) (node (lf 3288653861) (lf 15704342586) (lf 3288653861) (lf 3288653861)) (node (lf 53331750412361) (lf 1053962166686400576) (lf 53331750412361) (lf 53331750412361)) (node (lf 131407411994831) (lf 855785093397463048) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302673) (lf 123154631229498) (lf 1302673) (lf 1302673)) (node (lf 1351829) (lf 131956428636256) (lf 1351829) (lf 1351829)) (node (lf 14430134423) (lf 1144039658134208584) (lf 14430134423) (lf 14430134423)) (node (lf 17114783927) (lf 7231979437793722482700) (lf 17114783927) (lf 17114783927))) (node (node (lf 100615985504407) (lf 1080992562489983082) (lf 100615985504407) (lf 100615985504407)) (node (lf 175926223028256) (lf 8412670160794827784246) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701855) (lf 9372062998708729348180) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178785) (lf 12349259798) (lf 3178785) (lf 3178785))) (node (node (lf 6375858207) (lf 8486421091800106762264) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 1080980466318344250) (lf 44535120453641) (lf 44535120453641)) (node (lf 125909249589412) (lf 1507451) (lf 125909249589412) (lf 125909249589412)) (node (lf 3342687) (lf 91270471270436) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9463472261) (lf 963853888912556043) (lf 114362497499206) (lf 9463472261)) (node (lf 3288719403) (lf 13690830920) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579089) (lf 1144042956669141056) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792662171696) (lf 7674737322161552801800) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5435957261) (lf 116557292929096) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 139654083887216) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950551) (lf 8855392030659290234956) (lf 16711950551) (lf 16711950551)) (node (lf 1007725) (lf 7231817312605183361044) (lf 1007725) (lf 1007725))) (node (node (lf 1261025489527668744) (lf 131951596797976) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 13624729795) (lf 8634085132875273601078) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 8855446081551400173658) (lf 140202699579599) (lf 140202699579599)) (node (lf 3359035) (lf 6051252716781923729434) (lf 3359035) (lf 3359035))) (node (node (lf 4362346513) (lf 8265123213309972791320) (lf 4362346513) (lf 4362346513)) (node (lf 129206509461699) (lf 1144037459110920250) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071983720075411622) (lf 5682263782215928414216) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3539303) (lf 96768163708966) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1122439) (lf 1138752) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 126457528238156) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1008922871206674504) (lf 14295916739) (lf 14295916739)) (node (lf 1007699) (lf 81373255860236) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 963882479503720524) (lf 1543675923) (lf 1543675923)) (node (lf 16711622839) (lf 918834384642506806) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905947) (lf 9150611993433217990732) (lf 52232909905947) (lf 52232909905947)) (node (lf 1148553160883421374) (lf 93468420816916) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12416458905) (lf 1008889885857628184) (lf 12416458905) (lf 12416458905)) (node (lf 97926681079912863791333380) (lf 4832362554) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321425) (lf 9150612004428334268512) (lf 15101321425) (lf 15101321425)) (node (lf 3211591) (lf 8191210137324945391642) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 9371972893730832941080) (lf 3422871587) (lf 3422871587)) (node (lf 100344827939109294114947140) (lf 117653516124224) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411765419) (lf 6051252706886319079432) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391859) (lf 130853293113386) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155211) (lf 17046683659) (lf 1155211) (lf 1155211)) (node (lf 16107577488) (lf 125358687682646) (lf 16107577488) (lf 16107577488)) (node (lf 12544308438262509764628) (lf 1026940568519524424) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8523817079) (lf 6272613637970259607564) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704458261) (lf 1080981567373705302) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956091) (lf 1026920777310076982) (lf 69823350956091) (lf 69823350956091)) (node (lf 6241869909) (lf 9150566961834990714964) (lf 6241869909) (lf 6241869909)) (node (lf 3260687) (lf 7674755343157132083220) (lf 3260687) (lf 3260687))) (node (node (lf 2214813709) (lf 1116976278525181976) (lf 2214813709) (lf 2214813709)) (node (lf 47834058006599) (lf 125351037042746) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772475619) (lf 9372063010803357253738) (lf 15772475619) (lf 15772475619)) (node (lf 3375445) (lf 12349341728) (lf 3375445) (lf 3375445))) (node (node (lf 15369281669) (lf 123157516910646) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 963886874261880896) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929871) (lf 7010510420318724866056) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391869) (lf 12752191550) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597579) (lf 819738704125280280) (lf 8191246185913173721150) (lf 1597579)) (node (lf 162730942447652) (lf 589888) (lf 162730942447652) (lf 162730942447652)) (node (lf 62128917192781) (lf 1053965465221333056) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 936849886690279432) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433739) (lf 136348770959418) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 128658162139236) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650887) (lf 1144040757645852744) (lf 16577650887) (lf 16577650887)) (node (lf 9372063017957162926262) (lf 8191246158425383026700) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1597507) (lf 9371900852629469298742) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 9150566962934502342742) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375401) (lf 8191210135125922136086) (lf 3375401) (lf 3375401))) (node (node (lf 14966595743) (lf 8043735262827291246616) (lf 14966595743) (lf 14966595743)) (node (lf 1477224663142137864) (lf 1117010363385823290) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 13208400242012121219142) (lf 5682227753418909384712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 891813892295540772) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 1035911486239457304) (lf 122059347443786) (lf 10000375941)) (node (lf 3154468903) (lf 15033172040) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118928) (lf 954875276826345544) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175186096) (lf 114358336749576) (lf 16175186096) (lf 16175186096))) (node (node (lf 5436088337) (lf 119855827861576) (lf 5436088337) (lf 5436088337)) (node (lf 100617327796375) (lf 918834384642457654) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101239449) (lf 9150548943038434689100) (lf 15101239449) (lf 15101239449)) (node (lf 2089087) (lf 6125039689778361270292) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349911) (lf 819738699360550936) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235375299) (lf 8486529194683838267446) (lf 15235375299) (lf 15235375299)) (node (lf 9371954918371161194654) (lf 8634103167064992415834) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3506491) (lf 7010483408616565243930) (lf 3506491) (lf 3506491))) (node (node (lf 87046201075363972919787536) (lf 9150566928849641881624) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8634004080183119200394) (lf 1144039658134208570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 104464745218086) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 139651667968076) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 1080980466318344264) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 7674521151578461880332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 1144026464867303500) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 1008906378532094006) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608357357895706) (lf 9371981929517390020684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 855785094202769428) (lf 3326211) (lf 3326211))) (node (node (lf 3959676955) (lf 1116976278525132824) (lf 3959676955) (lf 3959676955)) (node (lf 125908377247941) (lf 119852807749690) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709957996704) (lf 9150666047623862812768) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457353) (lf 6125057710773940551712) (lf 3457353) (lf 3457353))) (node (node (lf 11476967587) (lf 9371981900930087698456) (lf 11476967587) (lf 11476967587)) (node (lf 112713566560397) (lf 126450682888256) (lf 112713566560397) (lf 112713566560397)) (node (lf 129207784521898) (lf 7010483398720960593928) (lf 129207784521898) (lf 129207784521898)) (node (lf 3539315) (lf 104465416306736) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1155085) (lf 954863185621057590) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 136353804124246) (lf 1466531) (lf 1466531)) (node (lf 14295802005) (lf 1117012562409111624) (lf 14295802005) (lf 14295802005)) (node (lf 8523800679) (lf 7305631306099873546252) (lf 8523800679) (lf 8523800679))) (node (node (lf 14295408787) (lf 1080983766396960858) (lf 14295408787) (lf 14295408787)) (node (lf 69823216672815) (lf 1116992771199664182) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321741) (lf 9371954912317672259668) (lf 6510321741) (lf 6510321741)) (node (lf 3211543) (lf 130851816718356) (lf 3211543) (lf 3211543))) (node (node (lf 6241394709) (lf 963853888912949272) (lf 6241394709) (lf 6241394709)) (node (lf 98531217785703672605851654) (lf 136347495497786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 855758703843328008) (lf 15772442787) (lf 15772442787)) (node (lf 3490133) (lf 104464342564896) (lf 3490133) (lf 3490133))) (node (node (lf 6912598055) (lf 131953610063926) (lf 6912598055) (lf 6912598055)) (node (lf 7449862223) (lf 1035944469373550656) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 7674593206973476683784) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3506557) (lf 13154844740) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 1071965575314260038) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 13690830906) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 981902372551442496) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090799) (lf 93467615510536) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 112159649513604) (lf 1116992771199516679) (lf 112159649513604) (lf 112159649513604)) (node (lf 12416606373) (lf 128657491050586) (lf 12416606373) (lf 12416606373)) (node (lf 52232641372183) (lf 1080987063388209224) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 7010555458514021908492) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 1237015) (lf 1237015)) (node (lf 139650796011694) (lf 8265060179407863906358) (lf 139650796011694) (lf 139650796011694)) (node (lf 1826911) (lf 8855473099850629562452) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 87970996813846) (lf 3490073) (lf 3490073))) (node (node (lf 2214846487) (lf 1053925882802536472) (lf 2214846487) (lf 2214846487)) (node (lf 963883583311200390) (lf 1080976068271767610) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13134604257418382426148) (lf 10738376736) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3359067) (lf 108862389141536) (lf 3359067) (lf 3359067)))) (node (node (node (lf 872488965) (lf 83572212367384) (lf 8191246189211708604484) (lf 872488965)) (node (lf 10994520702000933650442) (lf 15033172032) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 101553901283135817486237712) (lf 1053967664244621376) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 9372026984762365821102) (lf 7674701293364533772296) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1433759) (lf 119856096297024) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 131956831289446) (lf 105015777091763) (lf 105015777091763)) (node (lf 118211661586583) (lf 1144046255204073544) (lf 118211661586583) (lf 118211661586583)) (node (lf 25233924212) (lf 8191029990041315360788) (lf 25233924212) (lf 25233924212))) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 5570617411) (lf 8265123229802647207990) (lf 5570617411) (lf 5570617411)) (node (lf 140202833862871) (lf 9150621006130030886998) (lf 140202833862871) (lf 140202833862871)) (node (lf 3309867) (lf 107762206408726) (lf 3309867) (lf 3309867))) (node (node (lf 14966579351) (lf 9371900836136794882072) (lf 14966579351) (lf 14966579351)) (node (lf 113813212455107) (lf 1117012562409111610) (lf 113813212455107) (lf 113813212455107)) (node (lf 127008828350631) (lf 828739306377019400) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424613) (lf 7674737337554715590692) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 1143997877296545816) (lf 13221798021) (lf 13221798021)) (node (lf 7449600047) (lf 16643981384) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1035940071326974024) (lf 6107603027) (lf 6107603027)) (node (lf 958547) (lf 6272559594774731063308) (lf 958547) (lf 958547))) (node (node (lf 14026940557) (lf 131948912115719) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 1026920777309962294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867253227672) (lf 9150566957436944203852) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 140204310388959) (lf 7305631310497920057364) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 88520954912905) (lf 8633895965198249279512) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042021443) (lf 9150620988537844842550) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690051105) (lf 8855491117547673960538) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408193) (lf 828759098794573850) (lf 3408193) (lf 3408193))) (node (node (lf 123156108132504) (lf 8855446045267516456984) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535388921925) (lf 1117021358502264890) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 8191029983444245594120) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 8191246172719034187814) (lf 3309935) (lf 3309935)))) (node (node (node (lf 79174032212100) (lf 15435874315) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703057) (lf 126458065109076) (lf 7583703057) (lf 7583703057)) (node (lf 51132995625029) (lf 1026938369496236104) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 828747003226963980) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 1035944471588290644) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909018) (lf 1116992771199598646) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 9372062994310682837068) (lf 120410684874907) (lf 120410684874907)) (node (lf 3547567) (lf 7231979442191768993812) (lf 3547567) (lf 3547567))) (node (node (lf 120407194820755) (lf 963853888912883736) (lf 120407194820755) (lf 120407194820755)) (node (lf 954875284410613892) (lf 131948912050234) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7181492323) (lf 9150666049822886068324) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 91270202834976) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 12214288438) (lf 15235080355) (lf 15235080355)) (node (lf 112713499443340) (lf 963882476215304256) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584194661) (lf 87970057289736) (lf 7584194661) (lf 7584194661)) (node (lf 3449251) (lf 108863462883376) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 112159246352395) (lf 14899675230) (lf 1335429)) (node (lf 1035927981061849222) (lf 15033172026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 1008926169741606976) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735759) (lf 7305703361494888349704) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 81605370723245044590002182) (lf 9060286522) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515685) (lf 125359358771296) (lf 1515685) (lf 1515685)) (node (lf 12618104419007622332438) (lf 1053967664244621384) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130743) (lf 891813890684928012) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279848181766) (lf 1080990363735162982) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1144019320927797406) (lf 9371864823832450269238) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690034719) (lf 9371999948313946046548) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440925) (lf 855785094336987158) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 7896125281440327368728) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489704943750) (lf 1008922871206674490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15369781444) (lf 11812167728) (lf 15369781444) (lf 15369781444)) (node (lf 3490139) (lf 130852622024736) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 954846692946640920) (lf 114362363281476) (lf 4630618117)) (node (lf 1053937981793255562) (lf 16107044928) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353743) (lf 1117019159478976576) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856716849) (lf 7674728314962298044424) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1140957193) (lf 112159246352456) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 136355146301546) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101255893) (lf 8412670172889455689804) (lf 15101255893) (lf 15101255893)) (node (lf 1007723) (lf 6272586620770541846548) (lf 1007723) (lf 1007723))) (node (node (lf 18143619751945) (lf 125354526933016) (lf 18143619751945) (lf 18143619751945)) (node (lf 13624713411) (lf 9371927874227233570870) (lf 13624713411) (lf 13624713411)) (node (lf 122610245099679) (lf 8412724223781565628506) (lf 122610245099679) (lf 122610245099679)) (node (lf 3424567) (lf 114359276273686) (lf 3424567) (lf 3424567))) (node (node (lf 6509830175) (lf 8634040080386325397528) (lf 6509830175) (lf 6509830175)) (node (lf 129206375243971) (lf 1053965465221333050) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805189808295) (lf 7674476113383164837896) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 130852890460196) (lf 3408231) (lf 3408231)))) (node (node (node (lf 188423) (lf 475143) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 119860458373196) (lf 16040468655) (lf 16040468655)) (node (lf 102157552558725185994768402) (lf 1144026463994478664) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 974931) (lf 7305577262904345001996) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 139647305891912) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 1116992771199549494) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 9371954907919625748556) (lf 1794139) (lf 1794139)) (node (lf 140204243271870) (lf 90169885884436) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 12416393365) (lf 83567179153432) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 9150666024534118629430) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401457348640) (lf 9372026973210245202010) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522881) (lf 891813891624452122) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 8634103130781108699160) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1144050653250650170) (lf 42336231399437) (lf 42336231399437)) (node (lf 109412288167125515646877738) (lf 828747002958528520) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457393) (lf 12349423658) (lf 3457393) (lf 3457393)))) (node (node (node (lf 221195) (lf 16643981323) (lf 221195) (lf 221195)) (node (lf 131953275027600) (lf 139652204838996) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308438262509879316) (lf 1117010363385823304) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 958565) (lf 7674539165976971395084) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 981902375571374166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244535) (lf 963870381587365942) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410617757850) (lf 8412697198885266473044) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162383) (lf 7674728321559367811092) (lf 3162383) (lf 3162383))) (node (node (lf 119857170497674) (lf 1035911484024553496) (lf 119857170497674) (lf 119857170497674)) (node (lf 1026937276964839556) (lf 117653516124218) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772459235) (lf 9150666050922397696102) (lf 15772459235) (lf 15772459235)) (node (lf 3178833) (lf 882806692772347936) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 116560447045686) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 1035940071326974016) (lf 6376005711) (lf 6376005711)) (node (lf 1957999) (lf 90169080578056) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 891817192172601406) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 131950455947275) (lf 7674728344649111994430) (lf 1597575)) (node (lf 2617548809) (lf 16107044922) (lf 2617548809) (lf 2617548809)) (node (lf 62128917192783) (lf 1117012562409111616) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407411994799) (lf 882806691161735176) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433745) (lf 125351036928011) (lf 1433745) (lf 1433745)) (node (lf 101167016476820) (lf 136354475212896) (lf 101167016476820) (lf 101167016476820)) (node (lf 14967038151) (lf 1053968763756265544) (lf 14967038151) (lf 14967038151)) (node (lf 16577781975) (lf 8191210129628363997196) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 1080992562758418538) (lf 118209782161559) (lf 118209782161559)) (node (lf 1441187619047604256) (lf 8486457137089800208438) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364451415) (lf 8265123247394833252438) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244321) (lf 1071957876451164182) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 8855355973274968883224) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 1117009263874179130) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369535652) (lf 13288513606) (lf 15369535652) (lf 15369535652)) (node (lf 3375457) (lf 828759099465662500) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 981868290710913048) (lf 8781587036667273412678) (lf 10000343173)) (node (lf 3288719399) (lf 14227767368) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353681) (lf 1117024657037197376) (lf 132506252353681) (lf 132506252353681)) (node (lf 1657386792527724592) (lf 108860778528776) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 2214731785) (lf 116553870278667) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669463) (lf 139654620758136) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255833) (lf 9150539935839179931724) (lf 15101255833) (lf 15101255833)) (node (lf 958573) (lf 7305604288900155785236) (lf 958573) (lf 958573))) (node (node (lf 88520954929301) (lf 136349643374616) (lf 88520954929301) (lf 88520954929301)) (node (lf 14161600707) (lf 8855446061760190873654) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579551) (lf 9150593986731289870426) (lf 140202699579551) (lf 140202699579551)) (node (lf 3391803) (lf 6125039693076896153626) (lf 3391803) (lf 3391803))) (node (node (lf 6510092321) (lf 8412697165899917639704) (lf 6510092321) (lf 6510092321)) (node (lf 129207314800843) (lf 1053967664244621370) (lf 129207314800843) (lf 129207314800843)) (node (lf 1108012517094375590) (lf 5903624711100845686792) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359083) (lf 891813892429758502) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 1105992) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 128656551526476) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1026937269984591944) (lf 14295916691) (lf 14295916691)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 981896878281670732) (lf 1812127763) (lf 1812127763)) (node (lf 136901614297241) (lf 954863182198341686) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 9371972922318135263308) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 828759098391920660) (lf 3195139) (lf 3195139))) (node (node (lf 12416393353) (lf 1035911484024504344) (lf 12416393353) (lf 12416393353)) (node (lf 117111747289283) (lf 112155286831162) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321377) (lf 9371972933313251541088) (lf 15101321377) (lf 15101321377)) (node (lf 3227975) (lf 104463939911706) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 8634112137980363456536) (lf 6644097059) (lf 6644097059)) (node (lf 100344827939109294114897932) (lf 119852807815232) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857656139978) (lf 6125039683181291503624) (lf 130857656139978) (lf 130857656139978)) (node (lf 3424627) (lf 855785096081817648) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1269899) (lf 100064886734902) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 126458199326806) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 1035947767908483144) (lf 14295916741) (lf 14295916741)) (node (lf 8121147495) (lf 828750301761896460) (lf 8121147495) (lf 8121147495))) (node (node (lf 5704425477) (lf 1117010364392734806) (lf 5704425477) (lf 5704425477)) (node (lf 69823350956087) (lf 1035927976699035702) (lf 69823350956087) (lf 69823350956087)) (node (lf 6241869901) (lf 9371927890719907987540) (lf 6241869901) (lf 6241869901)) (node (lf 3293455) (lf 111060607123476) (lf 3293455) (lf 3293455))) (node (node (lf 6241394715) (lf 1143997876692058136) (lf 6241394715) (lf 6241394715)) (node (lf 56630151028807) (lf 126450682888250) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007363) (lf 9372063014101892137072) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 7231979448788838760480) (lf 3391829) (lf 3391829))) (node (node (lf 125355399856260) (lf 125356540198966) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 981901273039798336) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574823) (lf 7231871349203642138632) (lf 69826572574823) (lf 69826572574823)) (node (lf 3416479) (lf 891820490707484740) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335443) (lf 819738704393715736) (lf 108864402407486) (lf 1335443)) (node (lf 162730942431240) (lf 13690830912) (lf 162730942431240) (lf 162730942431240)) (node (lf 62127843418129) (lf 1080987063388209216) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773452463) (lf 999900281473581064) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695883) (lf 139647305891898) (lf 1695883) (lf 1695883)) (node (lf 65424633159703) (lf 131956697071716) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430036119) (lf 1080992560946430024) (lf 14430036119) (lf 14430036119)) (node (lf 2039929) (lf 130851279847436) (lf 2039929) (lf 2039929))) (node (node (lf 7895918115861830975622) (lf 10201022488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4765294659) (lf 8412679167994082541622) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 8412724221582542372950) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 104463671476246) (lf 3457321) (lf 3457321))) (node (node (lf 10671579287) (lf 8265096191712208519192) (lf 10671579287) (lf 10671579287)) (node (lf 1663051) (lf 1144031961552699450) (lf 1663051) (lf 1663051)) (node (lf 13208400242012121219110) (lf 5903588682303826657288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 12349374500) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 1053925884748972056) (lf 122059750096976) (lf 11074117765)) (node (lf 4228243499) (lf 15301640264) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670224) (lf 963882476215304264) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507124760752) (lf 122054918258696) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5436219409) (lf 123154362794056) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 954863182198292534) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711852185) (lf 9371909871923351961676) (lf 16711852185) (lf 16711852185)) (node (lf 69826438225983) (lf 6272613642368306118676) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780631) (lf 819738699897421848) (lf 10805780631) (lf 10805780631)) (node (lf 8338874188302428700867) (lf 8855464076158700388406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161129118) (lf 8855464095949909688410) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522875) (lf 7231844337501482516506) (lf 3522875) (lf 3522875))) (node (node (lf 123705863954585) (lf 9371927857734559154200) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634058124478226456714) (lf 1080990361923141690) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 61030211084363) (lf 5903633718300100444168) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178861) (lf 7305793449980110340134) (lf 3178861) (lf 3178861)))) (node (node (node (lf 40133852274697) (lf 14362001419) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362477615) (lf 117661971955796) (lf 4362477615) (lf 4362477615)) (node (lf 14698569923) (lf 1117009263874179144) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 82472767504396) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 963886877550231636) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115739) (lf 1026920777310011446) (lf 34638576115739) (lf 34638576115739)) (node (lf 104576584816600607743361050) (lf 8855491109851092566092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 882806691967041556) (lf 3350935) (lf 3350935))) (node (node (lf 3959644179) (lf 1143997876692008984) (lf 3959644179) (lf 3959644179)) (node (lf 117111747289221) (lf 123151745286202) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 9372063005305799114848) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 6493992592248802672672) (lf 3490121) (lf 3490121))) (node (node (lf 12013838499) (lf 8855491081263790243864) (lf 12013838499) (lf 12013838499)) (node (lf 114912724033677) (lf 131948912115776) (lf 114912724033677) (lf 114912724033677)) (node (lf 1071985919098699946) (lf 7231844327605877866504) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3252619) (lf 8781505959779352690736) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9887797105876965343236) (lf 963870384875814966) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1466515) (lf 139652339056726) (lf 1466515) (lf 1466515)) (node (lf 117112082825364) (lf 1144034160575987784) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800663) (lf 7674566187574735667212) (lf 8523800663) (lf 8523800663))) (node (node (lf 10268876933) (lf 1117012563684425818) (lf 10268876933) (lf 10268876933)) (node (lf 96111964126363120197550110) (lf 1144014369366540342) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794717) (lf 8855464092651374805076) (lf 794717) (lf 794717)) (node (lf 3227927) (lf 5903651740395191353366) (lf 3227927) (lf 3227927))) (node (node (lf 6241394701) (lf 981868287690866712) (lf 6241394701) (lf 6241394701)) (node (lf 98531217821735768159698950) (lf 139646433034298) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8634112179769926238370) (lf 9127763976) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539285) (lf 7305793446681575456800) (lf 3539285) (lf 3539285))) (node (node (lf 6912663591) (lf 136351656640566) (lf 6912663591) (lf 6912663591)) (node (lf 14027448523) (lf 1053958868151468096) (lf 14027448523) (lf 14027448523)) (node (lf 110621361578709332299202606) (lf 8191102041038283653128) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3539325) (lf 1071964475802632260) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 13557497930) (lf 1106053)) (node (lf 127005875364007) (lf 14227767354) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 1026938369496236096) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735783) (lf 828759097586614280) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 647185) (lf 1116992772475125814) (lf 647185) (lf 647185)) (node (lf 12416606357) (lf 131956025983066) (lf 12416606357) (lf 12416606357)) (node (lf 65426780905495) (lf 1117015860944044104) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114800375) (lf 96766418878476) (lf 17114800375) (lf 17114800375))) (node (node (lf 47832447000599) (lf 1144037459715145824) (lf 47832447000599) (lf 47832447000599)) (node (lf 139650796011678) (lf 8412634131997808754742) (lf 139650796011678) (lf 139650796011678)) (node (lf 53332690034775) (lf 9150621005030519259220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522841) (lf 90170020102166) (lf 3522841) (lf 3522841))) (node (node (lf 4228128799) (lf 1080947480969412632) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 1117004865827602490) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13134604253569890156580) (lf 101166881873968) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391835) (lf 111061412429856) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409359877) (lf 83571943997464) (lf 108864805060676) (lf 1409359877)) (node (lf 10994736874783047434250) (lf 15301640256) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901350691461298487312) (lf 1080989262411497536) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9372026984762097385646) (lf 8191210127429340741640) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1695903) (lf 123154362794048) (lf 1695903) (lf 1695903)) (node (lf 101717107957927) (lf 136354877866086) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804653068487) (lf 1144050653250650184) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130745) (lf 82473304375316) (lf 16712130745) (lf 16712130745))) (node (node (lf 18143619768341) (lf 117657945423896) (lf 18143619768341) (lf 18143619768341)) (node (lf 6644359235) (lf 8412697182392592056374) (lf 6644359235) (lf 6644359235)) (node (lf 140202833862863) (lf 9150666042126304673878) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326251) (lf 108861718052886) (lf 3326251) (lf 3326251))) (node (node (lf 14966841503) (lf 8043744270026546003992) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 1144034160575987770) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805726941383) (lf 7231754255613330292744) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 108862657576996) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7231862348606289805445) (lf 12214255623) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 17046683720) (lf 11879702699) (lf 11879702699)) (node (lf 5704933443) (lf 1053954470104891464) (lf 5704933443) (lf 5704933443)) (node (lf 958515) (lf 828743704692031500) (lf 958515) (lf 958515))) (node (node (lf 10805715081) (lf 131948912115723) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 1035927976698921014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136353804877976) (lf 9371927886321861476428) (lf 136353804877976) (lf 136353804877976)) (node (lf 140204310388927) (lf 7674566191972782178324) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805780629) (lf 8855256894083166552088) (lf 10805780629) (lf 10805780629)) (node (lf 46734412161093) (lf 9371981917422762115126) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332689952801) (lf 9150639022727563657306) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440961) (lf 96767358402586) (lf 3440961) (lf 3440961))) (node (node (lf 123156108132496) (lf 9150593950447406153752) (lf 123156108132496) (lf 123156108132496)) (node (lf 51132727140427) (lf 1144042956669141050) (lf 51132727140427) (lf 51132727140427)) (node (lf 109412288176133265261609034) (lf 82472499068936) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3342703) (lf 108862791794726) (lf 3342703) (lf 3342703)))) (node (node (node (lf 83572078723204) (lf 15704612970) (lf 83572078723204) (lf 83572078723204)) (node (lf 62126769446929) (lf 128657088397396) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 1035945568885194824) (lf 46734814781461) (lf 46734814781461)) (node (lf 1728691) (lf 7010456379322219577356) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1080980467862077524) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957843482) (lf 1144014369366474806) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122060489244874) (lf 8855401042256591503444) (lf 122060489244874) (lf 122060489244874)) (node (lf 3383707) (lf 8191210134026410508308) (lf 3383707) (lf 3383707))) (node (node (lf 86871821664394) (lf 981868287690801176) (lf 86871821664394) (lf 86871821664394)) (node (lf 1026932878448541828) (lf 136347495432250) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6913024067) (lf 9372063007504822370404) (lf 6913024067) (lf 6913024067)) (node (lf 3391821) (lf 7010555469509138186272) (lf 3391821) (lf 3391821))) (node (node (lf 12013887651) (lf 12214337590) (lf 12013887651) (lf 12013887651)) (node (lf 114362968211596) (lf 981896874993221696) (lf 114362968211596) (lf 114362968211596)) (node (lf 7584194637) (lf 828752500516749320) (lf 7584194637) (lf 7584194637)) (node (lf 3473785) (lf 114361021104176) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 117656804573195) (lf 1071978769453793374) (lf 1597573)) (node (lf 1035927981531652230) (lf 15301640250) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 1026940568519524416) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735727) (lf 7674638242969750470664) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1187979) (lf 112155286781963) (lf 1187979) (lf 1187979)) (node (lf 1515669) (lf 126458870415456) (lf 1515669) (lf 1515669)) (node (lf 14967038163) (lf 1080989262411497544) (lf 14967038163) (lf 14967038163)) (node (lf 17114783975) (lf 999900281742016524) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546408279781031942) (lf 1117019160485757030) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35738356162593) (lf 8043735279319965663286) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701911) (lf 9150666041026793046100) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490077) (lf 882806692101259286) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 8265060162915189489688) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1035944469373550650) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369781412) (lf 104465953628222) (lf 15369781412) (lf 15369781412)) (node (lf 3539291) (lf 828753601907441700) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4630683653) (lf 954846693215076376) (lf 122058944790596) (lf 4630683653)) (node (lf 128654538793098) (lf 16643981376) (lf 128654538793098) (lf 128654538793098)) (node (lf 132506252353741) (lf 1144040757645852736) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722499121) (lf 8191237149027105013768) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 2214731789) (lf 112159514787912) (lf 2214731789) (lf 2214731789)) (node (lf 135802505339063) (lf 139653681234026) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711868629) (lf 8486457149184428113996) (lf 16711868629) (lf 16711868629)) (node (lf 1007707) (lf 828747003763834900) (lf 1007707) (lf 1007707))) (node (node (lf 1261021641035644936) (lf 126454038577176) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161584323) (lf 8412724203990356328502) (lf 14161584323) (lf 14161584323)) (node (lf 140202699612367) (lf 8486511200076538052698) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473719) (lf 122055857782806) (lf 3473719) (lf 3473719))) (node (node (lf 4362346521) (lf 9150548914451132366872) (lf 4362346521) (lf 4362346521)) (node (lf 129207314784459) (lf 1080987063388209210) (lf 129207314784459) (lf 129207314784459)) (node (lf 1108016365720846534) (lf 8190984947447971807240) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424615) (lf 828759099599880230) (lf 3424615) (lf 3424615)))) (node (node (node (lf 319495) (lf 475147) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 123158993305676) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 963886874261880904) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 7453151215494289850380) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 954875280248963148) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 1144014369366425654) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278171) (lf 8634103159368411021388) (lf 51133398278171) (lf 51133398278171)) (node (lf 140204243140798) (lf 7305658332095684329492) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 101715631349897) (lf 83567716024344) (lf 101715631349897) (lf 101715631349897)) (node (lf 55530505150469) (lf 9372026953419035902006) (lf 55530505150469) (lf 55530505150469)) (node (lf 1585320401457250336) (lf 9372063002007264231514) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 999900282681540634) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 8855464059666025971736) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 112155286896704) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962059) (lf 7231817306008113594376) (lf 131407411962059) (lf 131407411962059)) (node (lf 3482023) (lf 108863060230186) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 16644137080) (lf 352267) (lf 352267)) (node (lf 131953275027600) (lf 119861129461846) (lf 131953275027600) (lf 131953275027600)) (node (lf 12544308434414017740820) (lf 1144031961552699464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958549) (lf 6051252709085342334988) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 1008923973335646294) (lf 1220629) (lf 1220629)) (node (lf 35738356244527) (lf 981884780365283382) (lf 35738356244527) (lf 35738356244527)) (node (lf 999919527894007962) (lf 8486484175180238897236) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 107762072190996) (lf 3211535) (lf 3211535))) (node (node (lf 981871590588432522) (lf 1053925882802470936) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1630279) (lf 119852807815226) (lf 1630279) (lf 1630279)) (node (lf 15369789635) (lf 9372063008604333998182) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 891813892027105312) (lf 3342673) (lf 3342673))) (node (node (lf 6778298403) (lf 117659958689846) (lf 6778298403) (lf 6778298403)) (node (lf 7449747535) (lf 1117004865827602496) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929895) (lf 6494001586253917896712) (lf 62129856929895) (lf 62129856929895)) (node (lf 3219847) (lf 936853188446388286) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204363) (lf 10200743947) (lf 107764890763326) (lf 1204363)) (node (lf 3288653833) (lf 16643981370) (lf 3288653833) (lf 3288653833)) (node (lf 53331750395977) (lf 1144034160575987776) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 891813890416492552) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1695889) (lf 131950455947322) (lf 1695889) (lf 1695889)) (node (lf 1499191) (lf 139653010145376) (lf 1499191) (lf 1499191)) (node (lf 16577716439) (lf 1080990361923141704) (lf 16577716439) (lf 16577716439)) (node (lf 16577781943) (lf 104463000387596) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 1117024658043895920) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047604256) (lf 8855392018564662329398) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 105784551419033653416149022) (lf 8412697199984778100822) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 7231979443291280621590) (lf 3227943) (lf 3227943))) (node (node (lf 10805829783) (lf 9150503878454858579992) (lf 10805829783) (lf 10805829783)) (node (lf 1477224663142154308) (lf 1144030862041055290) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 7305703376888051138596) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074084997) (lf 1008889888475185176) (lf 122059079008326) (lf 11074084997)) (node (lf 4228259887) (lf 14362001480) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670284) (lf 1144046255204073536) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507191877809) (lf 7674755336560062316552) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473609) (lf 116557561364552) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841255) (lf 100059853570102) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711868569) (lf 9371900864724097204300) (lf 16711868569) (lf 16711868569)) (node (lf 893021) (lf 7674539170375017906196) (lf 893021) (lf 893021))) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 9150593966940080570422) (lf 15235342531) (lf 15235342531)) (node (lf 9371954918371161194702) (lf 9371954915616207143002) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3440955) (lf 6272613645666841002010) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293657) (lf 8486484142194890063896) (lf 53330676293657) (lf 53330676293657)) (node (lf 129207314768067) (lf 1080989262411497530) (lf 129207314768067) (lf 129207314768067)) (node (lf 1108016365720617126) (lf 828743704423596040) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391851) (lf 12349390886) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 1138760) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 131955086458956) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 1035944469373550664) (lf 14698602707) (lf 14698602707)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059))) (node (node (lf 5570224147) (lf 1008918475777507404) (lf 5570224147) (lf 5570224147)) (node (lf 16711622809) (lf 963870381587300406) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961290) (lf 8855473095452583051340) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227907) (lf 7010555462912068419604) (lf 3227907) (lf 3227907))) (node (node (lf 6789122479188201341064) (lf 1053925882802421784) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125907840311491) (lf 116553870213178) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025113761) (lf 9150621011627589025888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260743) (lf 107762474844186) (lf 3260743) (lf 3260743))) (node (node (lf 3422904355) (lf 8855473066865280729112) (lf 3422904355) (lf 3422904355)) (node (lf 114912724082885) (lf 123151745351744) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857656139946) (lf 6493974564656153624584) (lf 130857656139946) (lf 130857656139946)) (node (lf 3473779) (lf 12349472816) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1400971) (lf 100064618348598) (lf 1400971) (lf 1400971)) (node (lf 3959873587) (lf 128657222615126) (lf 3959873587) (lf 3959873587)) (node (lf 14295916693) (lf 1053962166686400584) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 7010483400919983849484) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981044251920580612) (lf 1144031962157006934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 69823350956079) (lf 1053942375476953142) (lf 69823350956079) (lf 69823350956079)) (node (lf 761947) (lf 8486511196778003169364) (lf 761947) (lf 761947)) (node (lf 3326223) (lf 114359142055956) (lf 3326223) (lf 3326223))) (node (node (lf 1812111373) (lf 918817891968155672) (lf 1812111373) (lf 1812111373)) (node (lf 56630687899719) (lf 128649974579258) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 101164197519368) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 7674701306558673305632) (lf 3424597) (lf 3424597))) (node (node (lf 1368103) (lf 126456051843126) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 1008922871206674496) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324327) (lf 7305658325498614562824) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441021) (lf 936856486981271620) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597587) (lf 83571943882776) (lf 8191291221909447508030) (lf 1597587)) (node (lf 1400875) (lf 14227767360) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 1117015860944044096) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 12349145096) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302663) (lf 9060286528) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 136354743648356) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16577650839) (lf 1117021358502264904) (lf 16577650839) (lf 16577650839)) (node (lf 206716307161204) (lf 5682272796012252938260) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7896026202252887867526) (lf 10201071640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 5033730115) (lf 8486466144289054965814) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862875) (lf 9150593984532266614870) (lf 140202833862875) (lf 140202833862875)) (node (lf 3195179) (lf 7305793441184017317910) (lf 3195179) (lf 3195179))) (node (node (lf 12819095707) (lf 8412670144302153367576) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 1008926169741606970) (lf 58829979623499) (lf 58829979623499)) (node (lf 13208400238163494748198) (lf 6124949611188743929864) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539297) (lf 7231979450987862016036) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221601413) (lf 1080947482513244184) (lf 130855843250256) (lf 13221601413)) (node (lf 7449468971) (lf 15435874376) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898653840) (lf 981896874993221704) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507124760752) (lf 130851011411976) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 9731940489) (lf 125353386082376) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322663) (lf 963870381587251254) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950489) (lf 8265123241897275113548) (lf 16711950489) (lf 16711950489)) (node (lf 14093884496544902529118) (lf 828750302298767380) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094462601) (lf 7527091320773662916632) (lf 101715094462601) (lf 101715094462601)) (node (lf 1613893) (lf 9150611981338590085174) (lf 1613893) (lf 1613893)) (node (lf 9371954918370892693662) (lf 9150612001129799385178) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3277119) (lf 7305631313796454940698) (lf 3277119) (lf 3277119))) (node (node (lf 123705863905425) (lf 8412724187497681911832) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634058123378647646346) (lf 1117019159478976570) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 61030211084331) (lf 828744803935240200) (lf 61030211084331) (lf 61030211084331)) (node (lf 3342701) (lf 7674728331454972461094) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4899151881) (lf 15033171979) (lf 4899151881) (lf 4899151881)) (node (lf 7583703087) (lf 119860995244116) (lf 7583703087) (lf 7583703087)) (node (lf 14698569875) (lf 1144030862041055304) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 6051225687487578062860) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 1008922873824018516) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 1035927976698970166) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 9150639015030982262860) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 891813891221798932) (lf 3449251) (lf 3449251))) (node (node (lf 6107389979) (lf 83567716073496) (lf 6107389979) (lf 6107389979)) (node (lf 125907840311429) (lf 125351036977210) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 9150621013826612281444) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 90170691190816) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 9150666008041444212760) (lf 15235063971) (lf 15235063971)) (node (lf 114362968260804) (lf 136347495497792) (lf 114362968260804) (lf 114362968260804)) (node (lf 7584194667) (lf 7305631303900850290696) (lf 7584194667) (lf 7584194667)) (node (lf 3375481) (lf 7674728336952530599984) (lf 3375481) (lf 3375481)))) (node (node (node (lf 79174300680324) (lf 981884783653765174) (lf 79174300680324) (lf 79174300680324)) (node (lf 12282388643) (lf 123159932829786) (lf 12282388643) (lf 12282388643)) (node (lf 1761367) (lf 1026943867054456904) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 87970325725196) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295441557) (lf 1144034161180262490) (lf 14295441557) (lf 14295441557)) (node (lf 140200551833775) (lf 7822338321638029361206) (lf 140200551833775) (lf 140200551833775)) (node (lf 6241820749) (lf 9150611997831264501844) (lf 6241820749) (lf 6241820749)) (node (lf 3277079) (lf 84672461881366) (lf 3277079) (lf 3277079))) (node (node (lf 6241296397) (lf 1008889885857742872) (lf 6241296397) (lf 6241296397)) (node (lf 118211393151171) (lf 981896874993221690) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876069) (lf 9127813128) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 8191237162221244547104) (lf 3359063) (lf 3359063))) (node (node (lf 56628003266595) (lf 139650191573046) (lf 56628003266595) (lf 56628003266595)) (node (lf 14027448519) (lf 1080980466318344256) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090855) (lf 91268592222216) (lf 132507192090855) (lf 132507192090855)) (node (lf 3359103) (lf 936857586492899398) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p35375 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ca1dcc0790771021603980848413015c10443bb80f20eea1dfc079077d084602b8210841b015c106420b80ae082a107c057041d08ae03b822a845b01dc116422f80ee08ba832c07720c908c603b8230870f01641c3411b80aa046a090c0550241048e02a812280d3014c034408180e60202041c0730105047e02a811e823b015408e416980ea05a20b3c07502cd05b603a816c871301641c4438b80b20e2a1c2c05907094246199909080cb00dc03241cb8072072a825c057209504d60cb8055026a44028bbc579004501fe039807e80cf014c0a48066a2eb00f48b9c073018201fa8b8c55903890e3602c838ca2df14f429f916d88ae13b28b5c6010da145a62878a6e8ecb1d043b2516781a6049c0845165803e0daa8b1c11101d945860ec81f4a0cf01dc8335077807241da8afcb65186e0be4571515d81a210040555117a22e01f28adc7530ebf1fbc3af515980ee091c05543bd80f20ef2886c0cd03850236046910d02150f0603c83c08edb015c12480aa831b0634036876ca2af10042a0476d81aa0a6c89144258eda109237bc6f70119455614882c8a2a711ec09c84ca8ddb1bb404647d38fea1f4c32d515185f22d6a8a7c2d105911f0e1798ac08e7f1f0c39f5105800a023488286d48e4b1e44392514d849a18a28a5c055034a126408e47518fba1d4288bd11701191bbe377808ca293093431c51478ede0c62884c1d92211451627884490a0e136287ac05721e9450e0cf914184960c22112c06f044944fe89a821b84361c743f351358cd644d289ec2f3062144ee40187358fea1cd289cc0c304d1446603980c322311dbe3f187468dbb1b743b746a18d4244de35c87e10fea1fca38ec7cf0e390186049809f00c11a8e335844509e61a8a371c6e30ef543d612490f4887f10fc2a651358ce61a823c3c7f50f0d439e13183108e431bf439047338e66200487347e38fca1f8a37ac6f5011944ce3c1879d100d1dd63fa87748dcf0c443738732a26310bc31f46c38cfa143c361512f84ee0be417247ff90021ffc86f512d9512145453d512b880602aa88ac0bf222943e6049809921f144a602a81a3055a046a893c14f018e070238fc227011a441438f5125806e428238bc7dd0e2d448e026808d221a043a890c8010e65447e053830c80c700d403146eb8fde1baa834c65b0d7241a43e8511d8d86446e35c90690ffd43fe32d90ff0f41446601e807ea22f1bb43f686e8a22b01cc019807e8dbb023436e86f68de31bc404647558fba1d524ebc9d713c217dc4ee5113806e41fa030c03500c1444603c83fd0155443e886808c8de71bcc04646fd8fba1bf2886c6fd0fba1bc2379c6f321320422885c07321f1442612a805705560822883c05300c144163f786ee82d701d40b55103812609a2880c0db02351bfe37f87c30e311be63f786f8a1ff20043e850fb80ee43ea847c079211d43f640187b78fea1eda87dc251045d05be03a80e302dd43e601d807ea1ef024c04a830ca1eb076410450f385a61aa2878c05704aa076410547cd8c661b8637087cca1df19cc3609059a0b21a7a83cc03920f1416e03a816e860f19cc82d4305860e029418250ed814e0c22398c6070d991b963728730a1d7078c0f286688d4711b43bd86a30dc71b8c3f450e989fa06c42a650e78e860c4a872c1150595438e33a869ea1c3057c0c050df8ce6432a85fd0bf0e651b7e3f186df0e8e0c4286ec68106ee122286dc1a7061202a429f50d98f361b8c3a58312a1af077401146e78dce1d0a86ac2631539434e01e81f4a1a319fc36150cf86260a84866c7430e53200439450cb8d561b0a864c4110c7140d62fa83772069431e08382a08fab1f5432d470d8e1a1dde3f28776a18b1a1c36647058dc61c12861c78d0f3a1cea860c7730f0b20043c250bf90021f7a85ec0cd04d142ee36f872d054142e626c865b0f121f943ea50b7891242d63b9877f90021dfa859c6692163007400f857ca15f094411550ad86b60f7a855c3af07bd10fe3f187e50f3110de21b8097087d42a633f82f5053d429e337844308d54296005801f06c9428e0ed822aa143014c033507b866641ea84fc079080a0ccc1e0509d812e029c0e1414580b20e1c34a838480c7014c063814500c5426e3ab90998f861bfa84bc09d0146008a84ac66d0b12424e35c87a50fca1fda0eec1dd03be19a2848c059080a0e12847c40707814236343868b0a6d422e31c8641049a422620780aaa10f03842305085833614e20e5c0c700a6054403141c58396024c0e25083880210f2840c0a5038d019602980c900c941fe0298064a0fb0334138507b80f210141dc507580f20cb483a453b80b20cac1c345378a76029c29b507980a6032c032507780a6032c031507587ae0ff41dc507387fe0e12838c6b906221fcc3fa8744a0df07cc0f88022a0db13d4357839f0bc641ae26b86b90f0a41a640087f0a0cf094c117506583c208aa831c66b0d421614830c7e10f471fd43d1505f8d5e13d41cf84dca0bb13c426c505b8d421b0482cc7df20af20043ff50558cd619dc351416981d605a2829c6630cbe16d42d7825704111a9633586a4a0a319ac33c86a2a09f114c22a8022a09b1ac413b82ed05c5412e0f0824f0421412627886af0a0e112426b50478bce13ec1e9504583fa086a34fc66b0d3d410e20c841f1995) (ReplayFast.packedGroup 6 0xf241e28e4aa26f19ac89b9050a55318cc953c6e10fcd4a9620686ca8b43125419b86cb0b420e1a393c7c50e4d4a8e12a8302a5431e6c3f8529f84aa082294ec24b06054a6e074905aa53306641815297812a0c0a046c04d01194a560228022a527149418252918aea4a3e34b8668a51b06740718122a5171254939c40b07153a9620292729d473a9424a8ea2a21f0614887810ca513067c12883028f3313e43cc854a84e712b41b2426b84e6025413552878876156a942c55f0b094a0e221846ca5031e6c403527f8eee201293ec68d0d5149ee33986a2a4f3115c27452778be21b0293ac253214549ce199838686db1e743dc436386c6003c1b652718fae1b8431a526f818a0202936c32d06c949ae146858ea4d31dec3f852178bc2485a933c7750f46160c32a846aa4cb110c3ba850108d5498e228847ca4c30bcc173525f88a249761ad847ca4b71a6425552598d320b222e6c7d70f6a1732197c6630b1e1634022832f06c9495e13c8294a4ab0d6c2c9525381ba059a928c7770e6d493e2b685d4a49b0ebc273524b8ae2008a924c77708d9491e3f0869e8f331e5c3cc87750fc611b4326869ea48b06dc2a852438ae215bc011522189fa4882920c45109cd48fe32f84e68b9701c403785df0b9548f60cf8166a42713cc909523b8c1e02aa91cc76f062548de20892358356156a919c2590c4548be91784eaa4630cfc1ef522f8cbe1b3c916c19f23dd48ae8908708a4531ae4324869ea44f15b42c752258ed21e2a90bc07100de485a911c7e30f714886036806b243f06d40c1521da24e486e3c487e30d3d486620084350155485e2b085cca42b10243115213888a1372908c6910da5483e03980c10155483619583848f7b16743d887bca4170ef41e0832d07cd445e06791168dd71bac3a952098ae61752019c0330101481e12686370806188a902c01120b5480e0ce80e302cd48062708168a3ff15cc31251fd81d2059a8fdc0c923f300e483f4109831e0a6c08451f788ae146c27351f58932048a8f9c0dd23e306540b3402d816600b41e7807ca3df059c0b580eb09cd47b60648068a3d7034413851e98c6e10f28bbc57b22ed479e12691de8b4f16842d38668a3cb15f433451e3819a07028f0c0a50381477e31b8270a3bb1a4c36551db819a07040528268a3b30cdc19a8668a3af1fe41b251d587fe0e1a8e9c7af0f12135a8e8c60d0d95473e22284d6a39b029488151cb819209a28e4c0c32215471e02a81a30155471634885250d9d470e8668310a383185c36551bf819205228dec00700fd46ee0059106a37315b42c651b78c0217620a4c035029146d61268268a367092c85e51b1847e1bc28d7c0a9087146b60d38302a2bb092c0d3915ca113069c84451ab8c4e18948d4c5730bb5469e18e8378a34b180c05551a3849609a28d0c7f906d10b06160919f857219a2844c259211146762b685daa33715cc2da519988160e12033c03500cd465e01a90a0a32b002c850519382aa42828c8c2850cd1463e085918da1321b628c5d1210fb1462601e873ea30f0cac24a8384a30b0cac1b2518380420d9a8c0c1dd03e910963768424a2ff1cf432d41498292441a88ed11d060545f63648304a2f7140c3fe42e185c241a229dc40d0a7545e601b9106a2cf1b24184512f860a0c0c348911d84b21b2a1bdc31d06f5445e2ab81c6a1df1a4436550d18e9a1ae282ec5e50ecd411e3c284d6900303141ee80808ffb1ae43fdc74d06251fe6198832f0cd11fde34885250d951fd601a91068fe71fc43cd854a8fdf033c21c42cd859a04723b5c76b0fe11cfe062807e859b1a6416342c5858a198416647238182070217ec7230e7e0bf23f6c06b222d1f96355911c831b09040c643078d560c1a3eec18522cd1f6e358912e8fab1aac87747cf8d5643422e5c6ad0b95173635685cc8b931ab42e445c78d5a171a26dc6af09b5135e35784d68b0f19b42c3407d80d601f2113c06f044d0dee028837a874701c41d1437980a20de21bec05106f908060278200821f0134087410b809a042a086c04d021904260268108874301c41d047c78836411a237c66f08dd11ce337847288e319bc238446d8cde11b235fc6ab0d7d0b8e35882e289bb1abc26e44d98d5e13623ddc6af20b90ba635882e885cf1ac417342e58d620b92235c66f08d51b0635586c08b1319b42c445838cda160a2c2c66d0b091ebe3f287d48f4b1f943d747818fca1e02396c7e50e591c0e3f287028f3b1f943d247678fea1f6a3a7c7f50ecd1c2e3fa870a8daf1f7436b46ed8fda1bb23a6c74f0e991cf63a7873c8e231d3c38847078e9e1c1a3cdc79d0f351e363ce878c8f071e743c1477b8f3a1dea3b5c79d0ed51d763ce875c8e1f1e7438747b58f9e1eea3d8c7cf0f611da63e787688eb71f3c3ad47a78f9e1e9a3b8c8010ee11eae40087b48e8320043d546db8e821b6a226c74108991f163a087c68f271d043c947918f221f1236ac7ef0da91ae63fe86b88fe31fec35c47db8fe61ae23ecc7f10d711f5e3fc86b88fa31fdc35c465b8fb6196a3dfc7d90cb51ef63eb865a8ee31f4432d45eb8f7a17aa36dc7bf0bd511363b8844c800b1b6c00246d98db2001236bc6d700091b5636a8004a28b02fc0199106a24f1abc8a246c38d561b0a880c199224d42be03b90aea14701dc851507380b2)) (q (ReplayFast.packedGroup 6 0x1640298e17042a3e6a84fc4f9088643742a5877f0f2935a600682089a8b43341894d41893a050408e4761807242823a8c7510ec1335e2068386978715cc2ee4bbd9ed2085c7b24b49865a0ee248ac6930d991e4687582088ec70e8c2fd87910ec5244e0c580d5021d243622c8899867619a244bc23b040121a60db8739a4721a9215cc6750cf21934335930f238a1fdc29282eb04b20ae42568bbd1132225c5658b651726186c308830101562f0c5bc8869170a10c42ad81ab037e2564280873890d3193432484ff0bc6433a39cc0f3062611b43bb874685734c3c8e287f704b219d4489890d0cf221a45a48301121635a430b80ab0572350439c82eb0a4a193c32686490cd6057c17287370e761cf43bb878d0d7213741ce84ad1a0a427c8cf8cd692274c3c8e286790cea1fdc4348b4906020ae439c82eb0c9e1934324866b0c3618446a2815f05ca1cdc39d873d0eee1e3435c84dd073a47143fb82591226245405585250c9a12b4685909f19ba467e218855b241e0f8a84fc3cb08d521a633c89fb261e1fdc33a88690c362a92434c86b0ce24c3c8e285250fee096415c85bb0602188c84f866b0e7217b44348a872626295a434d19f086221a4055519f8ab60f8c434920ea13f0f0484f857508b2467c25542b9a61e47143fb825905d61494327927902b2067c17287350e8a0c0c15c855b03560c4c5164b49968618445a44739a61e471417585250cea19e4327864b0d6e12b467884cd24f2056417287390e6a1ed43a28a2d26160ae491a831285734c3c3388e6308ae149493c87f723ee10248e2819f04b20ae425592f900b20ccc30880ab08620eea15cd30f0fee10248e282590ce20ae48e38431263319a498bc4090b9e0cec1dd4cf189ee140467852db8c9e192c27484e702b20e7417292db0b8d4c562b9864f0c9a48242eb839d043e135c86182e2a6271924325839f0bc64c463eb87b50b8d4c3e33b8a788f171ed43c5530d82b20b92985c7f70bda2d0c594861123ee2d241ce85c6a613015c105801901554c1e3f087a30b0542e627b86af04ee057c85c53058c0e4c0e34786caa603113c97fc6990cd14bde2f492f6a5fb0d2c97dc5610b054be622b84e71d4a12aa97bc3490b0549d62b6919d24ea1752936c3af07c91da62c7858d008a49b21eac7d70ed20f5297ac4f10a16135a3b5c4fb0ed61f1a979c5ef0aca171a8b2c00b22c94bc617a8312a5df00fc04251a980f201dc8d447cb8f3a1f2a976c1fd1f6d4bae2ae9062a5d319ac27e86a0a5cf14040799282a5cb0bac398c68f0e614b8e20c86309e47157c33690689cb73c8c72d83c51cad3c8e1e483cd1e454b8634486a8a19f0d1c73350c7a542153285ac6630b1d235603c8077233a01cc00d800911a91efe3df8eaf8ef611aa723c5ed0d81391675f8eaf02e6391a46ac36907c9219e03c80770bd2178c430919d10cd229628184f711a904de72288a505be04da720ceb902e63902183c66b05f20c1a09bc07300ea04dc4524efd80f201cc21783e29d7b19ac3504e738ac21612731c07900ea147c2754e4580ee398c722817302ee3af2722ce6300e601dc72281711ce53a7e1cf84d69cab1114236487f80f201d443f49198d0a431a47ec5010d0a041c079848b216a11b243fc45109d904de971829b1d3e3bf40bc8e54826b4b8443f8135002e026408d812301360c0c9728137096e09dc03c807512321cf4172815f22da23f248cc0751012246447e815f1e91246603c807508ae433c27789190a0a1f3a972c0170132046c09184b7110d04de09d813711494b8643f8135002e026408d8123096e4b82971c07300ea3cd475581791cc14b8644382ed11554b7e3eb86e10c614b6e3da87388f9b1f343eb4f378fae3ab63d385829cc701cc03b80751cc63cdc0bc8eaca237446c36050cf80f201d422b852b09dd3b0603c8077236d39de43385df10d522960398075111721d4445487f826a026400b811b10fe050c09e813925b521fe00b80990236048c09c924910fd21d643a8ec102ee39da43fc13510fe19e413b8105013602640398303114a0bb486782a110ea0b9485dc7350e553cee85d88049117222c79d52dda5ae0a8296dc15f00e601d479c8e6502f23aba96cc2a10d3e4b5e37287eaa317057c8c582e4a5ab10f41f152d38a161362924c07900ea45b2867c67904ee0bb486748938dc611b209ac893026939b60bc81711cd93ac692487d09ccf49a42354e498cd61a7c3f0889d8f461d9c32885849127005c04c81430235222e75881791ccd21d60b881731c9104d64458875002e026408d812301360c0c449888b10ea026400b812301360c0c047807300ea04d40e391c5113a0bd47a48e8902ee3b6a449c07325a64b541768892a5ab3a240b98f6a91274b4c03982f5113a471444981b51cea05dc09c8ebea5a701d479c8f49036a0bb417a8893238a2272968c24f03c2082a967c24925914b363ec912105c54b2e0f381e90cd11bd603782330de94b260ec820aa58f0fd4191859906f94b1606a808ca58702c405c8d9ca58319ec36052bf819a4af60cc80aaa57703340cd80aaa57310341c552b7848e428a95ac01f2522413c08152b3818e45e2958c5e525091ffe3ff87dea55f418434f44a788b2129c19b8668a55b01148d048d9a55622b41a588d8a5570d341a388be9c97) (q (ReplayFast.packedGroup 6 0x20e42658911889e4972485c695233d152641f890b107615242f68607108a19cc35f490b8cea157c2cf82150b0d152602c80570d2a16e42ae85730b06178441e4421875e1752209c815072a17f42098421083e153c0a68841107e1a943f087df0fd21dd482b879b0a9223ee27e854c8a93202c077847f08220284048805900ae0154024854908e620b423d90251e3e3ef4479901321be211436482690c7d23ce14d8241221d239e2718910902b01642fe80531c69204e35287e9101f1e6c87445fd8a9e107c40789170d4a1f843ba838f0726104c210809f0122014c8ff8e1f115238c49028dbb01a6204c2fe8f91024e477a2fec05300ae0e4c6ff88a9102a028c04f8059024a12c40a988f30a7e228c1bb8185121617f434785b704823cba409c38f0826105c20f854f09961304473812508fe13e42358db3088a23ea407c3930826105c21084110a9e028c04f805700a647fc70f88a91bfe204c23f880f099604946d9853d0c7224443648dd1031a38a2407c54f23fe204c029839309620e3c71888a9240a36ec069847f00ae37fc20880a3013e18e444188a3030a049c4078db3048214f4797c6c91c5136ce1c980530a9e0e3c71892051b7622a48ff809f012236cc79788a2a40b053423d84ca9b67061426680d302e2042c6e886fb09c61d7c6d98e389027014c02b83931bfe22a420880a3013e14fc26484c1024a05340a98dbb1146034c0c2915b102638a436486389027012414d82410de6203c1bb8812a2b71a3c99545fd8d76014c02b8dff00921bcc37b829b0f8a38a42fe86c91c7d3cbe0a981c89e23456c1d04e1985e6437a6dac28f08f936ce19183a09b2f062c9624911813e4812413c29b0de5208e40f8db51b2e05cc6d9481f903e36740bb8dc8903f05e40b88d9a901b014c0358071101a36941ed8e18901f023440784b11015206e7fa8e168a9f153c04f809100aa206c09281c9103e12bc7978823104e22f499988b31f0a13e43cb87950eea415c91a931f122214ac45d8f111ca94c7e46593230f9d48d60929333013e02448efc1c91145209e04f8091024a072441388a31152049c75088769e4f014c70f487780a636ea411c09f012204940e4887910ee209c451481f9036207c4118f27020e48d2820d30b23bd3e1627c854c9e4f207c45c4823903e027c048881b024a072499980551e09207e04f8091103604940e4854f0146016402b805523fe207c29f882711464cb4454810710ee208c2da85b70cca1b2416748a980aa014c6e3482780b201541c98f2702563e12411c827013e024409281c900be228c0db932d10462402451c0531bc9208e02c80531045209e02c8053114622a402f882386ee38d240dc81b05ae410240dd31f0a9e209c8ff881f013e024441b81c91f224cac41180571e5e206c0da8f64a63f153c41391ff0822028c050809f012214fc25b93211f21410682088278146028404f931f2616477c18588cb10f2227c41382f5096e14fc7f8531f85ae209a91acf2f10f13fd61c983951fe947fe02c80531f6240da820c54f00a61aa440f931f1f630e4c71e4f91906e107c41f4f2f8d1a0b4c91a4ebf80b2015c0298df71b733e4410c8fb0903f028c04f868b103d206e993881a91e316d48ff85b6903f1a1c29f454f8146027c02a80530a9e207c09288f10a7e12bc4418db91d42371475f8db700aa014c780c1271b7d3afe02a8dc500a63762750c011000e040a6e2cdc5025604b47504dc59d7e04a47804db9903e049444180551b7237140968f1182523c126e2c81f024a220c1478db91d9201549984db9851e014c6dd8125110636e4050809104d24c926dcc05500a6049c6e348f1903e36e4092888312220a3c4784db9903e049402a88831b723c440958f709b73014c70e4911922204ac7c548f180aa014c6e288f11bc5244602a8f2e91e3049c6dc4883813e02440e4487b9f9640dc2cc9040903f207c16b84b7097a153c8ef92e111e221ec44148f18a9e4b848ef809f014612dc29f84bd01424c7c1858ff112224c8c341837711e14c8e46582f5113d244645482f5122123c604f80a30a7e015c47b88ef11e2237427c854b0f2a415c35f85991f954c7e02c9000903f153c40f91df103620dc2a788450146028404f882306160bd47f887cf0a7e201c257879b264620b28efc0a1013e015c02a83090589207e146854f0d4e4c7c99a882304b6211402c805723be16dc41d867b103e4ce4865533b85ea1f3c99cc311266f1d344045335906e027c04881c9104606d499248818426384240fc2f3103d21de44081b710ed4cce45e8827036e227a998c12b025a3a9a997c29b1ef54cb647781b711454cae02c80570c0e16da2a7d09f0a9d4ca68cf8368a64f07f441d454f8a9e4c9c0d781b5106d4c9e45381b11045153e04f80910392028c0298f89087a4c9c2a7889f2652208a993d32b106d153e7c4854f0f3e1d34993532b80a622f4994c05f1bc94c9e02b80531bca3d949928217062e18dc17590c4a3bf028404891dea64b015c0298bbd977a3792991c4f90a954c861348640a63f015c0298e3b1f924c7610a8fa8a637017c6ec53139076209c1bb8830a61f085c10a8f94a6171a1c354523580ae015413c82caa13f1a1c43ec2d70d5121ee43c888110fa427c43d51c7842a38ea8cfc05900ae433e2b585b49f37) (ReplayFast.packedGroup 6 0x21de04f80910381205602980591c2e054c14ec00100a601646ef805900a605e414e480d8b1a1d56331847c83ab0d6c0564001800207543aa475f889e11f23aac0011e4d1d4e02c80531bba37841c78dde8dbb38c41c78e3a8bfb0e3c6fd45c39b5a0e3c6d343dd9c160e3c707429d882636a20eac053051e36ea000c05900ae00040ea88e31f690756000805903aa3b7c1498f9a83ab01641478ef0815b15ac2c640018002016473d800107220a3c77740038a2e1e4c380400183aa028c0488055002a001c001800106ca11ec05683931d4e3bdc242843904e612ec2ac883102563b22056c053002a001c1b2847b1b75000600085c3015909be02b80531bf602ec6ea40ad8142024402b85fd015a21dc77b8ed1085e085c1378ed8815b000c0ea8055015a121475340ad8bfa0754001887707860fdc051809100ae015477b8ed11d4e0f5c1ee843d03223bd47298323015a4b1c14e40ad815a01c402b8ed10142012400987530eaa1d7c37883a3047616ec1168ed28bfb000c02983931b75109e36e84268b6f17d42cd437d80b20154331865d0955000e00085c30b6d000640a8f2703aa0fdc0018015000e20341b283dd0a0a028c048805700aa3b8c7898fb71d22064424280ad06fa10f400082171fad000602b8fb700aa3c4c00a800706ca0f5c80380490c6e40447508243258e0494000437d802a001c1b283d7067e3a842fe84b5097e13ac46e88f511da0df4352480d88f63b8a001c05900a6000c23d8db71dbe0e4c7704003a016075446f80530a0a0e4c6db89091bb202ec2a3855b00a624246ec80551b7e12140c88015000e0d941e1880d1af235dc02b8df107ee01244778ea10bfa049425b8dcd11e6241406a800302161f5428cc7010f26146246fc05911be3ffa484c1471215237e029805911be385a471c28f1d9d220e050809f06051ffe12d82171d7d16f610f904c864b1ffc89a41d583aa0c9402985bd1106154c1478e1c91070c942de888311c60e3c484814d1e4d2426029828f12163852471c3250b7a014c48448d99c6e0f346d648cf91b2233c1a488e2921f13cc72a48838b7a014c02c890f1c2d16f60ea832500b2015c2de833f072a0e444418e6b1f8608541488fa4910701642a9828f200116f60ea83250b7a154c441814d2016237e02c88a78726400a441c1d5064a16f42a98059121e242c7fa8ff68b7b16f44418393114e237c485c47b1d41237e0a681471ee1229e81585591efd220e02c90252002170e23d88a68b7b016400880070b8640942de90008b870e4c2e1888308f640ba441c8831ff2229e0a68ea091070054003836507ba3a840a685fd1e9e05cc74745c38022001c81590090b7b11ec0a6810283ab0c942de80550a9e241445385c312020ddc33a88ef0d3e1f843ba890b0722075446f84cb106e220c74d48df8962237c28084729217242c19245c3914e170c192490f851e0c922e1c5c31217014c1478e1e8b87153c02c8015000e0e4c2e18e7b08f61304485836883ab05340ea48a7864a229c2a784cb029a2052453c8a7064a16f407f81d4914f0c942de805900a6385c0a6883700b2014c7518ddf035e229a1bec4f30fc21dd423943279d6a3b140b98e4c864b16dc2de80a30122015c43b839307223bdc7778ed11df2154c21e843907860f5c77a8f031202166414ecf0f1df5075602f883683a707540e987708007166412186f10eaa0df40018327064a448c14e82990eaf1a7c3b887de8b7b150c2de890f10ed00063ab875521321bc4000810a921f150c14785bd121e014c1498de69e7f15842f085849e231a94420490f8b7a028c048805700a6243c21e8f110c6e2202797c56b0b1d3c467888f1f814202441344f11921e028c048863b087922064408dfe921f014c0e18909851e386a472c56b0b2520ae271905a8f33157c2c145bd90560a3c2de45c380ae01642d9854f0146024490285c307223f04816843d0c6e085c7f045c380ae01642d980a3012240cc7e3843d0c6e085c7f245bd8386153c051809100ae16dc1c88ef71da23be4777843d08720f5c31583c31dea0fc41918f031e223bec12185990ec6243c2de85c30f321a9447287e106b61e8c2c189089e23015c7688f0f8c6e085c76c4f0386460fc4051809f0b2e456c29f853d08fe1334788837c8b6f016477845b38b6e19742d94ea382a6220a415c82b1dc53a6e23d8f0f02563db273dcffb0722400a735cfff1b670e447fb482b80ae3edc10a82931f3917f604f92528387070c2fe881580b2400a0e1c5fd051e01640e18ef0882702448de41c38bfa2054209815300b2070c7c1817910563a6a48bc4e720b520ae02b80591f8a028410b91391fc5070e0e185fd0826054c20880a3013e14e4415809f0122016400880070102059c2a4482b8122001c03f805907c6138c2a4c5491e7e05dc73d454982f205c473544138386153c26441c3902a0e542fe854f00b2015420981250386220c9028f1f02563df20e1c413024a20542fe809f0122015441581c30a9120ae096812b1d45152602c80551e0604a47624413902a0e542fe805900ae0054003801308261524258882b06d23ef410a81f51f4520ae415839500b2409a415c05900ae47fc7e38497091e08547d3858b232115261ca85fd082e107c2a7884110561a943f087e70fbe1e8c3d890570a92)))) (q (q (ReplayFast.packedGroup 6 0x70c35384b309724ca498941c38002049c0088837030a0cfc069829d002a001c420808906d2131c416847f02161c043c9823503861a7c1fb85170fc213cc2228e8e846b19c433a919f1075070e0088001024e210404484c708fe20b400a800706d2202c0c28013067e034c14e869f0fc21f9c3ef87750eb6415c0dd884521961afc1fc8245011a02d41cd41bb80b201543488525233e12ac97c8441106a13cc23540898112004c008829d00b2015c2568ddf06b64c4c2428487107216cc2f6869f0fce1f7c37090570d7e21148ad883f0bca18c2044c011053a016402b8015000e0d941b382730972377c9898841090a121c2d9919f0bda1a3c4228071a0b21afa009c0111af20a740008015000e004c0938815106e01c41b38273262615ac93540718002004c0938011102a202c14e839300ae014c1e18dff00e202060938235038501c614e8053072600040bc8db1014244e4708402984263752009c29d00220e4c04f80910382228a008c29d000235e475f8013005202041f5841102a6015c029808904de37546fc881500e2004478f8dee8023014c02b81531baa061409280d3002206ec04682371be605c491e8dca8377014c02b81531baa0494050809f090a37f40dd8237047237cc8b38e0083770614069805700a6012438986f303760a5c18788831be502260098015000e022425d836500020a746bc8ebf00520204208841307c5070e05d818507d6034c0248713054a109a044c29d000235e475f8013005202041f58153024a034c024808908fe12dc4518185017620540858811120a1bf4479808d0e2a08d40dd80a38dbe1a92044c0891af2054c75f88a28113000414e8d791d7e004c01480810146027c40a88ef06ee121424389010112106448191ff22b614fa044c29d000235e475f80130052020440a854f120a1a7c3f5874d0fc21cd440880bb030a0fac09280d30092070c1ee84270e260224152c2630375070e000829d1af23afc009802901022054408812501a6012412d8089047609040b882e71121022605d818507d61c4c37981bb05360c42040c08102a6014c0bc8de4810f4a842a840818102014c4848db08103054c0298de101023c7c7074081830a014c71b83f100e2015c6fd812501a6012405c82350de60a5c14d88831c4900a60098ebf1af2054c00080a30122014c00a8007010e00a41b283bb097612c40e18089010236b20e1c29d054a235c469848503850a9602c8057082e1064477890306ee2404045c5ff0b6502260bc8de080533c7c00983db1d7e014c014806b1b6100a600983db0786021c75f8d7902a60a740008053011237846eb8d9d07d602f401481910316378c4738dc8805300a402980571baa08d402487ec8113004c1ed80871d7e35e40a981250002034c14e809f00ae014c00887ff1b5a367c6d183eb046a36842428daf1056207a043c3d71da5004e75f8d7902a6000414e8f1f06e61d4c45180130146024421c83d900a605e46d84013824a054c00988a3010e034c2a984bb0116022402983d9054a0fdc0bc8dae854b014c15281791b450a96069805700a605e46cf85c31b5d0226003926f0111022e0c2805700a637d47058e2f046a02e424283f701190226051801507760ee446786ef0ada220c27282af054a19a2043c0d300a60124413831d11be022c04480870e26373c6f58d9b1bc937ae0298e109b9f014c7144d9b8146027c048805300220c3c0dd854302f205c40b3843907b2366a413c0d30146024402b8053009237d46ee8e0b1c4208d40c280b9061e1c4c0dd854302f2395421c4753853a3afc0098f1f1af2054c092800101a6015c02980490ea6373c1f8832311be37d46ee8e0b1c4208d40c280b9104d237e069805700a6012446f8dd51bae376c11a818f05361bcc20992c291bf034c02b80530092061446f8e091bde0a6c12086f3015e104c6d148df805e015c0298dff01720614024823511be1bc26e7c0531c711d4e3a98d789b43061405c808c8ea70b4444146ef80a6207a2e1c191090a02e411a808c87bb015c0298e11046a37fa009c06b00de02840298013082608ac6d043739d7e0a74029837300d6170a1b9c29d1d7e17f40298f1f07ba08d46bc81530ea602e40c281250002034c02483731b9e014c0248e2d063a00bc36a81cf051a37aa1b9c6fb06e61bba6e7c29d1d7e17f40298f1f07ba35e40a98753024a00040698011071e2054701830f1c4205c491e8dce9c0708d405c818500a6012400981bb0e2a1c4c37e806f0212380c8578e208b87104c2e147138e2a1c4c37e86ed06e70dcc08545fd80ae014c2fe8df49d7f3afc6bc815300ae3d9478f8ebf1af2054c10b8f689da7028c0488015000e10e425d83649d7f000475f8413042e05e478f8e869d9f05e474c4ebf8826000402b8eb582f23a02750c29d0726015c7e4821707263c7c7f34e9b9e3e085c7ef4e8f8eea11aa735c4610cd139561ec8da69c9b0c642a88e178f361d2a6efc4ad097620c26dfc4bb038135e60298d791c3d36a603d83e49af3015c7db82171e3e3f5a6bbc4851061242e0c8848502150a7602c829d20052426003880091eb156475148e3a04e0e5481948158a8620523ffc17900010a7614e828d1e3e1ffa46fc6fd01a61f740fc86d68fff1ffc02c8ebf11bb08547cb48158a8e070a14ec815053a) (ReplayFast.packedGroup 6 0x3c9e3bd84729e230cec2be4f0f82b249e2783c3fd081218fa781c3fd077517362f185cc9dc349a42394ed3869a429a767c333080a0eea75fc4090c511fee3fd88089d4711143ab48bd800222f2750c6ad0ac217842c2d0930b093a6e12c863e9d1f1ab42b085e12621395e34886689cab1a242dc4e37836a06bc4df4e2f8d2a16e2707c51509ad382e33e85150fc9021e35580869c130f041fe83e69c0706c40434d178a1e345a700c1af1be937f60da8dfb85da23ca6fcc1b51beb0bd44794df38cee1a826f7c19f061137ae70b83189bc717946de4de184b60c626efd1470d3d377633f82f50d811d5e35685650cea1d5a6eac77b0f51373e19d832d0b191bee33a86fb106123be47788049b9717d43ea416f833a05ba6e4c0cf087936f63b38db98fc21a92486c90d0781367e2b58d9e9b5f1dec2384dad8abe179479b45cd8aca17326d1c2130b3936766ce8d0a9b3f1a242d74d9d8bea340a6cdc5f10bee325a682c5f10bee34126ccc44525e912262358489071e152a6bcc45b0cd135de2229213218211aa6b0c45b022e496a66ec0bd084933462f08c18999f1e143ca46a381e61a8a5d5d0d10629266e2f78d088c5f1e6c3a685510c5e0c62484c6c325023e12482c34b214d240e3bd87e92269104e2098c9c9203028401148fd8be21f5247ac1b511e748e482848ef8fc644d2473c5f52581237e0ca80aa8b9b1ab42e648dd836a021a46bc6ab0ece1f8489a48d38bbe3592467c67320c522ce0d8896a91530004459483f8cda20fa451c1b50301225e052816691231a1c3674883836a30d2422c195038d21065d585f7176520fe35685e10ac217323b1cd710bca358a1fac3f50ec5168624d85a0907b06948fa45b78cf616da246c6770919119e20884669077178497e483984964afa41bc44311f91c4e0f18712846b068411a4835818603da418c5df25e520b617a87ce9057066c88b47dd809a1f72413c2512145207e0d09200902b093c8324811877a0eec228832d08f9202e207825301551ffe20591868f97106c2a546e38dc641523c9c1d904111d7e33e86be8ea709241074715849244e2389c2a704191c060ec820c8df7488c34f46f98c6a1bbe95386a48dbf199c16546dd818a020a36cc1d1112d1b5629592788c43401c80885c51f99187e30f86210bce179466746218c3e35842f48cdc8c3f177c2f185e119a11236221848c8bfb1a0433b867d1add170e27b899a8a2f1a6434b838888cf0e4c47144278826326c2f78ca0882717d42f88c9487f31a5c2b585ae84e3032413840bf8f9618ca019c0bf00650f760ed81f486fb114427443738342494a059c0b307de1fb218ec4f721c10c3e2bb802280e319cc03842a5865641ca14ec04503e909ce6dc821711b909be0638068846f0c248ee8302846b101c271853c8387038c89441bb8af20eb42ea41098c3e02a431040f7807e01fa024c0692142025c0078384802717a42c140118cea157c983869e800335e40008ea300aa014c00880131b7a014c00880550ffe104c6cc401380aa015c7848215051a3c1a000c011053a000400980490ab20154782839100aa05e407b84131cad03de02a89091cb9012602a80530022104c6cc805500a6004400985590ffe36f2009c0111d4222a2008c29d00220e441c980130092015c74d8fbe809335e447a800100220a741c880131f02104c7674011802600046bc829d0022049c0244081851a164a024c0530dba10440dd40118026004414e80010092020408484cb0a9e03dc282837c821303bc3af40f780a612bc416858d10720d2c718408183861322024c01300220a740298049108212cc36e88310aa6121471e40498a8600444058013053a0004077805900ae014c34e804910624c4c2638485090e11f434f865f0cc61f9c3ef85b90dc2415c2f686bf108a181c308883f107a177c318863308220e3c20c85fd1c5e02042aa8ddc80930044009800101a60a74256882d0d4a1f843ba8049071e0fac044847f0a86014c41a851b1c5e0644001890a8093004400986a50fce1d6c3ef8001095a20b4335880b01a60a7402b805300920e6c18e802f08ce0d2c41c8235108a19cc0848dfb0aa603da084c6ab20ae074c36c9099121604248654235802212b4416834b1072004c29280f786fa08dc2c9408989e611142354013802635e400080f7011204a40ddc0531c7623d46f2408980220a7404481bb097212bc0e1cd770a9d06ee6bc80890d4e03dc009833f00220a7402c8055002a001c1b4882d233e4c4c25988370a9e13e428284ab088211ac3ba87970aa10226008880b01ee004c19f800101a635e414e8015000e2104335808906d20d9426384cb105a08d434f87e10fce1f7c3ba875b0376211435581c3233e20ec1b883750736009c1378191031e0c92137c54308fe015c024810b0df61c043c986d504de23d41eb85531eca3e2c7c381d309a2145a137c05900ae01547e48f8903a6155422084aa83870054003808906d2197413740898022210407b8013011220dc78887e90f3613f42a840f780260cfc008800101a6049c0c281c30a8609cc26484cb1e2211fc23187e702161d6c37d86f90736009c07b42738386150c000812700220a7400a80070a9e14142428831095e0df41b4826f8b1e08de1468d788387000409380111af20a7400a8007106e)) (q (ReplayFast.packedGroup 6 0x26f428389b09c0f3ebc9878e0695ab2d5c17c8ad4a83f0bd41798acca83b2c6c5cb904d1805506e08c925aa8331cb440240df81be038433453f58ce64fd2a0bc199061150565a782ed1795362e6c59270a827179c75e541188ba0eea1d2c3e324160e94847540f85ea1f52a06c34b2125502e22284f32735502634a85b0a80f2f4c568810712bd50162b092f69a5319cc33b8d2890ab000442a4f9586560e227c7c5610b8d379e6f38f8f042e3e52a01c4bb05b150069ad869e8617092c18553ff85ea0c429fec445088630129fdc66d1bc54fe619f8010a7db0d349f653f78a4a4c129cdd39b0fb144ce33e91330d7d4fd633e867f16414fce99b86c08ff70bd43fd8ddca7e3025c2a053efa7de13cc27a8cb4a7df33cc27f8cc4a7db0d2c62553eb869a0d2c61f53e9888a112467453e7886210a405553e58cd637ca9a4c6ad09ea4d229f1c6950cd20c3e2ba830ea58f4b1c01153e186aa11f29efc44f08fa4f76022836727b700840fa53d98cfa041c4169133a266122a7e2c7751f8923be47786c2a6fb14149be4e738bc239ca9ebc04523014f561ce84d6a7a7049416c53d18bc22ab29e7c607260a18ec8ae8638a6e74dcc3d050618bc2299a739c69f20c239ca912c34d069631223c0c4490f0141661a690588f031e0426c5059869631021e9d22507a5411e82387a09a6f0bd42f89058817f178413180bf1ce533ee69b8cfaa77b22449de8538a79b1e7495853cb869a4d8267ac6850f5d13c627c84f119e90b5616a86a8a7931a348794a9b9536177c2f08a9ca2d3142c8b453c78a16143c4d350938d5a424c97d53c589f213c462853afa75e18d29e1c6af0d5a2a129e0c5650d0617bc9dfc1fd0b394ef6862840f11211e063c0848aa777101c29c53b9881222641e0478ba4261e2c2e34f9b804211823aec7a90eba0e6a7cbcf971f354ede8ec838c9d4319b475051bd869a46f29dac41907a54ece12b8790a763025c29f53af8dc21d2290ec67724394eb60538438a75717b42828fe4a753116483753a784c61be29d2c0e7023d4e8e34786cca743098c50d539f88b2395a953d2a70c693f163cb88031f894e7622c8668a7371e1426c53738f0a4dca9ccc6a90d16130a3c4c7890eee02227e2c67d0a1e3f129cbc505272b0bac4485393873e417c26d86550a0a171c2f68fe4a7230cfc044538f8be237729c6c67b18cd4e2e1318632a7130cfc73353878ece200c35f53858d561ab46b95383880e0eea9c0c347214d4dfe22b9328a6fb17b4365537b8fbe1a7a9a6c1db2699443e28286ce9957443c6555379868e02229bbca490bc6299a9bac4450f754dce222905e99d7003401083648947128c3344cab995613ec2788ca8995732ac27a8ceaa6e31934733528f8ad64a3a9b7cc3b09f6314a6a4c6ad1a914b4e22292d2a6db2a442f18a4ea6d7299c2ef8a68a6d319e433a8b14a6cf15942ce53659a6a111467c5363880e14fa96ac07300f2023c04e92d4a6c3110c7334d7789e635da9afc3850b654d7621983e2a6b719cc33c8675168d4d6620384091fc94d5e2278e56a6ab025c29c53538ae207aa9a8c9ad073e26329a7c6af0d5a351a914c7eb2451382670483e4a69b091c116534b815214e29a4c7d90f0a417a9a3c32d07754d1655785e314b54d0e55785df15654c4698885e30bbe295a9a0ca870bbe2a1299fcaad0bbe2ac299ecaad0bc6296299ac5df13f54cce99c86c08ebf14543af532da55244d2995c5f50c614ca62da85b1264f10341c253259bba0bd499c5035883240d2707c4491c1d352635586af1a914c8e3579122a6431d9c3a28318a63f0cec2c65311a6222aaa989c32d077d4c462f38a548f031e043c44a9b9556179454d53078bda18ea451c4fd11454bf622484d69a2f142c68b52f585ea1b0a979c60b0b66092431d52c78d2e4b162bb8668a587030c03f52c18a2a142c68f52bf89fa13dc69a52a18fc6438a940ca2514464124510524b882e152a68ec5151a3948f619f847ca47313f460f52358d2a19a2911c5e1144d332e28184fd1995151617a90511bea1f7c2a290570f9d481627e920497d313f42818be8a40b140c6644ccd89fa140c66647b98f721e942ce520188a20114020847ca3ff33bc27a8caea1fb17dc7de90fd258147d627b84fd19d5477e2f6825b0c7d47762f092af25f546f697d8eaf9d5e1ea28cfc445230f110c68d516789e613fc660514d869a0d2c6234fc58d7e3f142a551498bd20d347335147869611aa1dec3fd077944a60228368a24711147335117869a499a887c4f309fe13e465f4d3789e613e469b43bd885e0ef275fd0651d7d3c9e79387a8a1c31d043ef50d18abe19d483150c18b2a163c1af924aa0cb45243205059a67237723c1d14d0c8112263cd87830ef619f4221850f091140ae34b82caa04b0b542614de18e9a3782804c7470e0604ca484c50f1211399e3378e66a00310bc2ad47078efa1c1c0994ff7885e18e27f2c6870d953f8e2f693109fbf1a0c33686a09f8b10442f686389f233e441dd4fc3807a021244cc33911313efe0ac84e89f2f17847cb4f918152025c7c84fbd8aca17dc2e34fb58c7218ec7d2c2491f4703441344f9b953617a452a4f978bc629427c8c2691e0d3e2e1b285929f13140427e850319553e0e2818cb49eff140c5f14f7d836a1ff27a7c2f50ff9) (q (ReplayFast.packedGroup 6 0x39d40b88e64aa4305dc79c4f4382f205dc7a14e81842e3a02a8fc20f041600ae15990ea804b00940158decaa3b03540854ef7a59608aa778cef707263bc2a8dc40716913be677c84851de1546696590aeaa2f179451e55158cf219dc57655138126029c21d551181ce048a9a3c3fd268d543e0b3950580165412a86c27705c9542e0d08166aa1306940905507932e32ec0838b0aaa0b007c1b3424f819601a20f0c1e1049e0822a81c379041e039c052811a833b038c0ce41c9818e07228ddc121023e024c8dd5501880a0ccc1c6533991ce098c99c49658a1e06d40d88964a94f529c61081b112e9529e0da81af139116461f984ed09d21644996c32d27054636026804f05450f1e15183c7009a4632724c3af09d9240e28f84e891af095c1074831834604823b2c6070b5d1d5e27e90c68e0f4cdc6ee45cb8886240c23645c985a209e4a5390c28b0b19b4724864b0c921612268c6730d563af21f9c66309d213b419d9382878f0a7c151818f02150e86383847286471a44365852b05fb101c1dc42db8ae616c2132c6030bad097e1db84e6844b13dc3b341d78be219cc3358565226a1f54038932d0fc21f9c0c9826304be09943db87b10dc2172c41885c90b36167499583f300a20c8c0fe86f703ae1d943ab88d709a20f1c1d041d785b6075c17e82249b7b19ac2818dbca8af0114a3350c385a2515a26cd0c309b14e563b390c70e8a14149ca83129c071ac47014f3b8b32400a1f8c67f1e761f3a1bcd0eb041908be1f8832306f107a6117822b03d21752a7fc56d0bad53f6300863aa9f718042eb47598eea1d62887c2eb221d53e633e8f3b0d851dae2f3876aa9ef4cdca2654f5873a1752a79c5d307751f2e27d87caa9e3057c89340d781ae034c23654ef84ee0a7a47bc391205923b645e88f70a1e142c47654ed9172143c46554eb8e6a0b8aa74c43f21c5539e22b852b0955539609481271bc9538e2808ebc9127224c34f54e184ee0bb414f54df8cca0b3a905c7550b250ef61de920a9f1f17847c751f58a0247d297dc5e125f552663559498a9371aaca4d52b580424ad2379c04d0de5365e0368d96a1af00dc86b4ee18cde3b8244ec66d11395376292855aa9b7010c8528102a9b306bca6454d78d0e1b2c12c8890a9ab1d340d78312a9a71a3c30e86cca54f4a9c34f54d184c641c2a67d3cf0e614e0627f9380a99b010c1b254cb8a52156a895c0cf22554a6636586cf04b24a6291dc60d2475532627b844501e611b4386831ca98f093495d54c58a3e156a47dc1b511f51e0e3c1863899bf53146b885e719bd53162ef85e319c1530e28587cea983175c40a85b8a97f01cc03c83e4a97b01d403c84eca87b50bca1e42af855e19a2a5dc111059552e632f866101d952de2b783590b193c067808be709fe2fd2a5ac5950b1e15bc1b2532389e64c8a480c09b120116a6332865d059100562d48668800f001c00a836492730bcc49c54598ada1da4a2c54b3834e0c22a58d41702ad4dbe9b784f909fe3102a57c6970b6952b6228845520b5508696094211a695146a288c38a8c715c4a3154ab83fa2fb29cec699273952a6a19863e8f131e246cc54a783b23ebaa52c2792521528e15a8668a9431814a40863ea93f146c93c4f0189e613d45f14dc59b8a37647808db68733017c1cc549d86ee34aaa4dc6b10d5a2f1aa4cc6af0d622e9aa4bc35908a611f2a4ac5ff0bad519632790ca9af31a546bc5459a89651927fec21f28b13fe67f58ff90d7a3ff2a33c07928cd524e17a949185e62792a47c2f305c95236a1792fea917100429f548989f21542a43c08f013609a29bfc65f26fd52162d994092121520e123822ea5ff115c97f535fa8124d7aa38c0a928e15206123824d0bad51fe2b68f2f0bfe4adc2eb547d8ed2493aa3dc24704554eb604993aca8f350cc31d419d833a0472a3bc0450b1951d681b91a2a8e750cc8da5471812e09a2a37c1db046151b60ce80e3023551ae0cf905aa8d30ce42305467865a008a783c32d1e0e0ee2a32d24f0ada50eca31c00d00423e2aa30c0d30215517e19c83b8a8bb0b2c16381a30239516ea2493a9a87a4ea29f8c09327e151662f685d689a71cd43e984d305c9515e08a8faf24b2515612a820aa6c74d8c276545388160e1aa28cbcd05da2d42a27c66b1b7951361798312a89715b492785db03b650eaa24c27925fd511e1d583de859b0b341625445a3aa335c31e53e9a70613b28c3d3e9230e33caa18c641286218ea96ec67325ba44d2a12c697285e19a2a0fd41f2849510ea1c86689bcf0bcc55c483d907a055a47fc8ff1bcd33ee60082f3172913c62788cfaa8830b2ca1fc0e70cd140de04a809306113ec681b8fb1207950f634c8d789d4719ac751543b8bb61814115543984f609f4011542f84fe50ba400c03f100150de1548668a86b127c2498668a867025404b86289c0f19ac3ab48ff91fe381aa18c403087150be1408022a85b100421c542b9fb638a410b8fbaa853371c2428e34a84f095c105542389f6508aa12cb6705f22b92a11c4170aa150862878d1a9be32b842fb8ade920f2f142fb8bbe91ff08641098df091ef241c47f850711ed4f1e70f8fd7042e3eda987c69908b60a0433450e58a0a01c27d7c69921c92afe17982f5157d26f617982e292bb0bb44ae49a9a78e26cc28a89a89363) (ReplayFast.packedGroup 6 0x44f45b54055814218e4320833f000e17fc2f6825b0a0a554402a8537095e074c24384830d7e201c10e879b18a64f142a681b717a1121e12084839912317c63e84f101121dd43cb854d053706dc5f042418cf6315c63a80890efa2f6cac28b74843b201c3cd88030eea022463893c50a9a06dc5ea41d3930625e44c5897d0cf6073e35f809fa4fe022202ac6390c064194320955100aa027c88188a8831b0d8c345856d2a9e1aa2050c6392aa2028425e809f097e180c83280550c8102ee6408c671936315c27c84431f8a11aa003c641117247ec00380ba830b0bcc56340bb817618e42ff928b0a9e22fc1c98dc6817718e445c88790c0641940009551034a126445e80aa800f000431c860320ca19042ff928b0a9e22e443c92bb117e0e4c6f29551000e38a484481a7018643dc4548db10d1a1aa4446804302f236ea003c6390bfe4a2c2a788bf072622e4320906501760a6c6ff80071c3d02ee31c85ff2516153c45f83931c3e190431c85ff2516153c000860320ca22e443c92bb117e0e4c6f28185017635fc6be83eb00a2096caa880071bfe09040c68dd1034222a405580c31b62223403580430de236ec37e87dc831b0904028806d031a1bc41bb8483090e1c5c10081cf03a61c6c10e48bfa0ca190471d82690c8218e42ff900b0c06419445c95510126030c4548007111a3f24022931c917b4fc4048853e917318e42ff928b0a9e22e445d902d072238ea45dc393071e38c245cc6410c7217fc945854f115a402c1c78ffa915b03240aa80688a9f000431c860320ca19042a78e3511c617fcaa88877200622a443c80ab018638d40038fc7111a011410a8fa6915312e4257853e911b223444fc28d244d22361b18369065a0f8a43cc009003655ac738836890ef47343204007800e11d4a8f454f8c82032403481552005028625f84b70a6d024631c8641000212e4290908b0186024404fc3af262e0162048c3e306c649d491340598ed20d8a02ad10322dd001e9679227000e0844006802106d1001e34686a904161c4c00691a080030004aa888cb00aa190412d80070122410402c4091800e015432095511196096c353889f267643cc43c405990f24cec44f405580aa154c0009551000e232c44f80a1013e0c2444682f32045001e02a84b32aa212e400088a9119622e422186ab00b210bc00388ad237213fc95588bf0bd2399a02cc055097e141443b855a80ab0244aa8805511da3c7ca1840558a9e141445e805900aa000446594ed0a1612ac22b88ba91db153c282865f0d16493447655519d821804aa88fe50c7214142a9854e995f14042818caeab170bccaa053498bc64d22ac4c1b506393ae62b586070d1e3ae42d747ff8ad6181c982868f0ffe16baac3c44f246956163a6913cab070b4492b47658cc6197c3b25581888a42fe079846c91f3414485f904c914b229443f88d18a02140c27e88d11dfa2382452c4fd09ee229477e88f89e670d6ca5f47ff8ffe02b275cc09d0036181c3fb83849d1f19b47474bc380f201dc5e14ea98cc219942d7412b9ed604ac7864e419c823aa2737ce6f1e6605dc75c4e71813a026443f84b9095e14e20aec4fd0d6206d4990415b82b60574882454982ee39c2193c549064d237627e88dcaaff01e403b85daaafb11ec1b4557b8136026418155318d1e15cca9855798136026418444ef88ae13baabbc35b0eaa4952abac6ad0bc6140c3b352c58d1e4b125c6c4fd0a022e32ab9c01f08ba55c6276950b09cd2fde27e8bf6aadf13dc2808b8a973f13dc27e8b9eaadb13f427b8c0caad701dc03c919caad31ab4ab3c5df1d79559629590eea7e70bcc9f9944c8f9b19ac3e6556389fa1d9aab0c34d25f5557e12c85d68f670e747c746e58dca1eca226c3d9018a0ff421d4005889a001287fd0ff0b0555762af8f36aab717848495559a4761fdaa63c53323a127262b483c69363531c31c49a9935226c44e455578d2e0b3aaaac67f0d560be488d55538ae6175a9dfc683277d5546300954caa9f16342c78285008a07c433487f908be008aaa6c63906a618eaaa5c8d70ea618eaaa4d3591b9e0eeaaa3c5732a8b18442eb5543834e14e2aa0c6b120e154fe12a8790aa7b0c0408e553b8672137c1e0437389da0dcc2735539a4ce491aa9bc6690b7254be875952eaa6b17b496f55338bda18c2a98c6110b5d460e0069182aa5f095415b8208807700ec042552d84aa0aac3c854ef883218d2a1ed43d0045531e20794c69f6718447f24f998d2214d43674f9385f219e444092d7226937b634786110b6122060fe94ee8ea31d444408dec8ea31d4410b82151f311d467c982191f65012e02587509b8728c451488e714591d4602680511b850e8e2288e4886a73f948ae90c4863f0c7c1d1875106a549be01e926ea08f13cc2228561069a004c1cf9046a55f4abc41d50b7a14e110c85b552785f2548613b82e29d3f112474f54958ae65252732d5272a423992070c0dd01c213a2a95c42f07bd54a62ff9208aa4f05e47324e6182f205c47305525985e2d8417c8adeaa470424311840f0d9d466e34181fd29c10ffe1ff838a8dcf413417686e69e7b3e747eb82131f6d39e699b92f09ceb19bc28087669cd339a40bb81711cf139a673481791e79390e73a8e429d7718948cd86269d573acc0b98ec29ceb3aac0b98eba9ccb))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5e55f8ad69eb750846ae4dd7804208ac11882530375374e1d791b68053374c0148dd7042a3d82014c2190051374e7ae8dd3042e3d6a8acc01d001607d27e5c6b11d7918c620d86309f570cec1df4fa99f963d7c7d585471f513f2e8ac916d042a3d942a38fcaa2db37942a38e3ca2b3471c7e451338c021b32881c2ed21ef06bc479421b8d3e098c10d46058c0a4692009c34d002542fe1ae847ca0c719448314d1984f20b4407e82948ddf346437787f7217d43a60d7917aa113193432485011d613ebe13c82d11f5d1bbe3778d18a04b3fcc7e682df1ea13f1600a82ca9a3319cc5454c1380be387a377d0252112181c7e286ef14fd26e61f383e3065a0f02377c6770dde34648e282eb182612d44dc909b835e1ce2377c5df0dde426c256864d0c9219ac5fa84b512ce41062809040a1371bbc33b8c048ddf177c2f6909b08221bbc318509ba136149485fc67714dd426e33886cf0ab60bac846c1ab0e71422633a8a82a08303cc75850258cea18445414fc5857234ca7decab1152a106c52c4fa783424eea74fc65f0cce0b223dccfbd0aca1ee2726c0a504150f4e27a85e3073e0f4c74f405780ae39322c8d2270b213e9617c8277020e4b7278fc443069a13fc2354ef3875e176a776c07f012a0314855822c9da7140427e8cf89d030f7c39f83e49ccb19bca054e518cca1974163494d87da064c37648a984b24af229ec53d11520bd417c894c87530ea49044e4f812a0822726c1d91589392e09e811c9c8b0a145624deb848e09a26f3d0eb041535fe204824d01910dee1f5838f06f535f675291d5066e1752626c56d0b25127e0a1811d0236124c24f9436981710045e0c5530a712e762e785ad89d20f02117c5a50b5a19a2087c10f213608ba00ac5a300292d7636385d10cd12d1e365865d0ba9244e14080e729451bfe1c791a6881b0494034438d881a0e3215dc057057619a43fc80e7209e1182100c2010dfe244a072c0e5287d032602980c901552d068ec9072958b1fe494a4ac3812e41fa393c23f044e1c9c2fd4983880e54ea4aec1130591252e1eb93469273155425548ed815648ec8e884010c7d238e2f48a5a919b17a449148cb9cca3912461d52517820bb45a348c1968230ac1768bba917f22fc56e82f916bd22fe17a82f315890616a9282f50309126e24d84910cd122f645c89e714020be451848b9a92627fc1768a18915314f44ae89748a7b14f44a5488da83e514243ccadb05f22d7241bce4b1dd9203e4078ef3079a3942407c3cf078a393a404c0d30de51fee29391d08feb01141b547dd89fa393216dc5ff05b51c6e7ce8fb7042a387a35fce871d0236c229ec939127514b6301875083a73c149978f6480ab0bcc17a8ac28003001c02a85530d52074c0008fa50c7618142ff951f2a96123c8124001800e015435486030aa6100400095510a5a18dc068942d239a14f48ac83af0bb1180e0aa824e8a9f3b646dd82171da114b602a86a909e30a343a8448b84160b3a243c0cb0fe9015600395510aa60152237c2f51bcd0e8e58d8b9705da300a14dcb9d16460bb460541d3800e554420084b9095e22a429b93ad03420e8a05dc1af0ff50286a4080918c0a18ea02ac68b0cbe1004846853f275a06847244007800e18e42ff85ed0a0a01548dc8091096612e425f80a103a628dc9e485050d7e200c35580bb130625e44c0893d0cde110c2af87d304ee253a05dc505146a110c899810713d10286aa88c5f18de262c9e4883715f9024602a91b9000e18e42ff85ed0a0a554404885372156028425e9551017632244c58c4d192613ec2f4866d16fa1ac414d90c68177074c35f8803100e1e6c05d82d589fa140c62041d38cfa4e3205dc6ab0176074c874898083a71aac24340bb988231fc2f4866d0ecd0286aa8936f03a602ec33d86bf10061dd416a8c5318c6028485342d58cf61afc401877505aa11ba243c66d0ece120e2f48a3288df2f4c5e78bd91da62f4216ac67b0d7e201c120c79b11f502ee62b80bb188a0d34645421d8d1a0b520e9d36f18be326c6378c4d1926110c1a6855f039f11ac3bc87a70025024600385050d1612dc25780910c8255440e78c8909e2262c12d818d17c1073e31c85ff0bda074c0e7897f190231c433d844509e61afc4018775217d073e31c85ff0bda4f140e7898312fa19ec22286bf1006201c3ba87870f3611b43dd81710a99073e0e786bf0cf619fc8798af483a7315c62989790cf61afc0e7c80f100d028682c8c7e812312bc02a91b9000e18e42ff85ed0a0a5544855936f0122230c46688b7118222bc33d834d0bd21afc93388028123001c02a90ab0a5a190434586a90932123c31c85ff0c06096c83280012aa202aca8f8091014106360db8deb0a9902863458283263245b2048c505046a40dc0488a1b148e4cec4f44091a9be19a413f943a80ab18e430190650c820004aa8887900aa068445480ab0186024411a853f0a7a0f8c0c6409180aa068443c86390c06554425980910a81015631c864110f20cfc00385ff0bda1414aa880a100aa12cc25c809103a6260c4bc898b12f625f434081ce83a755440e98c5f18fa326c637844501121a043b9877f0916041c9e48afc83a7096c0e982410d7e200c40487750e9a02246308bd508860c64899812708dd074e62b8c4f0d021afc404874d17a2) (ReplayFast.packedGroup 6 0x944aaf46f18a023e0a157d42f055d08ce03782330de15656068843c9ae756546b9563f885e19041f180c301ed58f60d793f2ac7713fc1a68f27002503de1f180f707bd4f4654f85e914b11d669e88a9e872f429c3ac8396ac73179c3ec56378abe4bdab1ac6932c67147c36756318a0a41b2b17c3af241158b6331845108a655141e047b38f6e1eca8b1c28122c5528ea51831287eb0fd4b09562b8bca3c8aa64c1b1299158a60da962782be1ccab12c15f2c09588e33685e52545470e17691c323355886176961f9a8a466a85dd6052176466a075c16d02d605bc075801f014e0e1c255413b82760712b0ec66d2ab51eee39a878705ca19643dd561b834205aa399c2ed0e665812b0ccadd0bd22b4ab0bc41b0c6957c627b8c70abb711bc5be53758a0a23ea667d375199e23eaa0dc0c722250fd60b680eb003e1a64aed816b02de029c0d0941b033e57c41c3423f847e16fc1fa546580f647a274dc41f11b91e3e3c7878d0e7a201ca3243098612092c74d56158ede0c4ab09c6650cc6045c076561189ee2d6a30ac6152411583e280815f088a136626c950c8dbf3a7c12a86dea5274a4c897527b81e649ea7bec4fd1ef9523e076830ea8cb5194a47560d971a140c85f960b89fa2e02b04c4fd1761581e0da92f0ac0b0bb4a8656038a561b5434886cf2bc657aa1eace750f2e19bc1a384171dc215440bc83d4ac0306d4a2655ff9d92539478255fd8cca48aaafdd1fd2166059a5fbc50117ed089e2df8226abf345143b0824f07cd57de33d85f727e557d60da93f2abe7164c62683f2abe308bc16755e9885e1902af1c4570a56559436a95e309ce102490185a124b533466688c1a93bb57a44e785e113b957be29586d50d2257b636795eb833e447276dcedb1ed6049c78655e98bca177c4e655e7aa0a55c2a9cd539183606bc4e148839106356aaf2d31709cd578e22b852b0daa1a443678e572bc3067c8fe55dfa5f2230624c920324f122fe45f88c0abbb1804ab252a58a664a92aedc0e902d92c8e33c8673164556a69fa868516a1353ea108d4eab03107c20c8cbea22f17a488b5573819e56a2a63c4f32b014dfe0db95d2a28f13e48a343ab875655ca90fc66326fd456e8ad8730a3d313f490f46ff81a247a21f5c3eb0dfd1bbe2a186eea52b0af494a4d7f80f235fa8f3c0d123cd392e0cb8e4a9bdb15cc6f654618d22531a95ac01b2569134e35884d2a75309e49d44f4f8d563d3aa20c6752825435e02990d69be719bc6f947bf8cde1efa9c9c4f527254f3e1409440a37b17848de52298cd648a29bfc45d26fd456e8ad93cea5a713cc9694c7d98c231f42878c708007000ca3042a5a1220a941f14917889e245a202c4051d4a4244248822f26bd3e9e2718fa6aa3b062ca8e55d9807e0cb41ed83669fff138c84746df8cbe1b7a40dc81b1ffd575e32e866522dd575612a820eab4f157cad35539836206d44b744fb89f60d34a9c55d3a89a1dbe3b79134aba3196417255cf89f257369b88ebc85d31c7c17447dd836a1f72ae5cecf248157262f692109bab157c78f8dd50025571e3709532ab8b0bb4ada41c38d1614ac36a889103864be2ae1c72d053d4df634283770abe07f42cf53218cda098c990454b8ece107c3cb92df26fa152aae0c2f91b9556fe3418880ab7b03cc1d0443f887e41528e8c52f23a11d7697b83490eb956ee3448d9f219e3cbc12b8792ab4f569c853448989f21222adcc1b51cf118c62f386309f0b06dc7c255b7840a07aaadac277123156ce3378eb0a66f19f4179913d266e432aad8c4f702be4e6a954d2a90d3d56be0d7944ca22f13fc88b50418cde4102ad6c0f3112556ae2af93beab53100c454518b84ee462aad3cdd50b05569628080f30dc64a0aad1c1af20aa1dbca2655a183fa3f1a73cce791059567e22892012301567628f8fe4800f001c3c1559b86c656661b4803f07c5565e0af8d4cab2b56546b685f71ae156562f885f51ad535ce6b78d750bde35ca095c12b1c2547a620191e8ab2703a48f855918bc228aaac7c3af02d55636055852f2b0b47bc275557d8c224822a9ec693058e54f4165554f8cda19bc62a422d8ae615dc116553b8bb617541298626936326c4320471f80de1c7aa92c0432af948d62b59234a4570b2416582551bcd0c760af81af05da0c74915950ca9db098c7eb54df88f63132a2dc15f2a194e5e13c945a975713e433786b117564e5c86354a3a19a0a7aa49c2eb0da5514635882770fa550de295943188ae4932a0fc7a5277d391e2ae864b1c8e175aa06cef30cc63922a05cfa30c714f1617986c2a77745dc2ed5225a44a316c1a48cb2a49713ec925538d8932542232dc55f0d02196a9a3c451075e0dcc23e532f8bc25032776c56d1de6313493681db007a3bb2293c68f0a4e38b630d86ca9c57059c0b681a109cd0f2671683c91c553c8672d8f20a63b47641c25319801a007408152c784aa46b28f0c09523c14af600e802119d643041b452bb80864682060c0c101054aae01f91a0a5471ac43b352978d1e1b3a88ed11d0d9d4a560d192a2a4ff2dc40db8b52a4cf0bb417c8be0a38f0ff41dc51a783324a5c0e351a5811e02640e351918fa219442c146e591021b949df517b84f2529496343cd9cfe0f347c0516fa3b20e228b6d1910d513d8622f845d20dd3d7630086910d99)) (q (ReplayFast.packedGroup 6 0x2f441cf84f52c72424c41f8e8f0f0a44841a1834f044608842f685f3083a49a49a484db0cb21414a4982e4a4d305840b19104883b107413392708df71bec62d51c1869a448e27f955a85bb553c0f382dd103e187c27f954f25c61f5c3e887a70fc60d3497d8013193e192c34f502d8a0a4c0a40fcc8d18e611140af934885bb13fc5bb8b7316de11148de41e7946628d4b3081e705ba207c1b19123069a470463c8c750f321ea43bd8f1f18c212cc81651c1a2460d34b3081e705ba207cb379123069a13fc0f382dd103e59aa891d66103ce0b740ac954f18e6323c27f92e30fb2399499187850a0a484c7f283c52a69207e3438fb30ae6207c0d0929b0cd10b76a9782dc9d5f3994282939a85bb517cb3091c12cc20b74757834d2cde31e2757c34d09fe4b8cb32912318e90b7627f966283cf079c26a957d05ba28ca72ac2ed15e90b7651a966103ce1104aa784ff05ba0d349348c751d5e1e6216ec2dd26b2553c72a8bd89f3700747cd4e5589fe39529accb7326b22daa16ec2dd2a5f54c483d957c85bb0b74a2fcc3f1896312461d8c43188a19d427985e52c990b76b3082dd2383314462e8c570cea13d4b2644d58cbe517c7a391c085bb13fc0f3966105ba0d8caa79663069a3d5c97184d52aba325a26ad2e31b5a057c63a42dd86c62dcc5b58b6f16f62dd41a684ff0cea569c16e84fb16da13545b8945f0c2e1fda816c43718e2106c8165359869a598487fcb6f2cd22dd272acc8b191e4b8cb1c87292616466c1698af286771dc43ef90e283cf079c83d90ff26b20ee419d8e552cda28ca72ac6870cd2184472a952f218959be64b96698f321ea43bd8088a1ff079c83d90ff187e312c6248c3b18861794b3486752a623112b34c4f32c9b4b8c75e50ff83ce41eca9892e32c9a598497184f521fe5984b34834d264559a627a966283cf079c51996692cdb4b8cb26954f147a28d4934c4f52cc20d349719269011159ae9718dad147d59a62b986110bb90b761a68b7b16ea19d427d95a716e214945b641e783ce0b7434390c52596599e30c822aaccb4b8c6d642dd9466079cabe92e305ba59366398c5118f231d49f584ff1b590b76b30957d06c6553c27a9663146a11141a690171eae057cb2682dca1ff31748148c5685bb4b8c5bc8ca3192e0b7433a855f21fd5936b268b74acc759849718c91191640a633a8ebc96bb0d346d644d5a05e40a426a8f5683cf094411581e903ce2d72b30c5e70bd2323ab2fc08525de00f4626522d875e48b427553ed98ba4fb4648425f90aa3c8412f8022acbb147c331865d09ce173cacc517790aa45dab2ac1bf2989566628f86caab1b0ed4ac653b38af20bf29cdc611260548a63a69228a5c71ac450152d7ab3242aa86cd0d90aa1464e27b939aa0d71abc835476d81a21db26d3c0db02390396072811c87930f246d348938c92194c4494e1d8bca39d22a3cdd91c3a151c70d504b8d7a0a7a819c44520811efe22187be977b3d7c6f282151ec91afe5de81790d7d385e333847c899f146c97c4005899e0012484c2f512110c5e70b83169d8f443c47944fb8bd213ea371c6e31d8d3ab62af8eac9f330bb4189412b85da04aa763c501214d3aa6370938a9cfb13dc9514e6f8842198c9264e5f8d260b626d6c66d1b59390645d8f9691ef119c71d88f7206516d633286610cce16d49d98ea8917717542ed82531ded119e23388bb1c692f1e9c68831112120361ad880c9587179c97149178ae207642c748df86023e62440c2ed11024b5c871436da5f60db47c7430d861a3902310c62102ee05cc76346219ca605c473e437b80ea237a186ce6f02f205c472f41e39d2205e47b940538072464c01c832b0576014c1bd8ac320963e54a2983871d4a14ec04e80a9014e084400e81e303ca4af448b85dd089e395c1869025201a3fcc80886210d7a2f1a561c76100720aec561832b1c9e12c41c24e4f9e5e0da21bdc03920fe0cac01c8053011e025ca178387070a08142d2939c8577014c01b81d920fe393c0478095012e4b2415d85a52cba0caca17939d07090aee0ec80371c9e41fc04a92c906f6168c15d803720fe014c04782790d2e3ca489296550cd2413c0658097222a40dca98965d1372475ab2ec03707f1596e0af8bd48577014c01b81d920fe0dec0478e4f012a4b242d18279273a1a5c79482bb07f316340fa437b806e41fc04a92c903b20fe4727402d805a0dea7a3c4df080e517a743cf691d0e05cc7a3410f890a043a1e6c3cd1f0d59661318ab0acaf19b43378cfe964719dc591543da09e11f25b2c2f916c94e769ce943cacab1a5c8a75653a8aa5946a138914a94b05ac076514f84f2453aa47c44917e93ca63348f2188be11740114eff969a30d41768bc886730ce4a524e5d9cba3bfc0bb8ea69cb7198ca474e599cb63c8472c83cf1e515656366854087f30fe48b051eba3d602a4aca56178bce585ab27c56d0c2a54eab26c6af09ea36b2b25c0a70771592604980950a3e08dc36856478d561ac45e6564597ba06d46424003890a000aa14d4291c7953ce40a90fb058d1bae20494f287d70fac016c6eb0059202e03b880aac87025405492869aab024c053843c9a3b34746aa56418a16141c637404d809a013c7844e4f9c9e41fa81ac5031885249e4998937125e249c81a8922aabf404479d8fb69f07) (q (ReplayFast.packedGroup 6 0x10745ea8c7118ea2bbc0da9620883b4b8c222841d0b9a2f6c56887bd8abe09dc34181fd21724eac3de45cd8b9a22d25a3c855299e55ec39848b5990258a457a45cd888a4b8c2af815f116a2bc4a64893d096e173466748b584ee1a0c8bf96049163280c0828a39097e286ca6c8920915f057c85d483fa90e18ea40fc1db29f51ebe330866504f644cc85794fa820b041451a47ab89ee1f64890815f260a1cc428282eb2ba2464a377d2e30fa2431c3f185050443438c9828c56820b079c0828a030dde47d451c954f147a286c110876b147618040af8ccf0a0a141c3658691146d1bee9828a3e8443111497186fb17be321c0af88dd26461f6435c8411067e1e1438884dd044247a237dd2e30df6057c73287d10a0a1f8c98290e317b51bee22292e326461f4419f87e321c61bec20895b111ba14149828c808df74b8c35c87110fb21e140af95b109ba14141ce930507c2519464046ef9406079c082954f0e764b8c51e876b0df631ec37794e28f03003c847476b8bc2290237dd2e302be1bea39dc42f0c0218e239bc57329811bee27984450fb2399c3c2833f09ba0e74a9546d782be531c350d2512a19187e10f85d68b9b141c57641e7946a079c082954f140628e451e85cd148517ce64e8fb3192d17362f284f3088a4b8c3eb87d90f4e1e14890815f2b62484c282839d1fca22442f682eb25be0b9420886572462160a26dc2ed1ef9112e17694d0883b2f6463f815f2992260425b8ccf0a0e31921e5c03f22e5079e51a81e71471088603d839d07c1079e52281e7079613cc9718221193a1784a274221aa9e079c11083cb89e6323c646833ba5c6177ca278c9084cf3aa43eb41e7aa9e079c1338c7918f60b7e280834284cf079c13382dd8bca290a133d54f03ce099c16f833b05ba326430883ca869f4b8ca274343a5c6378a110d2e304410cee13382df088a0cec6518bdf069e1a4c1a143cb8d2611141a1d2e306861b2a1a7d2e309e61f5c3708232867713cc20e42df89e6111497182df0ece1ae43f0873d06760d3c8288bde869f4b8c826821f226e551c64c433b95ea55f4308839d205a41aa16fc4f3088a4b8c2af82df04ee1a0c83442dfa5c640a457d4267a5c62dbc5bc8b7b044313cc6f141e798e62dcc64781e71916545c971815f1d5d079e6398c8f192213cc97186752a2e3af2082c105146505861e5825103d21354a8c410584421a1c0b0954f03ce314462a84f50bd2041462c833b08821124627826718ae181c9828731092a4c2ca9685b284cf2dac5e8833b0892313c1cf85e909ea4b8c25b897904ce149462981b70fae1f642e687fd0f6a1e1416f9392867758c41cf84f504cf112c7f2410596d631443438601069e44cc7f281a70796087c12892d1060618047f285050d0e44cc175826704ea193c16982cb020a126426d8c4e84cf4b8c96641e784420584aa7826703ce0cec8e08c7686770d342f484ff0df5079e1a685e909fe1a1c300834f22663f9417581a70796087c128830321fe079c3d087a922421dec171865908d5079e009855d03ce1752133cc73088a099c982834f0a0a41b4646426798e6111427f8c8b04ce32342b2833b2c623f9219dc39f0bc64b8c7f1426799162dcc5ec8c730d0e18048998fe505d614141e5821f25a2099c327868105c6319439d84b70fee1e6c4c08f8518fd099e3008fe50a0a1a1c89981a705d62dcc22292e304ce17cc19d82e30aba1cec2ea878d27a917ce282827505a60b2c082849918ca136e0af8780879746dc9d994fa84cf0bac5b992e315e60c0c13b825106761574a7d422182c2553c1108c3b187e11146218b6925c6099c9828505069e311c2f095b0869f1cc4303868f0ae60f2ca944267989613cc6218c450cea099c62385e12c99099e9718c4b18861114622826715d222bc30094fd069e18e219dc7af23a61cdc1ce82e3043e46da133c6750abe09dc19d422182c2553c971822118e6314463d93eb0bd213fc3e887771e3e3184133955b18ed099e9f592e30c021fdcae78c708443099c1108a34889717b4747441da5c64a843e843cba0f61354a9b42e190aa180431c94fd1d822d1c2ea915d0cba44ca133c4f504ce0584aa792e318aa32445ec8445079632342f1839f269241b42829305191619d42b282e10b990f2e648844509ea18041e58c8b260a54a43988505073a0bac26b931524350f2e27a8675083a180422284f521c61f8439a87750f0e02241e584d70a0a1b2c32e869329f616f4579441da5c61a821a7c8550d2624548ae86ca84cf2dcc5b78b6b04430d342f4932283cf09e426a866882c3079c30f822102c230fc5b48bcf1892553c9718c3b088a099c1a1c5052b61099e61d84f325c61f5c3708fe5046717b49c5416381e625da0b0c1e72a9e136c0b08c5127d6448c63b416189b6079c30f8221083a553c40f834318b62f441a188b1116a0e7c27a92e32c721f5c747883f0f0a1eac37085ed0be6088c9c98fe502c2058c28284d725fa112c62787f718a61dacb0b834f04ce1b5c119481f89ea136c0f3861f18b2453437dc44525c6399a26dc1e704421074aa7881f18a910765bb8b7316d62dbc1a1c34d073e411c9d5836c8443079c30f8221187e312c61d82dda5c613cca27422183ce187caa792e305ba31445b588b518b2316c4588c5518ba0e7c37d8c570d1e) (ReplayFast.packedGroup 6 0x21549074c6990aa4862620c85521152eae42a906e81572154055402390aa008a41cc855209d1e6642a90528df74b8c89b46ef84c606bc18c443f8af24e7a1a7c507087d08862f485e5189106f62f085e51939058e28f924c820b08845e88c55037a058c082954f25c60d3c62c86fb0bc2314c27e81b527290d3e5e8868725c617cc627913318a630ec17586ee8443058c0828c47147a280c0b18105037a1a1c8e8954f044214043cc83ab070a20e41a78a369073181c3988b470b660aac985434f8ed60d3a3d4c39d1b510d3e5208a3f25c615843e884431d6203bc34090691d4209d40f6829505a60d3a3ccd54f147a08842808799187a31a41a6955a8f332eac22192e31cce0d3451946fb90aa1a1c8e8851f1cc61b3c98286fb09f210bc80088390c811bee0cf816708be57ea27cc51f12065044275422190aa28f40b181051d8217cc62794cf044213e2377c5e91ef913e66318c4120b232042f487990f521dec78f4221890613e49718a33279628da0dec6fb18aa04140b18221189e31642f08c5d2a9e2f440de8c5309fa1bba37dc10502c6311c08281630442313c0de954f147a291428092e30ed61f443b387e30f2e28ec64b8bd326ea1bea64bd2e30ed64f920dec8550a3e398c217930520022bb426381bf037a48ec31c4c4f8c020ebc6e9842103d219743bec251226508860b18a03020a553c3be8c55187617a462e8bd10a064a8c3f0822118a61bbe0da86ee8443147c1104c45a12216e23dad4eb0fc11df60b181052a9e14043be8a3d0f6a313c295930518891bee87186fa988b4b8caa78bab0fa21f8c622954f27da556c64f4c45a1c631140e78c80989f2eac28092e30ece1e5c3e887770fc632648718c97260a14146278cf511f641623dad54f020a058c51e85011d82333c3da4cf5a5c61f4473387770c9a3af464c47b5abba180497184830f6a1f42667c8550152025c053958c8f6b1ddc3da8c9998963c7c63647b58eee1f8c82890e30f6a1a4c2e68737192f311478f8c6698eb18048b586cb0cbe197434984e9251253ea623c52b260a2bb23bec50102c6041428f85f3260a2bb47cb877d14792eae2f485e1188d2bb634895de8efb215428f93051cc61df434991d12b321b3c30784c7060202ac21a9654946b48fcacc47b595d23c7c576477da5c6291451f8fdf13d117ce300851f2b3259748b5865f0d2653ec944890282c7058c51a434fa5c6290451b89e90ac2110c13b8cf483cf056436a41639486286c0f38a0302c6545c51d81b504c62eaa0b1c16303ce041428f959d0bda12cc25f834f0be62f744c38c6b0a0206bc07992830ef21df43da871103020564275839d075e3e3c64e497b875e13aa2f9c1e7020a0d3caa785010be520c677c8ea68f970ab441845f38bca1a1c28f86cf05d612fc25992e30be62f4c4bd81af0ff917ce343851f0d9e0bacace85ed08864b8c96f8411298a06ac3fe904112bd0d3e25f84b325c6323c63289812a2e22c20b1c1e7020a553c1a7816318b63124912966109fe17cc5ee8c8525c659149ca45f39892147c2598c6b08863c7c3bc87a709fe46f43cc85f282c7058c2c0c5010a0630ea0b1c34f0bca0414aa792e302c6147c3b387c90b024b8caa7810502c60d3c2f2852b0fa21ddc3e58c4f979e3c7c5e947cb869e04140b1851f0a561414aa792e30bca1f443bb87670f2e1f2c47d8c408f973c7c3e58c6282c70d3c2f281e714060414aa792e302c61d9c3e48c4f0b0330ec5e8858118a5313e0828a0303ce0d3caa78a330bca4b8c3ec912111220bac1a68e67088219647df82e482c712cc25f8a3511220bac2f292e30fb2448446e8e67069a058c61e48dd88821964986890282c74b8c3e8877708863c7c0b18eb0869f079caa78c5517b24b8c62184ff2cc2323c3b387c9069e31fc2c0c2632c2d0d3e621966125c612cc25f8c65116226020f3c1e714890b7e33b84431d7a1a7c3f0877528a2160485341e783ce290a119cbdd05da591447941e785be08cc2f2810525c6079c29588dd18a6313c1a1c67725d1079e16f8105140608cc51a85e503ce19c433a86770d961b3c2f682eb068613e46408c632736115c96d8c82868717941a741e78bca079a16fc1050466179416f8a032a9e31d45e88343192e147c33886750cee56643678c57189e17b4175861108ae4b6c62c4c9790aa398c28f869f0fc21fac39a874d19162bac34995990d9e0bac12c830127ce4234a624c8bac0a0bb40ba831298eb08cc46ed2e30a024fea19dc44109cd0b7e119954f05be316c61d8c5d0a060d0a16fc23325c60b7c9b7833b11ba312465192252cc2573246ed54f25c6179463a8c4b11ba321a63ad54f26de0d0a19dcbcf17be073c5eb42dfa5c60b7c6248ca30572598427f8ebc85bf08ccaa782df0bca041428f954f25c6312c9f684ff1b5a1f4464c879d27364bec64f4233820a31d46478c55046631fca8b8c8f09f232449718ebd067619dc646943718c908ce0828c552a9e1404647951717b2324497187d70dc208ca63ad54f020a31545ec8c43191e13fcb3092e30fae1b8463a8c7f11bb106c46e4c7589fe59846488c8f04674b8c89b8af30d2608ccacc48b1888641022e6c2792639073e27f834d09f6192c32681ce883b445c92341e78d3e1f849718e74820b28d4458810503ce553c50193c9168e)))) (q (q (ReplayFast.packedGroup 6 0x2f5c2f28342844b03fcac140638b8e4b8c317866d00c6328c64385e5036a0af43ab8f7d0d26443a031c1050b8e0884258862f0a1a08cc03182252c8a3dca112c6a50fc21a4c08284b10cda4b8c2f28de3044a13f46388c6308a219dc316423398fe4b8c11995150d3e3af43f087eb21021cd43a68c8a8c5b03fcac182790cd207b497542218442171e2868063020a12ec3168693020a12b42e3866d25c623145ee8c6517bd23163168693020a12b42e388c5118e1ecc4c348c78cda041425685e518da13dc3d9898912fa1a94a6295990fce1044ae348c5929e1ece0d78f728b8f3244647898117b114365e382d3178e0b443d9822189924b8c317866d18fe08845ee8bdf17ae13f46f142218c5e19b41108ca3190e1794131815c8443041435287e90fd61e6c3a685c70d6e59840de82210bca50dc46388c52c8a321463c854d0e720c642a8850d0a120bbc66e45c78d4a1f843db866d25c6513c11282d509fa31c44bf94370a56490484d8c83073a0bac2b095c90b8d31fe33692e316f22dec83e8de28c5f4b8c6488c8f17b231fc35281b509fa1fa43f5862f289d1ece5e3869300c6041497184bb0f662f645ee8bdf0cda31962f28de30d4a13dc3f38bd50dc25314acc84112a651ece08284ad0d26319478282dd0cda12b43498c6d09ee140c834898912ee25f4352851f08a2058cacc87e1248226142f687b2a0d341a417586cf0a3e28e2834c1af20d140363f5874d21cd31b6971944f0ece26246368745035e0c4c17586cf0a0a147c63d84492b613c1633692e316f22dec4a78de32136397c175963298cb3244647898198ca260433b8c8d835e31ae1318dde978f018c082900d095e12f425c906f178e31ac4af8bd7280e06c47824c6b8cda32342f28b7918d632144c38d4515f132368498c8d21020bb427e897f18c606bc0838f7b0f963c12646cc8d25c624f457881af2729424e971894f16e241f493f9394a01b4034971906d0cda08cc15e944f20fa420484986a50fc21cd4835506d96e62f6463f8af305da06d4836509389fa2f5a840c4fd15e141f627e8b70a0d70bb4b0281750e71403608284bb0c593f1607690bf00452bbe27b8aee9cbf13dc5b74e5d96e632445ec898122062bca646c2ed25c61d9c3a2831320e2098cb224c43902255c25cec1a726960c0a15ed2e317be321c15e8f7c95db14ac57643cfa5c60f3a316ca03143629144f4910312410f3e1128bd4821f544c2ad40bf8ab6544c88e4063820a02fc0878063038a0f3c349813d028e560c13c914f059645d40cc81d90792033c1f3835d03e90f3e082810f00c617340e2815120fa18b48d384b1028e02fc1e786cc8c5b1a3c0e543cfa34e173483e91a5020a072c347861b079e0a54367819b2b3e14e21e7c6670cca4f8485f9028857b2dec5ef82ed15f50ade0de85df1919018e0878105097615548f0907d056e1b3c94b86610d26072c959806305290ade082810f017e12ec8f08555042236ac2ac81990d8e0f241818c97011e0f8c1f3832d08ea0d7466786690b9e2e7431192031f89043e0828e5f02a607142aa8c4303560bac8348a1a817f041472f80c1021e07140a38153027a054415e868f1cba0f3c72e81051cbe043c0e281470962054c09e8151057a1a3c2e6907d234a10dc06081ab05d606641e48097278e081415b931d017e402c7eb906b0c5a404205fd531020a17b400a84751072011c0f680be9cbb041472f810f038a051c2588153027a054415e91a72746469c2e6907d278e186c3479297033614e42288790857b173406081ab057a1a4c84983cf8592564c1e745cd812a420215ed07d0397083c9e3410f820a397c06084ad097615548f08dab20fa42e410881cb0d1e4a5c9cd819920ce0f2418180c704f217349e3801508a205a423b962d052e4f1c15e810f1cb902fe51e8a1b148602fc520410fa01a3b8c801810f200d08463688199046d072e0828e5f0976155485c91e120fa06ac0e58063278e083c34990930d9d072e0828e5f0976155485c91e120fa4304367865f0d2611f48c181cb04224f1a860c1051cbe06ac849c2eb212542e68f08c430332440483e8303055613c2849d2e320d641a45e78bdf17b6140ca204e5f897a12e40e24dbf8d1e18443694dab812e029c0e04c439cbe1b3a46cd6610442310a1e7ce911dc605dc7a843c99b7e071a1e2c3c911b20f141e78daaa0b751ac82d8e2d8a521b3a299c6910a6638b2846ca3b13d228dc6a28920a1170bfca69506f96e62f6463f8af318ca26046a2c2ed036e3514ada4c958022477464a42338bca2de4651823315f141b66488bd911e62bca087c19101a6043a835cbdd0e72328a834c73914894166061808290ab2154a1e480b90aa202a1bdc85506f53ca642a8f289e4321547904e5b90aa396a829c85527390abe42a82aea09f2154ab949b190aa26c2823c85527753d8642a8f60a083215495e430f90aa0c3a816c85527c540a642a94429fc721548bd460590aa18127efc85522212b1642a8ac49c8b21547224fbf90aa515a454c855115123b642a88ec9f672154a124f8590aa490a1a9c85506a53be642a954c9d632154aac4eaf90aa44aa754c85524753a9e42a94669d1f21549d44e6590aa52326e9c855272d36a642a943899eb21549f34ccf90aa50ba64ec8552181326642a92b4992f) (ReplayFast.packedGroup 6 0xbcc3ea48c79e423f8a45ac6ab22351eee3568bb48e4b036c1654721a79e517238fcccf0cd11bd66f68459902a551a1a7c1b5069d0b7e6ee91df27fd0ade22c902c844f0be4a61850b02be1eec40141bd81aa29120c5cf0f0fb50356031846f01aa062c0de8227226a23f43f087df0fd61cd43de874d2a1a057c5ea960118e1089e0c5806308de44d43f087df0e6a089c3de950d2cb644d43f087352a1a1f7c3de8df5035e057c25d897c844f12ec46c41bd80c61c9425d88c68317018c57e8ab915a2574c0d781b5127a12ec57840d580c611bc0de88b50cf20adc34f87e10fbe1fac39a87750e521d3437a81250e4a0c943ea83fb11fa09dc3ed952725ba463414f806d031603540e8823b0e3e089c6fa83112c0205c40ba8da12506314a113c6790cd64b8c5fb8bd11f960b7c11387212a3923f65a98df916e11c965f088f519111bd60de84cb056f22d433c806308de23f448c9135064a1f543f087df0fd614141fd87350e521d3415b82770fb6549c96e918d053e062c0e8823b0e3e26046fa8311036605d437a8fcb0e4a089a4c0c1590cd64b8c5e8815f0a022f5416f949f17a51c7e89a83250faa0fec3f092e318aa2f6473a8df50b7e06cc38f42b7a5c62dcc5b58b531cea37d42f481ab056d2466335806325c62df46498c5f0a020b7c25a8c6e91fb19e423788c7226a0c943ea87e10fbe1fac1fd87350eea1ca43a688d904ee1f6ca9382a1053e01b406a823b11fa37d489e8e0112f236840ba8171250523f60ac940702be527c5ea48d996a638044a748c797c243dc4c548b580c611bc57e8af315722b445758673064a1404ae985051f9606ac0da85e915e2400457445c798fa142c28a8c62856f40045b441bd80c64b8c0de82b7194e32446518afb16f619b42f283cf18f61ef42e387d887e3041c13b82f907e224622e3cafb17be13f464387ab035e171a3dec2f920ae44843de87ce90d3041ca7c43f18e560fc439a87bd8a0a1d5ca8647ab9cf21ccc282875782b20df21e7c15f09ee1eaa15bc06308de0adc33c87bd037a1a7c3f087eb0e6a1d34a8681590eae21a4192850506fa0f3c0af8c78879f19ac2f283cf04c64ffa434c7352a1a32945f0962302ea23ca3abce5d097641b215bc06315e611bc57c85e515fa19cc97187571d7a140c15b47bd837a018c5b98b790bca2df455c92e308de44dc3ea83250a06397c2f8850516d211449268b768e770784a42441d843e391a15bc8fd1b961f542f687bc837b291439d954f10d222d433991350fc21f7c39a9057056e06f45758c5b05f2549c2f295c124ee4a8c10f8c5718b2140c2b98ef3187506f689a87e10e6a19cc971841d118e1f6ca938159043e23646248e75281a06f246cd1350fc24b8c70e42b78e6a4b8c62a8c8f15e61f6ca938e7502b2087c46c940d056d231e9718e1d15f122d603192e319262bf46528c5f0cf21794a71486980c62dcc5b58b7916fa179428084d08f7b2bdc57a962f15d11eae3ec91210fb51cee031846f0f5618bc031846f2a9e4b8c39d87e10e6a1d9c51e85e50f7a2de4a2d8c788f7b2be455c8aef2c451eaeaa792e318ba32446518afb16f631ec28085e523151d5e57e8af915de1794268473b8d3e44d433c8afc85bb0b74a8b8c8e8c5f140427b8c5088df11bc568846f24ce2d4a237d5db05da11bc57e436d988a4822082c66d1e6d018e1b693c9143604141b680632bde1d5c3d54063820a0db43ab8a3d00c6280c3de873b0f562f543178ad08f7b0db425781048f57280c25e908c8eaf0db425c81048e774c145ce87308e47067c1be46fba60a39c48ad462f8c5e22d45ed462f82be19b497190bb0f7a11245e9436d86da29122e3c4bb13110db650d836d0b8e28f408280630c5e120c3b58a3b1406313c2588a39146e057c90e462f8c5e13f451d462f820a018c07f866b25c61d9c3f090e30c5e560c25886fb27ca3df49728c668df71a4c031810525c62dc464087ab2b3e31c2317c0630cd64b8c3b387e121c618bc7be82eb0e6239545ba462f8df62bc22e3c10509760db64908a45024a0db42e384fd09ee31c4b0184c88b8f0db40318a3d143606bc31787230b8e1dac62784828c5f1a44317876b14763d7417588688c5f19ac97187670ffa1f8417590e30e621b3c6408505218d171e0d78a3b146e0d3c51c436d8b8e140c27b8105024a018c3178c9118f6312c2f984510a3e327c481924120020e748f091f3042211f42f6833f06d918be50d85c70e76140c27b86b7020a12b403187570c5e30f4630842f08a2147ca628903260a47cc63393f908f918be0d784f70d6e049433b90551bbe1f843f5825b0f6e1d3418982eb0e622314217863f0bda325419f83e72a560e747c78b7718ee37ec28f862f15ed23162818a328e77018c2f9873b04411d5e0d785c709ee0414031903518e62dcc6fd842f0e76114428f94c515e6240c98281950d2657ea391c66d25c606bc3b387fd0fc20bac82a90e30e62319a2e3c5c7148918be34986cf20020c0439145c7820a12b451e85c700c619b497187670fc241548718b6d18ce1eac34786072b3231822e3c5c700c518b60db8dfa8b8f120c39d876a82c344cc0b086ca8a1b548c3664343889e40b215ec4f71d7908ce0af905e844313dc2818c3e80c71434985810525c6171c11084b100c62f645ee8bdf17a6)) (q (ReplayFast.packedGroup 6 0x19e417694e104260c42919c503140948962f086790d5a1a7c3f092251cea287a3c0d4c50f0148c68e9842f2a564514848881b071e0e4470d52258cf21a7c3f087a325f60cfc35685e1244628943db866b289e55d427b8a2324c630f4080839d1f1e17b450e91d3085e4b0c31f4e379c6e5812911c4fd289d48764f6890f13e142c60798501112639d2681d0b11cad32c66fa8ebc98b3340c658963718b1486e2ef8a2c9b97107c52748418bc628721a0c7f71a2e100c6d594dc8447309473a40d9889e1ab433c847f0bc2477489b833f08fa036433c8e7323ba00c435685e1226e41443f087b7242e15843d180d5068200145cf8c3d073a3e3c27e884081b319e48ee8e73006241443f087b7242e15842f087a308fe018c6e58341173e001682887df0e521f8439a86790cd609dcb0288f9044651448c680d9000925a697489689b971a446e5946d0da9121e24392198722387a14cc4430cf20a62703c5e313d50a662b28e0706ee167c14c848ca41f0484a8481970ab531c692a8f3318e147e673b931124aa31c66389576a38324b48818a0e9c6f05c46fd48b39c6e22cc60c45a1a3821682863c667218d2bae32e8aea910319d444051df8cee56a2831c64920c5410600c904083af177c0eb4f218cc23c828e9c42f07cd470634892a49d733ae48ad4e2d8ade38b28dec66b2cad101622993e082b701b40ad4333866610128c8c66d23211b9634186e49c0713f470147b98bee1ee2747c6631d1d196e336865aa0c71acc8315041801a4102296c52d1e79430e13c90c28ac713fc8de43418682158c2c14cd1aa72178471b88b319a1464e7fd9003071e402a8c5d01d1c520e4480b510f8cce0a1c8874c51987a0eec053925318a132ae9e18cab289d255e4ab944e9e43199c790890286d71fe4021836aa2ff029c61f4c3b8d1e30ea8bdc6690ff211e4a66516785ea3fca8aec319062206bc29e4b3589fa2cd23b8c33f25f51196335856123ba11943b84c3b861e30ea8a4c575273d40b69248457205944ae0f68291247a16225d3c4f7174d2c6e3d1949b15424304895883b163544ae33c949b14da2a8495790c0a247140427b8b0ea223199c887d3e1218d440627e8c18a1ff114428f95ed120543de27b8a0aa1df13f44f947bb84f6431c4c5847d067e1eea863c27b131642fc6d450c19cea34325f9ce7517e542e67c785f11461424e73a89ec975b523c5f94b918a3e4a64a624ad18a02298a4abc6b10c92194c3568b912b5a255a4e1c66b0fa23af43ce864b0cee19e42c18b1c8f771a943f087a30f762c149028be925f613f44e1910317591eee35287e10f461f8c335944f23221eea4e9c66b15a2538a4dfc4fd137d27364e6896b271e274a846c501133d42263478f28a103008419a8798965313dc594507d88921454ad8506f803e0eea79ac257122e0822787c5031e1d39862808503195313dc6544e438a02140c6584cb38a0232ca583c503160d345e8e292330fed2cd659a8c1d19162eba659c5031965314e20186249187345c62945358a6a43ba0c2c185118515267218e610a923cd2836d167195a13d46764b0996123af262ac50118a93b3e58f8ebc9613193433c867526d22c248a48b3a963f19d458f4d099cea34224c0c5b31d9e139c32f8980960b13f42818b04a0d314042818cb69eff14047bf4b118a0213f4588506193ea17844fc4c25ab22488c612460b8c1616ca82fd06114c54156280850315fd40d62818bea963f19dc33c8b1e9547178c5514e478cba391a7f1c455175528ce51985e31481035634e80d48ed71dac51e4f218a3e3c827dad59717953c86af086ce9607140c27b8b029e1f13dc6604f0588b62eaa75fca430bbe2902738c65308d5397e0db94889cbb162c5da4e558d621ab45094e478cc6147caf295989c5b0d5c2c6495d8602257270ec6170771037e06f81029c0308141634df98ad6433c19593289bc7113c2b594488a1b1a4c2868de30d9937d635886ad16c5378e12b82ce9b9714ac97c460f85fe183c48a4cdd86b233726d0c35b0b1934a62f38a5298e315bc6384d1d814a09b6049826c9923197433286632456036c08e80a50346324266ec56b06c22de264ecdab0ab53266290855a992b0aa48eb4c93851a52d2648c57104163942647c6b1172d32160d781b5138132060da942298ff509c7da4c79a24a1d842ca4c77975615bc6e94c738b2a0d5c64e4c718ae2262a637c1f30b2931b6124951e98cf10cc21580aa98cb025c05381c698c715ac6e94c61823a0b2262fc693060238b262dcff7085e3afcb1f478b8bc60e7c0af878a98af008400781f498ab140c65647bb8d621eea255c44f0955314e68e8d2c98a30df42038c3c98934b442bd85d683d307a42ec4c4582ae47e423e4c3fa4c6543c1be4c3d88a20dca61dc8390cd12f5604993b0978f11e43344bb588ea19a25cec5ff0c712df6228866896f320e47d9413f858e04fc1674b7382a604f41654b6d84a208b216dd495102a0b6a5b5d15908c12da622e845f077647c42754afd801e32624c5c10113152bee29f81a109d92be61ef92ab07c52bde2d2849a95e710bc578d59b2a552bbeaf480c307492bae33185a50955069e0d380aa95a303cc8444ab981ba05b215cc2b91a5128e60df88a8931703ec01149818cc616c248cc281297523f610294ae91b3) (q (ReplayFast.packedGroup 6 0x1f9c3d893051413282450849dd94e2283422185c0939f281c6fe8a608b8319e433585c0939b15ac84449cb8cf21a7c3f0866b0bc64ddc5258a050886170647c85c128a11c1600284bb0e0925662f18a048e0b001407f8705101a25624b4c35b03e207cc42a495981b225644b4417f82fe3a424b4c96901b126fe17690e692d31ab489b86790d3e1fac3a687e10e6a19ac911957519162e024acc5e326da37f45024705800a03fc06c870512a72a346fe8a0e8e0b19e434f87e10d5a19ac2f0856123ba1c1489b492589ee34b2382c33f24c611f45cf844128a10a662f18dbc844713fc67140d98cf20364111869f0fc20a64056833f143e49945104299944219e434f87df0efe1f9c3d8870514520a6450d4223924a03645fc86790d3e1f843568222924b178406c86ad0cf21a7c8ee87e1143e2fcc49284691d7924963ba85012505212e9fe8bac81b30364420c4bb0009079e28f930281b319e434f87e70fbe1ec43bf81e701b2288450f8a1b0dc60a6419f80ad14511c165e88f6317f5036600280ff10821c1406c4841aada497c5f447059082214c377c35b18e210147f1847c83cf19e40f38bf70d5a1bba0f3c679000a03fc35681e70ddf309475e41e7aada498c19f91dd220106065778c4082fb38b45d58c72826311449f4837c825f19e406cc6ad1d7900c62f18922800b00144fc800512620014018909b05da284a018ca2b000b001448d800500621a943f5874d01b21bbc4fd40d9800a00c406c86a50fd21c143f087750e161ab433581af213655d44f5812f0d6e04c44f688bd01e656940c0921d03ce27ba098c84b06b631c40f981f110aa03bc099805f13d104be35287e1289e424c27b835b18e21ecc4f840d9a0c21ab4a2786a50fc21e8c33590ef13ea424c84d957509ee4bec4f589f1067e474c2289263117a43e492989028063279c002c6ad0d3a0b6433586790d3e1fac3f1874d01b20014135891f1266177c3e88263063205d40be817b1e8a3a0c76a90f924a5001601880050cf23232002c0310bbe001433c869f0fc204bc8588a1e825f19e434f87e90e0a1a7416c91c10cf2286c256805f1442041c097813102f655a22a3c1b1144900c601880d922062852190c56b2b0d00c606c8a2c800b036433c869f0fc61ab43358005064200c44ee908d0fa100c633c869f0fd61d3401886790d5a2fe461385012acd0c86002854701b219e434f87eb0e9a1f7c82b87e70dc21ec44a9832113ba273c4e6826327820c4431989cb05d617b49d1432192a619e434f87eb0e9a00c63779103176d001633c869f0fc21ab42f08031000a39d44924005806219e434f85e10a8e03643f5874d06420014ab48263274e457418c8311082225560d582ed298a55ba002c5e10d5a44dc002827714290c860188679064255a4232c501143d0c8601886790d3e1f843d180d917fe20ec06a40318cf21a7c2f080d90fd61d343f386e10f621ab4018891f0642098c9e0863322ba0c442f682eb05da1b343478954864319e434f87eb0e9a1f8439a8959191644da018c6790d3e1fac3a680310dde19e434f87e10f464bec19f85610d3a0b643358a0128a2110453a847c806319e434f87e10bc2036439a86ad145a44dc8358a14800b19e434f87e10f464bec33586ad0ac21f4c1908f3f00621edc90b87df0e5211945c995c50009254e4b5869d05b212b4603810701aa3c4c02f91bb1c3d151e06c86790d3e1f843d187e30d5a19ac2a389dd12d2254c79f89bf0fa1254e89b923b09fa254a4b4c6ad12d1151e34e82d901b207142a38c1d0cf21a7c2f087eb0e9a1ab437786790d3e1fac3a687e10e6a2cd489b45478d3a0b640e28547183b22cc7b945478cf21ab42f085470f772fdc75e454781b219e434f87e70f621ab42f087e10a8e4f043dd4a7581aa465c60947bb8f464bec19f85e10f6e1ab4335876717d255b443f84510756498c3dd898b06e60e7485c92c51451151e9118c1c81b319e434f87eb0e9a1f7c39490570fc219ac06c92250a8e55d453a891d1246466c217892f05be3ae449b4a758cf21a7c3ef87290fce1ec484d82eb11723ae48e28a748f670a4c9314547a44a1a7406c84cb0cf21a7c3f0866b2aea07143f4879b0d3a0b643d9892b124624840da88fb09fa31c41ad85050aa244947b68411072a151a3d9c69d05b21eca912c91f0cf21a7c3f087750fd21c1406c9225247a286c50f805f0a0203cca6392e708e604cc5118a21068e06ac28d9001143948f648f80d9244a19e434f87df0e52214c5008277095a288408395b5054622f40fe915b1451489634e84cb0d3a0b6448f91c18cf21a7c0e287e90f36289450d81b100be508c6ec8a1d224a31c2816c3591b513d8e2b281fd06ee167a53aca09125e2844ae28a74941315940fe919b0b3e280c1bb8a0881b303648e08a269ce7197c367478183fa3d8a06cc6790d5a1784912905123ba39cc3f087eb067e1edc3a6913701b240b491891d3085e54ac1ce8f8f0bda18fc12d91cd0186468c8ae91e300fe1e0436852319cea36f4524502da4762e3206cc69d05b219e48ee833f01b212b406a9231244a41443f087350d5a178489b906b0f460354a028a0481b3118c35685e1244a1a7433c8e73226e477419f88a524762e7c9199263075603ec08090c7099240b406c523ba0a21fac3a687df0e52) (ReplayFast.packedGroup 6 0x53246ad4cb1a8423d6c6a785071a5532a65598aa12c462862652cd3f17720f3c59f4ca3991223da650c3810b693246a5b8baa84871a5418785b88477090c11d8fd2991b125c3344c8b892a572a644c47b29b50c36186882294ef011453b4c87a66257fa5f3ce57273e3c124e2cbe7138a0e441ca901897cf4054710839320251afe5f38dc68a9f1afc2a74c7d864e208c1c88e691ca631f40b98eb2856f35e415b8022906f0fdc1f68e32901f203c41b8eea98fb3b0c1c88ec498e70f7c75288f6983b007c1b44c1b892a23da41dc83b1559300e2b58c9097ff328c625841b190d2fe6a728dc68e7717fca94873b29291cde2ff87368a93261c4bb841b12fd0c3618682150a912fce2ac88f697cf3cb41ca8f24938b388c1c78e24932b10ec47b498f932a271420c898e97c70f74a4a426584ca0ee25d6cd3f0a2a34825c0d3270c792cd68968ab4884f01141b34413884e104a4cac417083e265219ec65f06792c6e577807707ba45dc0be947c96030f745774aff84a608aa577c5d70bb201e48bb4ad18086037a557c04306d129de9ed836894eb007c0078102907729ac41d8a9e9423476484b931c8b8f171c63e96411911109e2138a108b8b40e481885c51f9d27e68058e1f072a3fea40dc81b13f236cc70d4a6f890a4012453ce1f114e402a533d27325723f9252acce9020e2c62515d5090d9d1d7620c875c8e831d043b9483b86963c9c41d4a119b363292504cbb9167e583c69f49f99fea0e3c70a49ef8152447a4f2c66d265d277633787d70f4e0d2c2c186551ccd104e2098ca0939f03cc2af963a9397438434f4955818a55da4a9c5030d6e488c27b8cbe818b0d6ca4b8e09007a01fc04b80c5078242b246ed575195122e62818a489147140c27b8a4c9093140c27b8b7e9083140c27b8be68f77140c5c147b798be1a4c28f95992b0a10241dd84f90eff007c0b347058d265662379c4f717e91bbe2808c028ddb140427b8cec8dd3317c293908b19ea5954055448d82be34f2212c15f181d0a662288131065a13b206cd291061e3eca03ec6930d9d001606c89f9000a01f425a8299084a036428089ec85331ab406c8299266a3af433b89ee8533001406c807d091a109414c842f13da27a44f786e30cee110c34f833f0fbe02b48e9952b0efe27dc88a909106ee437440d850502a6400214cc6ad1c0e0a646f98dbd16010a66356829915fd123600280d900fa1bbc25d86b70d5a1a9484987e088cb140c5694425908201f606c90ef01b2001423286ef0b820f0c35681250d4a513c3f087df0fd21fac2ef870b0eea1dfc3cd874d13da279c423884913e606d447d948906320c4c28283ed032602f412e86ed084a1ba4246807d13de056493c89e502be27c203ec1b5114601f40c1448da506429c078838f0de61232377c0d90d5a4184a27446581b22c1406c86ad1c0e513a16fce170529036600280d905be119438285c10f75119600282df0e0a170423286ef01b212d433c869f0fc21dd439a8a671426284453b47058dde001406c84bb0cf21a7c3f08775096a29545338a7727022902377c0d90e0a11922e0cf3301fe1bba232c0d914550b7e06c87b708ca001416f85c109761eee2808a6685bf19e434f87eb0e9a1f7c82b87e10e6a3e5c54d8a13085e0bb4b0282df0626057c55781ab298a2a123dbc46501b21c165488dfd1425170633c8e551d79119606c8c250cf2001423284bb17fa1404658446581b2306c61286790cd61a7c3f08df52ac50b8e34f87e10fc61e8c8c840d9800a036425a800501b212c4232867905c61a7c3f5874d0fc21ab43dd85c10bbe39d22e0ca150f6e2a4a03ec0f500f9119633c82e30d3e1fac3a687df20ae1f8439a80d90d5a001438284b1096a1eec2e088b911e606d454b8a0d08ca39d22e0c6790d3e1f7c39486910ffe1704506919b151d170633c869f0fd21e6c2e047bb94c2281c3dbc1b51f311c1617180d90d5a19e400284b509621c1475e85e112a51c1633c869f0fc21cd44ee446588ca41322e0c1b51d8e23ea232c5bf1bb90b8e06c86ad000a12c4171921b096a19e43dd42e38cf2001406c84b1096a287c5fb84650d5a1a7c75e87e10e6a280413b82e30ffe2bb42e042e3940222f451887d50b7e0b8a232c00501b212c461286ad0cf2119475e45c194523a8c511412f97c602245f340d9825e140409787050cf2255406c412f8e0a19e406c869f0fc21dd439a85c1025e177c9b58a79250638dc50a45c18f6e273c382867901b21a7c3f5874d0fbe1ca482b87e10eea1cd435689cb085e0b7c89b8a750b8228645088a7c8b8319e434f87df0e521f9c3d887e10e6a3ae450482ed2c0a17040af844311ba29ba53aca6d140e3ae48cd8a6493971ab44e591368f6f1edc54d812f0a02036438287b7153604bc33c89558d3e1fac3a687e10e6a322c50347b7939e1c1433c80d90d3e1fac3a687df20ae1f843db8a750d6e2bbc21782df15a2477419f952b01aa0e7458d8f8f0bda18fc12d8ddf12aa0c42577c70514ea1adc33c869f0fc21ab49184a758e0a19e406c869f0fc21dd439a86ad226e178482f8a73141e284671b9282939f1c1433c80d90d3e1f8439a89cf13bb41ac5c649cf8cf21a7c3f086ad1d7a55a44e789dd036a37ec50a81b51bf619e434f87eb0e9a4bc450c87e90f3623ec28287df0e52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc32e947b29f510ae300842f08562e3ca7d865d2266550c3654b8fa14642bc0528a638a7245aa449cb85238e3cca3f1ce1713151ea61d5857d25fd1c2e8bb870b0cd20084843470ba2ee008c44c85d52cce176a1fac3f5261d0d561aa88991d01157643f90ac89bb142426e90d120d914262c28df5289d13768ff84f309fe330a246c55d1dd50f863f186a4863f1a7c75e87e70ca21ac444987b10b3a2e3a03dc5e5154900be52883c3153616ec8fa87e10fd21c2c3ba87870f3601ec546802f19fa34f4246808923d2484c19f87a8805f298c54084450112243c0af81b511f6137401785510a12107c18f407b8fd21e6c3f087870eea1c2c8fa8f6d0bca39548bf8a69150e15448f492130112104403d839d067e0f825dbd1f508da33bc5fd8b8f2b1233da27dc6490d6213ec5db45758a0234442ba88d91725281e2808a06a2ff17940af8a868fc71f8c8bcc50109ee297a3f1c7e314161f428aed63518be147c38282ff242a56128a6c9f5225b58140af8a80a23f29447c487669bfb001488f943723ea282c5a14dfb941e179450a4b43a25a2d0c75e89071bf62a346fe89f4a25b513c4838dfb141d447e58f8d930cd61a7c3f08787162247d43b389071bf62a345078dfd164e53c458e4b118e6a00143358b110ece241c6fd8a0f13ea2e36b02901b20992c465c68bf720d62c42505c6af0d62282a881c2ed165d44065d488fb16bd43e630094fd0c7251ec01091c6975f494c8f995132989058630086912bba05825c2c60102c1058e28f8163245a39ca316cd67120e283c546862d13e913ee5c28baf09f62e4a6fdc5e51caa28546fd89fa968719d433c8b3b0c9219d433c93fb168539560da8f6c9acf39544994907945a179451340bba67a4e1449a80bb1ace2d2c5a281af2bed02ee56689070175203e5dc8b870bd2203a73ac3f114f5359e0d783130e661d143a3815f1cea1cb453595b5095a1eac68d4b558d6e359a59cc25b260d21e6b0c952716be17a45aa40559672015443c4d45942e24d46a28a7aa1c317a4527501b843e0564a064d679d7a17a485c909b124533fe8de80050eb24e146b18cd319fe357c59f8d67203617dc27f868322353bc67788dba93a3334c4e88d671852406c35590e8a1bb238c2f490b927fe27aa85cc5e9143942c6336955c894f3a949209453094e49ca856d17716f9424e76289728b7b51349f987450bda1cd42de94fe91cf2ad4473866d153d423617982f51595239e4468c872c8e2a9c3b3880311ce2ac2844c5050bda39ba830cebd0bca2aca72cc005145d203e4ad8b6721d22e1a1e2c80f078a04a472c46e387460a6c371888c9d0741a47418f7ea08711ec53a50399d4a14ec2ea50319c52405c1ca90209e3b3ba478e81271ef540b65fc853ca03730a459f82f51acd3c662b98815002a175a78bc49b098d277e27b89df182e2e9c1768b2c93bf277c17a82f92c21277e3e18ad88daf2f245a689df1a1e1b5c6a54dc193a233fc69f8bb929b230a20d4c559035233d24f1cf171b820e4478c48f99a56406c4f14849909223e4420501b820e2d42643cab10bca2a7a5fccc8717f236ea80cce2926623dea80ace291ef604b477450139a1a579a805d2b907fe18e27a9c5c71ea54016a41863a957f3a940f48021157d3fd60b280ec9f9f3ba474b81791ef53ab65628294955f45e40328fce94eb29d4557499b8fae3ab44cd4fe38bfe52547e9d47b0c753f3e21a86409edb17945494e1582ca13a2704ce151c113d4e7738f7902e23d4a751d28b07fe327664e838a9cab17944964e2786c240b241ec83d0ab518562b986152146176a6ecc7bd16a92aee55d82f905ea2d5255dcabb05e62b4a6ebc3e707ca35540658fde9b3b26a47134d0da6264cb48bf88109a0b048c0ab4c219bb239547b64907920e2f324cdd61d1ad515d64cd8d051b390cf62ba833d0b5d2ece80e8ea320410eb62bc8dd707592ce65d98c2105da2ce25acc095012e189a55fc5791c490a6e55f829a95af19fc36095c310092afe56b82f9157e2d624cdcd11133634327ccc6ab270d3e3e74a8ffa9493298c2f48a488907120c51e4f6f99f2343c20d8cb49ec738a481083932039389e713901b0726407a76acd0f0be2344a74ace951daa33fa7adc005153d3d1628083a29e7f140427b8cf28de714043794c598cda1f4475090950f3a453462c43a387462b5656a82f305ea2af2799c65d1c493c9e3558f138d62286242cc86710b13c1647185e9140a27ac527822714993bae2ed8aff0ba93b561a3834b19a53a561a4834b19692ffe8218bfe996332c429b8f531dce05dc74a43b1880a388cab883b110213b1e336866f133d3b160d881af183d3b0e2f385e519a53ace4e381b512e53a8e1c790169d070bd482a4e5587223dba719cb871616331418e8bee9c0f36a46eb8e0683d30e1c66b8ea5015207a2712d43b0ba9388e00f8d9a9c433cfc9588d6a9c37185c3684e17876e30f2504ca0919fd2e9635786b1174938562f2892d141e298c54094c9151938264998a1514d22a4ca648a869c0f19941d68da89beb1abc3588ba097471abc3588ba29b6735c47508d649b370edcab845c38a02170a1d6c3ad0bb535e69b184e89a9f276468390331a85338e3588bba94a3338c2f385e514a1338e54e85e914ad32966528d66997f343c6a58bc913be) (ReplayFast.packedGroup 6 0x153a350c28d0d41341e6798b191a0e22bc5ca46a1818a1a84913800527864cfc95f8d4318e229ac8cf93890b29350e3509227000a4afc99f93c310de28bc5588f2314d619bc35c8f6d0e7a350c6ac85ef1f7935660da8d589e47482c1b0858f0cc619747c28ea9028603b270dc95b1c351a86913800509761a842ca496994d619bc79f933f27861fc43bd8a591d562912062cf23018a0b6414a896920d92c068ac8b0092d3132428f896922b22da42179001172246ee8f891f296d317cc8dd84c692d3147c7b084e716d225a42634b698be62da42638811085a53128c9d3dd24c5440e1d79274a0db0b6414a8f23018a131c135870124c61d849e34f2380ea01cc047809903820b644654d1f93e207f45414b8f94b2179c558492589fa249258dd177103911265d28d1f1a6a112459b8d571762354c34182771e45031606284c8903f18041d9915918ae207c5c7842b001a2c6a5c7c63f22324adc1f3804515dd0ece30081f10ada53fc88183b3171d207e5c288930cba207a73dd49718ad031606282d9052a315ca4b84c6821f361c83640c5898e043c16c82950e02464c06282d9037a44941c48e1f1b2a4f7473d40c585b20a540f881f31756031441c90a11f86483c2ac9231024247349e3523181da05ac8e6854ea41f190490791cd2949464e16c82950e0209ac89293c6821f043c26351039126305621594fb2942428a087c2d9052a043c331865d0ada15ec23e91591d59043e16c82952206043c0fa9159006e011401e816d08fa197c8b781bd23fe31f2087c2d9052a07cc5d5885510720d6c33482e1021e3054a5c510385b20a54380800d03b653ec13590a1278d42568e2949f033e4a4a70ace1522391ba673187050dd218443db508f8a4e1a3c28f84f92bd64a5a710d1031751254635786b112a1234e67a83e28ec71d8c2f088d29a3713f454a41079a36041c4dd4a5594aa268a6d9c7590fa236cc3ce8e21153d3d5ea4e8ca692bb1a4c4ae4d95842258fa306d3b915f1084684783c1200202a430682109abf29ac4ee8a9e8faf39542c947a7a37a321c3eb87a7153e357c9428d6c9abf4ac45534d21a12a30a46af8d651a42354c1bb8d951d35196e5d28d6d1a4e2f246878d65169a3d5c221865a9b5b350c79f8ba500c6464c6d6834b172a2c64b128cf29eaf2f2477f8b4d28b6352a504cc291eae2822916c0631e7e46f45d287d70fa21ae43d387770e7a48b46148c09120a3002916cd43250a464e5dc8b3f2c4a34fa6c0c0ff052a444425d92d486e703e407e851f1cc6051c7c2855b0b260f5c917837299d32ae40778f3f067e3e546748ba50fa21ddc535919f08e11a8619f86a099d319bc5ca8d0719d233cc62e837702be3602350cf3f13fa285c5178a6b14f62a2417690a702be1a8265fd1bd190e2e9479f8cbf1b82353c9e687d0890f400c7fd8487232548963328da906be164a6a2cd45145d1df687d877d11b941b67b6906d131d33be27b8a8884b30964677521d8b42126a90dd4d70c45485e47b80629e233c44334521586e60eec9c180a724a613a27c1c65d0cbe3e0c677499b8cda266a74ace9527d909961328e2487ab332c5f78c1f18020f545ef47799d2a1bc45178a9f14d6467c23887790ee61e9c8908a592c6e350a87cd5f30b2601d47c250478cbe19742c9837319d63a9a46ec60111ba44ca809cb5f036a2ea26eacbbf17362e1c5dc8dd517293e066928d071e3e33625d7c51f175e13a432f80be9d33018c74a8e989a872efc6a1962516893d5e5dc82ed167d3a6674c8f5702e6051c7c04eab94d64e0453d484588a2404c93140cf819e21125adc6af0d622d6a719cc29185a2fbc6048dd518013876331857906ce11f26d7c5db0baa18648514b5d98a2226461e40bf8a3e02fa4ecc8bb0bae0b7c30b8b48817f47fc05f482194a22e949f79047237a37044ec8a6b1c661fc48cf834d1b5d20765778e1d0bb504de40e8137104127664cb89d916ba268a681c45b1a0539a69c6911c9ca739a47558e528cb709dc39e865a9a8b27f46a28a94a0df1ac47be4b698a3e36ac5b484f909ce41bc8f842e185c22e1487c865d29f547fe2aa9298a377498c28f91baa3e7197c48151dd8cda4cf43eb87a714b24bdcb1b85611ad5470635886ad178946ee6869240a1f7419c87d86cc938f34fc5dc9627167d25264e389491ef946b66a98d5919f24d942b14d179a2e471429280a7225d043ea848121032e043a60ac16b032a0684087497392e62d9c60a8c012992307a8c8cbb105da2cda4e7c93514b229ac4e78a9e931f263c3fe4fbd9f7a4b7a856c22b215e029405486192b2a1b4a836c1af1291411e77f86d69edb1ff450b82ed13f90c765178a17126a27f418e8a889e6719a498b95709457003c00686190c2e08ac1dc85da8f971f2c5154ea982d6067c0d086ce92b742bc12883030042592a4a4c95b05da25224c7c1af12690ece1d986170ba923768d686ca8a93263c2a446c78cd63af434f8e430a0223743f041a98c321b1436381a90ab53a061ac898a9cd7389c9ab4e558ff239aa70dc3b92a36386a5dbcc5f1d511c3ea6283c08c9b19ac3f88ebd0e1e1dec3268675176d3946abc8e509c2f18142eb4def86c631f42414d3d91c62a8267ec01b06d252fa67bc1470ab533be6f794b309d12fee01183b7208d224e3008893170a)) (q (ReplayFast.packedGroup 6 0x6fe58f8a0b16b502fe04084c1017e000c14a81f1018a1704a4b81bf1f222cf4228887f24c649044cd8e5d112e1b1431c863b01a231120dfc56d29f6028411540bf8102000c14a80c5017e17040df8e3722062ac45178ed304d6098c108cd870cb506fe0029103043505767c4842c817f000c14a8fc304d61c040ae93c68103000c14a80c50102456462b80bf037e10bc1088b9123765312108c42f173e084425d8af0837f03140018295010202fc62b9159037e147c2f98f91245e55c20dfc0c500060a540408bc5017f315c380826b017e12ec9e391152252444c21883e6817f07b40df84bb017e001454f86f12382294462c40bf9c8e147c8ac8daf076a02fc32f890323e2059c0499286837f29440f684bb171648b2040c003052a03140f881f301020f542178efd2c7e117c1ed851f1ec253141d381bf09d10f6e1ed821088bf10bc00f832d23a644548b9883c87ab0f54731851f1ec217cc27484e7251a3e4400f91f102ce055c049911287ab0f5459e41bf837e41941bd43db8ada30521eac4bb03e218042b6889329fe007c413845f22d6025405294a12226048c2ab81568103000c14a8701018a09ac04083d51c5a4f1c88a941b2226023c04a8093012e10c438788d287ab020425d8b3d1cc6147c7b08e470ed2139a040d27504d61c0404091b9278e0f6c0aed41b0263078c7714081a4ea15b425d876880070314040800307aa04c42978c4f000a1d648e0828d02ba46f426d415d800a129c0a98155037a552c5cd875104b6351c3ac8a95036a36140ae452f82620f540628081000614bc8de877d17ef00143ac91c109b727f450b8a2f09b62a523bec0c50102000c1ea877d17ee30b41468c751f4e180469a8155061934d682c86dd0c7d30b610681e103ca53ea5fbc601234e173485e916b105618fa3bec601236e175432e877c8a5f211463a86010a5e53f4588c639106b034421c4131818a020400188350261266e90184ed09d614c4a884897905626c2098c0c50102000c1ea88970982000ca4b815302aa0a34913813102b23e44517879f933606d422892412ae2141400e820d11f600a46f0879e93372cdc6ab90bb1761225e002860129fe0784927965f18ea054c0aa828d1f4e0c322a7c0950872528222fd0a328c608aa1eac0c50102000c13583d509f6001499f8a2f153e470422f9263067e346c4cd44fb89f609ac1d78b110a9e3b4c22f8c2918022b946168c0916ce30d422182770d061ac4b15445fa37a3b4c643889708bd2c4627d83af04d6153c58f869f0fc22c445fb89071f962802588c26b1622225e3588d8d04c628522a7c4512ae2055400e91590f5913ee1358a5109f6332c2a791bd1c663754358911f0fa22a7c39587771f021f768cd89fc89f72c7c34f84fb0fc11eb6106875089f719ac528826b0a9e3e2488f92a309f636341318a008a9f498c0a9815523064bbc106854e87ab03140408003113e001499f91c107aa17045358ed30cde1d9c3d6865b000a2b946168c35278230c232dc00523824cfc22fcf6d110606d48c894d087ab09ac22f80051996470499f826b14d60f543378d5911063db222fc45124c60a640a9815525de153c106951f003a225a216cb8f0836343c77f8bc91ab619bc837441b971e098c54a81b50fba0c647b7841b0e8a19bc9518b868007133409285430a3e12ec22f85f3000a196c216842f09f24a3469a83ff06c63a548138eef205e3c941fb8191000534d62178e4724d5196e0a994c488bf12ec22f865b02c6018c68fc00514d614040028a9f0696470499f899a8cb709ac28f8153298a590c36e820f1a85117e28f8e63113e196c146817d0b1e117c32e8e148cb7147c05f81530cbe5314b2184e707fa10ec31196488103196c0408d3512b7256c00281bd2a96402c68f8d4795ca30b45318c0897372efc5668b9b14c70ddcad0495b8c0253f431c9471239a03448d18a6285fb2cf43008b850cba53ec2ea895b22d6101c17e8539004202941154d358cb62f1659e8b9f8c023fdc17043b39a6a2cdc4578d5681030204062865b07662cf60028e36876718041d98c4d29fe493c1968e1b106b170426046a18d422f12040c65b010238da350cd47115e35aa040c0050c0215b4a7f81e1010210bc14694a10c7e313485e91cd106a47ec0b5830c8103180492794ff0ada256c8b5951b0101196e3508b3d174a321c32d92bf089228bc6438b9e974728bc95f8c87174a2e7e54f866d036a3db232dcb3d0d42031425d865b145e3cfc8de8c87174a1ae439e8dac967b1a8459e8b43963e282c6fa869f0fc21cd45d18b431d7a2e7c8358b2896871adc5a14df5920e55b475e4ba3963e1a7c3f5874d0fc21cd46fa8ebd173e26fc8774b5b94a2228c75e4b3d963e031435084bb16b633c45d18b3d120e3b3a59ecba319e21a7c75e87e11bf61cd459e917f2c0a27ea59ed12d16792d6e335869f0fc23c8c5ad86f3120e1d9a791c69f0fc21cd46fa917914163af26facdfb0bca45325c5cb1f1cc22dfe34f8ebd0fc21abc32886b11bea1e8c5c5801316fd38de5178d1f93fa2a9c50b88af1511086e0f68005163e15b46d7839d0d3e1f843c39281163e1a7c3f0878704362a1c549904914f1086e58f869f0fc21cd43ba8b1f18d6086c0da8d1f14c227cc5068e37121d356621b8bff04c63f9a6a1c15302aa) (q (ReplayFast.packedGroup 6 0x184422c94ff249e0bb42dc43818396000c194c005064715cc308845928110bb6108825185da094429a830285db0e043088bc30ae61a446df84a11cae40a40f9922484230e0430883228397072c0028ab10396001451780030396345c002826b04c60bf42588aed05b24afc10841cb8cb6072c1768eff1ada2d345e48c351106587a176c1cb00060bb40e58a2f0cb6072c665841b0cb6072c0018aed0d022e8c1a742eda86e38da0e5c2ed13f619e40e542ed80062bb432d826b0006282c176944f23ea55b425882d929d90bb632d8a0b000611fc2f2862d05da27cc4fb89e7036a19d463542ed8cd619e482887e10fbe1fac3ba87870e521d341768a011446289450f8a2910a209dc0af94c9088a243c0fe92130fa603d4078832913910bb6131831906220bb40da8a0c8c5b12c431686818ada55ac73591b88cb7000c29291c5225e024c3fb88d704d612d416c8069278d158e59b8c1f19f219bc2254557976258245e48bb916ce06d4990453188962d2a224cd53167e34fc0af83b3185110c628184f719890e9e6b18bb91a7e334c0af839f1eb1043e3328e5a8007000c5a3810f000610c42988449267e0e9a298c68f000a184422c80050ae60db222fca0b289d10c608780030d1e10c400291c1267e117c731851f1722423c94b911d05d6067c48184eb07ae14a48de8a2f14d62ac428094d08a53198c7b0859288bf10c40028ab1000a29ac3378f3f267e470451789fd0896285a087c10f168e000a087c10f0892117c001868f04d614a4228887f1a8a03fc931852f2b3e21146c0911102aa4b143a8929f002a1b32297c87f0ad6389c5be4529821e112422f933f0a522a7c33680be8a534cfc6a2826b238217045178ab104c64afc26dc43717fe362a087c4bb08be1124001868f21fe09ac16c8ab1267e47046778a2f04c6043a22fc00508931bd40014431a73614a430893a306060944aa94427884e2b345858b2b02be4dccab044278ac62e1c66c8bef115e3312212c00512d10ef66838c00869f0d3c5d843b3836a1cca1d5c1b521250d3e1d98c1e837f2c7c0df834f075609dc5af901311e50d3e4928add069e2cba1d5c3ab0d3e1f7c394829f03fa23d461143ab983235444408ba8837f249458f81bf07562b741a7cb27069e2c721d5c69f0fbe1ca41d583bd180e0bb45cc43bd8fd21e6c3f087870a0e449c88082ed08490eae69c8ba12336303a0dfce21183105760ae8b210d022d120aec6830d0a3492001c4310006199c0ae83bd0892109c1d594bd218e06fa224c0031e42109e59e83bd800619843d7826b0cce0de414182891e7906fe8de8bf682bb0ef40ae8005199647042188a9f23ba018a0aec3bd0862000c333866106f21ebc0df842702ba09ac330959f1e79109e14384fb05b106fe1de80030f5e10c452881bf19962e8c22443bd80063c8459e80031e4238dc213843100061ebc79083bc884f117c21880030f5e09ac13d8f210cc242b433383790cca109c1458f3c884f11f44ec8e7b084d117e21880030f5e294479082d909762e2c71b443180060a241ee442da4be25521eec6650b1d0f6e1968f9080c3292434f87e10eea4a0c53991171495000e001806087ab29ec1bb8a44874f00148e08a6b0cde136a17eced314d619bc32d42e1922e08320e5c69f0fbe1ca41d341a99912164a091cf3d03c2235c577406180c21302062c00516961a8461840038006018407f84c880c3048c06280030352147c03085f3000a072c2638cf7085e06f41b18f8e839712ec23d8ea3090e06f2030c0030352048c03081bd175e058c68f406184d606a428f80c5000612ec1be9253014a01840e541a980060a4c0d4800305fa03fc09180ef037a0b842178ff72c7e33dc30086c527710b8617080050ef10ef65288b8a8353000c17e80ff024606f468f800305fa03f407c80ff018a048c1de88d50e1609ac55c8139028e06a457781e11e790ef655c803b14a20d8c5c58e9885fb000c149800305fa0f54af48ff72c7e51c48e4860107790f5600180ef04d6086c0019197018a0f5438d81e111ae175a17ec00301de0bf4170821a85fb000c062812304d60f54077821b037a465c17e9501194641d424343d58cc619741bc8f3c85fb06f42ed85d50c324ae41159183090d048e00182fd01fa03fc07c83d505260dcc09183db085e3bf467b8f85074a1f5c8e486c50c7d0f6e091800500060bf41ea829306e603fc99f8ce90b290f5600182fd01f203fc07e8123167a391c14990f9208e45ea1d3ca2d142a2a948cd89fa85fb000c17e829318e2131a17ec00301de048c10d851f098e03840808293191243e210dc0050639048e0018293244d03161478002817f285c35884da8103354c0da8c28800703140018295010202fc10d91bd05fa2fdc8ac8601103e31d45808531006e048c0ab85cd105642f431f42fd83da05746fe8ed31b261e9a0aec2fd02ba38ca17ecf8914a22c7c6c98ebc8437456410d82fd12b61144931957107ae190483291cd00ca42f468242fda3260bf210dcc5722b207b410d81bd07120e9c22892632ae20cfc1d78005267e470468d8d20874f315c1c4826b0e0207b49e39113012a09ac9e39115037a375c19f8b43190e2e9495f8d20843707b48c9821b000a470454f8ccb0cda36ca10dc26b18ae456438093c7006e0f740fa80191635) (ReplayFast.packedGroup 6 0x1a4c13c8475224a4c74031932911ee45840048cf480ef016c216915918ae05a41d5807700060e0423095470f6d0e0602d8fc30006317c216915902ce1a4c1d581690a4e09e423a9125263a0e02216c16900ee0e9c21683ab00b605a42938eb9098e114c23a845519220e14892808f132a215a1d3c61129fd05a6264816900b6000c349827922b20e9cb1a90f10af90e9e1d3805b02d2456462b80030756143423043a789aa000c62f805b02d245640b38c570d260eac13c8fc30f6e118423a916f074d13561d5816900b6315c8ac866300ee000c26a850d1de6118226ac3ab0cc6000c349827909aa2df426344d580b63f0c0b483ab0cc601dc0018c5f22b2059c62b84d508c2177423a838d074f44941c0c06317e631f20b4c3ab00b6000c349866318be03940f8828d0cc609e439086df0415016e26480770756000c0b49257098e149c62f86632a8a0e04349845308a211d4a56962d26524f0c031838505561d943678a9b178223dc1ef805b1146513c1d38aad156229642b0875c82d305a42644623849e472c3204617a7862294a27886e82d30eac001838102d2131c286cc5f0d2611d4a5f80632bf231cc2a98cf505fe1b3a0b4c0030d260eac62f838124ae09e428687fb16d24edc0b484c7070211d40318617049e22b4320461797e623dc36e8c7c8a1b131c00183ab07022944349866318be039403b827908a6114422a86170a1a4f0c17588a3289e2a7c33683228c2f175c515881c8a6b000c13c85310a69174e001869321d6509c29a43f387e655c40b380a7077516e62ab853904d20274476457d851a51721d5c3ab098d158e02291608aaf024c9aa45358006495c155891488471a4c167914b0d9d0eae264842300061a4c13c847d27ae495c1d582ab21d62454298c015284d0eae3b083ab0a4e48342d9860706290eae001869304f21fe43b0842318be19a41d5857d2bf6460c4818d9506290eae00186932cba1d441d5826a89bf09a4061830c89b7509c262d4550d99108e00182790d2619a42b8928f2ca6108c264445990de2164a274423800609e434986690ada108c3db842d885a131a211c00304f21a4c33484230b16111623e84c6884716542118761088a521c3a8444580061a4c13c87fb0b2a19a42b7856d1b2a4bbc3078c5f02d602ac21a864123c60c32211c5950ec20c521a7c09d0c4501de001869304f22054211834f00ee198c390442380061a4c87d4415a736137cabe43ab8c023fdc5c24229a1420c5203bc00304f20d3c33188150d260eac03b81db2146456485780a5093e0b3a03bc003069e01dc22884c518be1c1428f85d32b0901de001834f0756205403b8693215a003400e80210452118423a84c9000637b43498c5f1d46428403188f719ea2e1418a43ab80ee000c349838103b63d8485643818cc6164c1a8c475098d0d3e34995191dee186448a4345886e485a194c2731bee084c7064323955a28bc55886ad29a10c56135875085fb3a8444e8c310e8a072a178d0b92c3207f461142efacb228ba176cf7d15290a2e07c80fd0045099ea808266806700cc93788f684cf0e342ec421198ca42120e5c313036a2a5209ac1dd23c904ae30c8617015502ce33782631cce49c41ca8e108007000c34880b30a561b3c88e819f24f102ce09580b3000612d409a93c3000a4afc0e593050ffe14142588a09037a29ac3ac89dc8257000cb0180030166072c9fb812b0995072e59e81358166072c001412b8166000c256812b188e0842095c009011e026404d81351d824694883800505b20c0c455889b110e04ac42142118166456c108425196ce3df45d842118006113c348837901663aa425682d9038a072c002834f042207141d58f3902be2a22108cb67177e2b340da878083971a4446e8f5d0c02092c31d415b8cf209dc96c40b38006072c059815b064600148e087631dfe30d46b2866d1efa356c256826682b7056c05981cb00060a2c1288b4d179230d410882679dfe425425a86d684a3000c0e5815b0ad61a44002861108b253fc12885b882b702cc0e5800302b60ca461a415b8166072c001815b064600148e087631ae23bfc5e48ce11aca19b42b08f7d1ab61fdc25690950bda343c3c58d4a8423356c1d9815902be1b546a5415b8166000c0e5815b000a2ac20adc56b0d22184422c924f042216e2059c381145e099c1e1838105da000c0e583230ec6470417e8557088a46f476985310ece1ae43a287c90e22098c2258563110a2cfc58c81b5062a587475092710c660bbc1788351068a07bc20a84230166056c8f4444589620b640e28d911ee606bc4a442fd800647142569095096a0bac8de8f3f131d099e00181cb05da0c8c1c08267186230a45f785032c3a0d245ef426785da0e04761800303960c8c8e082671996155c17e91bd0fa214c43ce844b16162cfcab08b1885fb000c0e5838105da099c191869105fa14ac64588c109550bf617e866d0102271a17ed1c11d86098c66587670f922ffc31a42679d861fdc25690950bda184437891bd2786099a176c381145e0e0417681cb0006098c26d844505fa0a2e2b5925512220a2cac3444580064714256909505d63cfc99f844489b7098c1c082ed0a6a098c1358ccb19be470426d453599be000c8e284ad05d61bc4222d1c120e2106e3378a6a85db072c2b580030d22)))) (q (q (ReplayFast.packedGroup 6 0x3fc68c82fd03ee1a4c09c922b08ba13040a391bd01de1c148ae8163298a0d9c2f68a510076104474c830119664e9c7bf4301863e192415cd2df05710bfeac180ff0d260bfc94a86cd284e3e6c87542ff85a209e48a7922b1f36515217ec169000609e402d82d112ba1a4c17e90f103e24b240f9914f284e026c05481110da62eac7c2959508ba19a217ec00300b605a4ac18d1901f2163c119c1e51f0a026c10541df9f0a3ca20b4c00304f21a4c02d82d104d602ce165814105a24f1a051c58b1ca901f60a08475242d016e03e83ab00b6000caf1800300b601f405180b303be2054aa3823305fa016c03e8003016608cc0ef81688467000c13580a3016601f4102805b04f24524256898b038a01d4039885310d6098c74341df8d2609e42b5832101be2b440f98592825f1b34367848f002902ce05981df099502ce05981df025d02ce0ef8003014601f402d8279251e110422b881504d60e9c9e18f2f05763a3c73b886b0996026404781c1238a4a545fc85c3105e2094059882883bf000c03e80a3040a016c22782ff0a69028e051805b000601f434981df27ee4c1430382330cc615ac8c08041008a1d5426541df80b601f405182ff0006580c18081df15361a4c13c828d058e0bac19143018006028c03e805b0ad609e4146943520550bfe001869304f20c8422791810202114a17ed1f51536117c17f412f80fa05a402d40a3825e01f402d80a327ee132a119d449094238ba051c05b00fa04bc05181690995077e2b98611281105a6b0187f7238a1844175816195360c8a097c00300b601f413c93010aee452409781011316023ca439107051e23fa097c00300b601f413c93010d26495cb0183f50846168415684ab0d9216ca051cf2f00fb016c0018693014604bc03e81ed03b24b2487894270136029430791c5242214ac0b5843f04f231dc6e9811722aa584a03ec003025e028c02d869302c2183c105931921d6495c155848f00f905860b0812f0146016c0b480ef26325154a1391c5242214ac8fa8e0905fe282c32641698006028c02d86930ba6495c155848f0d9d0586001812f01461a4c0b0931909b5058685a85d2825f028c02d80030d2609e4980844f03ca14c426240a381460a4c051828f232e1c6a051c00303be183c09790a303da016c46f83550d2609e4180915918ae059c21182eb0682028c09a845723ea05843ac82fd1b8105869e191f502c23094a27416182d21ce2051c05b00061a4c0b08601281a53f4365825b0a0a028c11989728147028c1a7c91f102628921a0c0030d2609e43fb8601026a124c14682ca86030d54265805b0006578c097805b03be1fdc300800306aa0d3c9e18efd11a211620b4ccd1289d04be097805b0006580c0ef83550d2609e40b484cb0fee10bc300860c82d30d54097805b0006580c92b81df0c1e237c13c81611a06108c156830127863e5c1a08a59235a05a451743419f2e32aa180c623060253745fc843510323ac2180d0bd0483156432042298d4a513c3f4824126d904be02d80032c06077ca30860f11be0d5409784cb0fee149421786012002325c4dc412f86aa132c001805b2c06077c1aa88df24ae47141568229025e0bfe51782339512285c53594d9126908a67588009296904be8e282eb0a4a058434984350ab606ac39c8229025e36e2114c6630b4224e2097d4490b26110419f8f010eea1e1c235812f17ea2d5c1198bfc83bf08a40f683550006016c13c82ff18ae0c041a0843f25fe50dc0ef87a8887f382465f91f50a110d0662f87f70682186489280632252235467a8c72860308a417f8c5722b207b41aa800300b609e43fa843f25fe14ac211956506024c5c0b384ee887f294413584dd145e596474a8fe085ff08a400182ff00b50d3e13c8c770a1a374a17fc69304f20a3416382cb05fe126408b94350d9631dc2b6834e845308a413595f90ea108a62ae8a5100b6580c1aa822923ea117c5d289cf1a9d08a6001805b2c06495c13c87f7238a14941a082ad087e07a492d8663145608a22aec3550b1e15b402d8341099514363499613022e05ac18082ce86ab016c2278aed000609e4980869306aa237c0b596130a1a077c2ae81f518ae04d485f81608abb51842568003122231dc047948708721902286c0030c1e113c13c930124ae108c2d082ad24b61b24216d40b0c750d5602d844f000609e4980835503be10b40fa8453a17e4f7a216c05b089e000c13c930107c3162c23e435584d6016c227847d0ec21d4202dc05b05260d5426343ab8c0e20fc8ad435580060eac02d827901f604041f08c71051e54f4264800304f21a4c1aa8efd0046081428690ea87c3016c08080fb00060eac307869304f20f845ae8453260a1cc43038afd060210b4102898b212e023c29c826909ab154c31f445380b6000c34983ab0c1e10b4105847721d510b600182790d26016c07d828f28b90f8608080fb0aba2e121d5c3ab098d0c8e8de83e11e7e0c8a1d5c4c9000609e4349805b08ee19a423d810101f6465c1d58573258a4a3c61d8a9b1422018c233886b10a64e9c43743ab80b603ec0018c5f023a11dc3498279051e48aa1c0c017003611820e5c1c117f220620b4d1bd1f121d9c3a2879703960bac9ba807c80ef315c5b5405b899205a402d83ab085a01dc2638c570a4e000c8458c5f0cc6) (ReplayFast.packedGroup 6 0x10c479793d1153e28bc33680b38fb2415c4fe8ab5166a20b203ec29505b200bc79788a31646526425d8ebd117a34f478288c3064901de03e802f0d3601dc059813506d606fc017888d060a0a3c74a8fea837f00bc59183050d360dac01d80ef117a3c9c1478feb1d1206fc75e8caf20aa3dfc1e88881140906fe35b806082c332bc8348cb303ae390a09ac02f0d3601dc03e80b3026a518c0ef800f008614a490a4135805e1a6c03e856d22f63132059c10116fa45dc5ae40a386c602ca03ec02f00ee0a5403e80a3060a0b64091c36302c102ce017869b22de06f40aa918a814701dc14a807d005e0c1434d80a3000a4cf4378888d0166518c0ef800f1f2255c42208529067e0014a4d80c59cce29aa059c26b02120bbc6b98fdc8147227c14a407d85b200bc34d84bb24c62df422887f92ae20fcc79983b50ada13ec588863a80ef01dc03e802f0d3602cc05184c701fa03148bb82b8814701f4077826b084a028c07e814d0245028e528826b005e526416c882101462c22059c07d01fe0404077802f0d36086c8bb84770cd101de03e802f0d3601dc0808f85178e164a03ec16d005e0a5403e8135005e1a6c03b80b3292e482c1b0802305c24d4a059c07d052a05b401780b3026b04d4017830505b2058634d8155037a053e8b788bd231504d6182833f25de04d44468cb0826b52640df8f051146270a059c02f0d3602cc017869b292e482c1b0802308ea4b2a03ec295005e04d40b0807d029e03160028cff14d6461c21380c4829f00bc18282d902da1a6c118857904ce06f41b188bd23163d5488a814f10e908c633494690bb50586017869b00fa01de03b8b3c826b00bc34d813502c2084403e8231057319a42308f9b11323892118c2110af617447e94211a0ce40120b0c02f14a201f473088e716462dfa09ac02f0d3601f4059c07728c608c203ed4030529016e04c805a80ef15b43eb405b811e026c04e9309220e1d42017c02f0756016c0018077005e518408a8faf05a212c4307827912ba1a4c86192d1261248ac0f2845729f6243448b807d08662be203ec00300b60b44017807709623ebc86185c904f20454349922b2b064b440f294fb08ae12d448b80ef08823e5c8fa93c300fa56cc535407da3ea4f0c3264077805e0eac001805b005e01dc059807d22b21a4c13c82d10c1e4b2416581352b3e130209ac51f0be61edc725900080fb000c349805b005e01dcac1827905a22574929807d01fe130203ed1d10a3e17cc27c8147200101de02d802f016601dc0b080030d2609e4168860f25920b2c62b915912ba05042dc86cb0c020e3409a846100fa481c9e3416180061a4c13c87fb276e0b4430792c90596315c8ac84bb02821184031912903ba04d447b842b170901de001827900b60b44349958305fe01da059c161052602ca0b4d00109f102ce02d80030d2609e4168802f0c1e05849648b73123225740b380b32232232a059c69304f20b4405941618006016cac180ff0982016c001958301fe00bc307816104160bfc1b9946282c3000c02d82d104f2560c349807782720b2a017c05b005e01dc0018faf022a12d410282d104f2058410882bb03ea03f4022815718ca37240b48062842300bc02d807702c2000c13c91491f5e0814ac1828b011e03e468c9097096a052ca928063087a05a657b88f682c3000c13c802f00b601dc7d788152a8e045425a82d109624a3c797844108ae0aec74793c323ea39dc8d2815701de56cc47588a111d2238445b866b1d3501de001869300b600bc0b0807702d21ba4260416981fe567c297926280ef0584149807681471bcca768cf080ef05840b482bb005e000c02d869304f2084400a85a30b5618449dc82b900ee05a4017800304f2016c0b082bb0422005434982d10b4616ac30893b905720e049e184410c36081c4ae858d01460cfc088914f02ae3abc8ba8a39137247d49888e67262232ac53542b985760ae48b0803d008a0f9425d8344857339742c6421185a21a4c48a86cb252a055c2aa821082d305a4149816082d3000c02d82d10d2624640b0802f04f205a40518c5708c20ae400491808573000c13c802f00b60b44349891902d205840518c5708c209ac86b93c6814715ac051858c82d3000c0b0802f0d2605a400c800903ea15ac6fc858c82d3000c02d82d104f2058473d802f0d26246499486630aee2b1423e4161805e000c02d82d12b06346407c826b02c205a41028301118d05a6001805b05a2560c13c813920550586001805b05a21a4c15c827912ba00bcac182fd040a03fc18f828b23b20ce407c8d19061e395419e861b0a721b3c175870b02d2058218fc09d070214e429886ca8573000c02d82d104d60ae4180c86b29da214a15cc05b005e000cac180ff05a209e468c80f902d20bf42938207040a2574349830f0e160a2c72a93c300c64c7419c833d0bda2a6c8de80ef029623dc2338cf522f220ec15c86c685fb000c02d82d104d63cf20b4c693251e15ac3eb8593082a475c37494f325aa56dc4e6402f82d2000c349827900b60b4408a922b08ae12c486185c9096a47d47d7958301de245c0fb848f00c61b2c2f6802f190e2e946af402fa3ea00bc3268649063d00be4838dfb005e438c03d8a9882d3000c0b482fd21e20764b2842fd8006016c0b482ff05a209e44ae958324a6)) (q (ReplayFast.packedGroup 6 0x29447cb85e9140a27aca938f93043e525452940b3a26a1f7c33986ab017e3af45288f97141e27d417c80b2810328643588080814700bc05d80a3226a22f43f083250e6a141406090551146062c50340c1805e22f489a87df0962228c91987bd08ca426c48d40bf9e1e1eec62a87bd160d02ee05184d108fe22f433986ab226a1f5419287e10fd60fec39a874d01762d5485c85e921ba049450289eb04ba09840ad8d970fb502ee5288005141e27d4059d1350fbe1ca43f087350faa0c941fd862b0ce616ec7c982772a4e0a7c0fc87268147028c66684ad20d1028e50c86b11a7a020675e807d8cf227fa03bc959142500ee03b80a3010200ec03e86f1005e22349e89647237a4fd488d85ed0fca141418286f1237a4f4401796470d721cf413a83631d2a3fe41438ee5142e0b940bb81711d2603047ba4081814601f403b803b04ea00bc0408ccb097602ca040c02f111a4f449fa9647016612ec05d866d167e2ee4614844901021eaa05dc6b90fca094439e850528421d5c17240b3911a0c149e8964705b2363c407810713fa39d449a40a387ba00ea03ec02f00ee2ad2009d1350fc21dd435b8a490026172c32a8a4b08e20d345394077805e00ec33280610146199c13a866100ee01f40598005060a09f413d913509a21f843ef87eb1e8a41547bf8c551cc21e8c394874d1b3642a49ff828b042622e42c484691d9502ce8348b23016501f6002802f060a22f4720807d2a020d8c0de8bb32316180c7f940a380c201dc017803b04f619943308667000a12ec0de80a300fa2c8c05d86ab0d3e3af43ef8b0504621ef44a9407d94a201f472040bb9a7a333434f8ebd0fc2194435887a317764bdc5c440a39646083405d80bf0146134205fc69f0fd61d3418288bd1f423eec109831105e102ee69e8ccd01673c4c75e40a39146333458282310f7a4dea03ed0910e6d01de16c802f060a22f47f9403b805e00ec00e807701ae1bc4b23807d01f20c144468295017602cc8de93d122ca1f443bb80a3111a0c140de82e7017e52547ad8a6b120a29ea05fce9503c251ec7dc8213037d028e017888d060a028a059c02f0076002c06b80770de2591c182888d0176007c7978f8b0cc615b47c88e59267a00bc3788ab502ba223405984e70a0a106c3f240b3ac8e0ef433780b2817709ac1778b8f1b12099a03ec07d01b600bc05d93d122ca03f205dc02f05b20c1406d888d1e1a23e405f8f2f1a8a02ec51740d780ee00ec0178b23026a03e40028295029a048c2b981cd292a17fc10f815501ae077a0e6ca5103ad048e03b803b029a04d407c8295005e0c140914155803e007471285d7238e5284115414d8076001403b90a5189904d603b84c680271a7c2e587e10f4629cc0098a4a817f536c626407d85b20a5203bc03b0016007c01780fb08aa0a5423e82d90976050c0aa815306ce03b40ac8061017e3cbc34d86690ada3e4472c879f167901869138004807700bc03b807d0076018409a8f2f029906fe1b18e951fb10536446830506c63a540a68fea826b00bc08f810300863cbc9e880fda37a0c1416c888d13a23fac7869507069a2952030c03b00fa03bc03b8597005e2c8c26380fd000a16ec91381bf00c23d1482a8f7f1cc21a7c3ea83250fc21fac28283fb0e6a1d3412f8311039a098c50387272a410186002802f01de489c5918061026906fe8348d3d164619ac34f87e10eea1d9c358865308da2e5a01dc07d00ee00bc07f811f007606fc10d8ab5142e4f44b23830505b222347868d8f2a0e140c4fe87bd0fb1086e03b807d00760404187821a8463140cb05421b987a114400287e31c463c640f586eb290906fe91388e506b23142083c43127ea52640df866d0fb21ca40838b2120fa2caa083c27705f20f3c08382a0837f52646528b3f1a7e2eb432282f902be136201dc07700fa05b40df80ff01de00bc18e800516460b6401d821b292a087c59194990d3e1f843f587350e9a08c475e8849160508c618288bd1a7a21e47a48e8902e60c4a10dc3052932294475e89df1fe506fe03e80ff01de537c10d407d80ee00bc14a807d037e3cbc11882b885cf0d8c74a8f9e857346f4378964727a21f443bb81bd1d562962133d071145d08c6591800501ae075ca4a821f03bf04d482a8f7f0d3e1f8439a904d140d04d6591813483af2c8c0eb8f451f1241a482a8cb31efe0c944798263254e141491b41d796461a7c2688ca90fc1035e0028573060a22f469e8a510bfe52540f0836306da197c06b410b8bfe15cc31d80a11f462e7206bc00514a2525410f95290c56292435b85bb05b204942cb81bd21221a9419287d5028605543f087eb0a0a0fec02589e30e6a1dd43a684e90322035c43c815906260c441738239017217ec3e087c50dfa1bdc08588951e3e223a0dfc07d005e01dca4c8e611e5e46f40df93d1016628ba0dfc077052a01f47978e6102da00bc5918b7f000a0b6452885ff2a5234d483d815302aa37ba03ec29505b201dc017807d0976498c2289571037e02fc79783db292a460c2b983b50a9e08aa05fc88d060a09ac1778b8f1b1202fa0dfc29505b201dc03e84510762498c01784bb16461a7c3ef90571e5e0d9c0df8135160a33343de960c837f498c8c18005117a34f452890df292a141411580a5187d04d675e84d11e2501f6017949900fa) (q (ReplayFast.packedGroup 6 0x55c419f801d091a160a118c4f709fa29fa10dc4d10bca27ea0e7c421249a17b487240bba26a1f8439a83071ffa549a030c1b52c2900ee34e857f0006004c0f6803b00c202ec2c28ccd160a2fa42a28a4e817715fc05d41a5883a549a077c34b0111018600981ed20c6001401d869d005e03bc5288585039e2c34030867909ee1a7c66387e10f4606920e7c01303da03bc5288585000a44d43f087a304fe228c0d2c1ed0b120cfc62b81df08a2567c25d92632256051424380d481df00ec00981ed20c6001434e802f017603bc586913720d213dc8688cc719b648045f140ef802607b489a84d10fc21e8c2c48293067e08c493188a281771a7401788e3226a1f8439a80ba80c32c3483491368077004c0f685e90a061612009c69d006201840598beb002633240da802f19aa574c5c14013806201840598beb0d3a00bc66a803b226a1fac3a6801318aa08944c881af289a1eea009c03100c202cc34e802f19aa13447cb80b30062018434e802f19aa00ec5f584d101de32b4256801281df02cc01880610d3a00bc66a803b226a1f843ba81a519724a0cad280ef2b0626420d2c03b016600c4030869d005e335433984b5034a26443518cc08167140c01880610d3a00bc10d80b309a2348c33b81cf1d79086e01d869d005e02cc0308031144e34f4009c67300c200c45398a0f2b46086c112958301de004a059c0b3053200c403082f0853301840188c55053202ce1758061006202cc17182f1853212b490242e380c200c462a82998d3a00bc2688aa080771a74018806110c200ea059c0b300c200c41718299044a12b4459869d005e00c41788aa085c70b8c34e802f016601840188a8d154206d4178d5d3141d0b8e34e802f00c200c414c84b5034a29245508a8124f624b20d2c27925fe15cc0d242998d3a219c01d41cf8d56338a0bacf9316bd02ce0188a2700c31a7401780b314b605d40e78061044a02cc2688a1d140a574c0d78298839f0b8c7c4869d005e0bc426881ce85e31a7401780311a7a44d43f5874d05c602cc85c8a052c024382175c0311f2d0b8e05981750d3a00bc1188cb720d22e243588df313a632f425a8998846309fc268417581661a7401780311a7a42e489a87eb0e9a00c45028a5105e644f459c87d48167140c2f482e306924b8c6de406185d608c405982fd0cf21a7c3f087eb0e6a1d3434e800305e20bd4189817500c10bf634e8003161a2c1482a913509761fac55d94d5127d02ce34e802f05d602cc178c8db0d3a00ea059c4d1226a1f8439a8031016508c61758ad304622fc489a82f10fbe3dfc6ec884085e342e426842eb8a0617a434e84d100060202173c21f13790b8e33582e30c96192479b42e5a26a1f9c37087b10abe0044995838f0b6d0ae63b892628533140c491427f8a0222e2091c577024509d623f91de84e712fc0174267880a3f12130c0a92c9d097e33d87b884a31dfc781423398da0b3a02dc00900b508c634e802e8453353473e8bca844717d456141cf952e296c0e78a6c816702ec059421b919a24b205fc4ff068e02fa080c10114b5045e08b922a83f3179c50e41df8a3a0ed492041d795864ed40e6c5ed29e906fe5108a7d14e245a447d40bf8cd602fc3f0869f0c924dc205fc775017d069634c88c1099d062e32e8665058e056c088823282c302a4876415d84e60ca46f4415b8cc657f207ec45101fa2df20aac2231a2105360ab8115098104d6247855a824709fcadb4109834a0df2083c69909464962080c5e7156501de3f386e10fc21d3c03b40fda3fa35e206bd3f1200103061d784212a762d6420180f6817f39c43b340778f8e18c41ce85ed249d01864f58a5b0fb62812018cf2f0d3a00bc030803100ee163a018c5950062489c060867301ae02fc89a87e10eea040434e802f01f9040634e802f29360cfc85283db0202115cab841018d8e4ddc0448a4d0bc62a1206bc7610062018413c869d062a4104105809b012a02a426386990ff20e1c06b835f02fa01fc6b084cb0a36154c1d240d78d3a00bc0b0931109a103060188761244e030434e802f01ae03f662d84ca81af1a74017949b20d2035a060c69d005e526c18a93430d4a07dc4ab87e10fce1bbc8608d090f6215d42f7867526cd02fe34e8031098d01de2b8856f05a2560c68c80f9051608cc72840318062239403080312416040407d8c4d044a31c434e90a10b263e14119885910fe185c18a403180c209e407e81090182489c0308359067e089463882790062134445184510532480c7c892412ae2141400e832505d601dc34c8c7f059d01de26891350fce1d6c08382f3246500c606091350fd21e6c9138061044a1d841b0833f0d5631c413c86b710b228cc03b80310d324c042b88f851d02045c1fa84ad25f207149b6850517f208a49258960806328cc89a87df20ae1f9c3ad80bf1c32574c28281ab12ca4db42ad84110736017c0188930821303049138061044a1d8463883590d5609e434e802f04d647e408484d10ea2228c2288c51094e0a6492b9203118a547c04a80a923c2488c21d881117f224ac8fb8926820f140c08340bf944228a448f80bf1435041e5f68be5179e02fc4b040fd8d2e15ac5da40c1a44e31c434e802f29364d14060944e81af4d14a2740c18a06296a05fc3770731028eab58004807700ec03080a28177) (ReplayFast.packedGroup 6 0xcec16c86a704d60dcc146826b0ec20db21b9c7611c4e11d472e83790ea10db682087ac86d702548d743558c7251cc320434f92fa0d140af894e810b0b64042834dabaa235c862408586760b6463c8085069a154c7f291e709e10d3634384c31c4e0d6c72e843706833be48f38750810b021419dc28d0b29021616c86870f96299c19d84c308ea389c1b0835b08f602143348e5d0ada3e14076954902b23aa40b291ef062a071431c917d06822fe41a24349836206bc5eb4345927a25fc4af83b3129d0d060e2833d1de20d1449d834112d90d1648d81d3190a0d060e981fd1d690cf60e28bf886770b6434387cb09720a3c8ff8b91067a33ac852905b1c8a0cec320906509bd0c86411832107260c9a19dc2d90d0e1f2c25c828f17220cf416c868706750cf60be8ea904fa0a3485a80ec867733ac8528e4506290ce67468da507223a2a199cedf1b6e0e4476e42818502105c20c8a928503372c52b4117850242ca020c333008207c408b8dd2866709e414a81f103e6045c82943298d2e1aa218fc40b0ab509eeb238a7b148a0c7c52c42658142428c1324239897a12e411c868d04f20a540f881f31cba2152121c1b5291103ee13c868d048603ec13c827a82b719740ad4325a4363f92191ce53064e0e3c190c6211e8218847368eb6822f198c2b78699199e045c011431f868e4d820fcc1f914590c768e694710a810c061d7957085ff4e448dc42f18912201a175cc6707cd0ba61ab835f199d0b96346836108ea0d6438f42e3885e26e216dd1d3239257a2160c6050c710046179850b0022057c3c742bd8d2e0b6a077c4af0d1a4c2c077429984f203548a741059cce1954082427f89fa1404530424384f2090c13dc29522b2517487892c90592029408e423984f21a3426180fb847203ec23b90eb28b9090e98c823984725154392945c84730b241638e4d1b4d08a624982c081fb03f40bd925302ce002c70e4109833a04240bd421babd20d8c47b41e98bca27720e7c6ab191d06fe33d83770a1e42da0ddc45123a2310a0d9d24d08423bcc7248bd50342202a0c3cf571add05ee2288d788207040c92b40ef84f2005c04c957918c1035687882ca8177002467e4081814a029c314407d8ae61cea03dc0cd06f500ee1d792d68023057c96940038d3a000c05d801100fa00ea008c69d000602ec008866d293201ec04086790d3e1f843f587350e9a03542f281e90ecd03565e58fb52c09020605d869d0006526403d8011000a16ec3368b4f11122b3c59685e504c6057c27b86b924521f3418c831124e23af42c2873d048a06cc0c383ef0c9e07bc174407b80221a740018ae70cf206fa01dc69d0006004434f87e10e6a1e8c01d800500f615cc779821f01760a6413f941d0a02020205dc0d5000a01ec2b980110afe03bc05d8dfb21ee1342077c0d5226a1fac3a687e1002203bc0bd81bb21ce2ca206ac00500f615cc34e8003007615fc21081cf0bda114422b87d515aa1b8c1a580d483d3277c87341bf986e305c2f282bc80f71a74001807b00224d6c34f87eb0e9a1f84002803b0cda28c414c89ff037e52641149061137e2e9a0dfc69f0fc21cd45c68a1883771a74001801105e60c020bdc66d15b22b8c55b85e51cf903be008821a80f700442bf80d503761aac34e800326b61a7c3f5874d0fbe415c01d8005060a0eb40f480ef05ea4ffc6ee916711e617b41758fbb05fa01ec10991371f4205ec1488ee881df03bc008821b0d6e2ca417289f6837703bc355869d000600449ad857f120e279c34f87df20ae001475e89df05fd03be01d800500221a7400180c10cc6493428283250d3a000c45e4011802218ac34e8003000a00ec0779495043e07840dd81bf043e00142b985970d3a000c11c807d0d3e1f8439a89ff209a286211cc0050b7644d43ef87e90fd6415c3cd874d05e24ffc05d82f5105a377411c831307f606242fd80b90f8a213442786f6837f1a740018a31226a1f843f487350f360bc4a938a0083775254a9485730bfe46a421794a10c7e08ac85e8269001a007413d855b0666090c9f840ef80221a74001935b0d3e1f843ba87e70f621fa43cd82e301de1f7c39481bf03762aa434e8003233628620ddc01105c606fc34e800326b61a7c3f087750fce1ec43f4879b01de1fac3a687df20ae18ac00285bb00760bd44168ddd27fe58541fd81890bda08e412d80b903765114175831d10ca17ec3e288630ded0c7634e8003060a0bf680e85991f750bae624820c837f1a74001935b0d3e1fa43cd82f113fd03be34e800313ce288c50d8a25146228a4077850b26fa287c1a784b1037d0b8e2bf869d000600ec002842f1fee57a4b1f80d5060a2afc8e68d7f117a3d8a008c2eb000a00ec1d7869d2a5258fc001935b0d3e1f7c82b87e70f620c7417e8a971552001401d80110d6e56ac0da85ed05c653a218ec2eb000a00ec1d7869d2a52000c5188a291f262802008c3af00220cfc855926d0e7e00340058e250cc655c2175c00500760ebc34e95292c7e000c9ad869f0fc21dd44f389f713d227fc4f990ef05d606d44f694e9228e141419d4301a9322b2c5678ac10bca19cc15e42ff946228046e1857301750bf66ee908910590bc64f989e713e2142c47d42eb800a11449268505117a0c92171c5051cdd0a6635986b720c109fe22883af268e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a424a8127112105ee169925682db335c8ea86388123076c11592b7012251ba0a7d19d04c2428a09bd09107fe3e541ef4127812a024c1814121834639a2084c109123d043e0cc819b11210426131893281fb29a41318a1e810b4a74125826c80770a3414780850076042479780fc82130b6425c80850d1201a402490a10ec222b430180950126025c0069263041214e488e85b30c823aea07ec03b05b20a3c04282830d1204dc23a80fd263a08bca38875081fb04dc23a86890cd215cc2bb84b9024e03f413581090ea2168c0e94109821e0424182826b038a1d443c880a5015214fcac295d917f214f47e7410f8ae6053c21b8d55217e4b54090816b021d053e0e283b517f2047c090800b2a0a024c053807f137103f634486690aee15cc09384b90df64bcc10485b30c1203f4084814f0c82252c27383d12ae1053e37f91cd0a7e0c140e28fa900aa3d8a07ec2090ea21bfc89c89b901f9049e25c812700c61dac182846f029e09ac1c0414f88de0c140e292f3041216cc3a88f7b0bda182437f91cd294e54e429f8fa916e22f5c4bf92db2c7904de25c81c50d12498c23e81270cc642049d28455037605b409b9091263a2d0499380a9014e102c1ef863903a608dc5fc820c826f1e6447b800d0e7e31f201dc28f05b20214344814f00764514034804921421d844568603012a024c04b80c70b6a0034005820902ce06ec2d995f90c8208b498b91ab0646018a01dc28305b20214147814f0076130c344817b20820d8c1cd87f92342047c01f82a50f3219a42b98137043609ac0cb8527063e154c94b929f0ea10c7e5c889b8832f0c140cb894b1c562fe429e888a832f065c2ad421ba00210bc0cbd50b064105ee14782d9010a053c01d84c30d12065c0bd821b063e04843e593a5014a029c3c888f0863f130c3448197043623dc2a9814f02f609ac1c7911d252e024c0cf8751253e003403f8c7c84374c745a0831e82f7130c0cb83ab02f623dc1c7946d18fa10bc36e417ba63a47645a0947102f5065e6d58559263a23da0a7c6890b2a37e4820820904ae02a49068d9e80770a0c147806308de0c1426182d9010a1a2401d87f920820d8c1cd91a1007e0a943cc86690ae604dc0a7855b129638ac445414f88de0c14a85888a826f0e6c6d585590aaa47c42d6959a80770a3c031846f060a00eca36811f0242002c049819700fe222a01dc28f2a9e4b8c16c80850d12053c09b82dd0076253c4c3893d12f21404225403b80c611bc18284c30436018c23783052032018c09b82dd2a9e4b8c0d58dab23c21ff498e862f0b02511c01d83e70c4a45cc6b485b2829f2484147806308de0c14261814f0437156480c414f851e018c23783050986021431c864120ca521c8ed91cd04d244e4175855b27e2222c27084e3002a0f140a781af179d083629e89a90a92407a0e9d0c5258e3f920ddc66921024ca20bdcb810435053e1e681d315d104de971895f17b22f745e88bd30bca22c2042c0850132026c1818017023e00248508019041a023c0e0828f17f204da02dd48700b502161468084824f0714031846f029e171c1828537069e51b478d8ee7024e3de20a7c06308de0c141d84085871a0e9c0429197228a01a402487610126032c063926302d60c8a042c38d05b20cec04283b30d4e0f3c147814f08ea0de40bd910f07ae0d041cb81bb2ae249041e8cff529150e5e1bc8121067b47343a841bb8a6e0c1419e417baa0a4eb408f816702f655440dd8397223905ee182817b0a6e0cf619e89a90a7a408a0a7c28f079e0b6435383b3038a0e341d3833b24c60f44887954b0682053a1a9c63706a50f461ff93ad072e048488e8305205a462a1e7c2d90d4e0ecc0e2838d074e0cec04283cf201623dc23a83d1221e190431c90650cd24734134913926ba173cafd832087a3402c47b81c52a0a4bbc07e955103763aa419040fd91ee54141e895711a1a21dc07e43d1823e07145fc83b4879f0a1c821916f11ed0ef6343911c876b14dc182853d1b390ece1c684b905b10e5e2ab942c871b0cec1c684c3074e0b6419d80850d4e0a0c805954b072e10bcaf4963f11ee476c820855b0002260c788439786c60ecc2088553072e1b2c31b8750872f0c148c58e83030a0e8c14d88bf06ee0d2c1cb43b391ee49cc64e43b1838a14dc7a943a786760214147838d2a96018c23783050ea2476c8e68121203224821c6c8ad0c06190219dc28d06761d841c6439b801630721ccc68723fd0e3616c826b071a0c1445e83819f4238a410c8fda86db0d343a8433b851a0214147833b0c06451403480492142025404980c700160c0c0b3832300c60e0219dc33b051e130c16c86a706da0e3418a95030e2645bc1c7c30511ee462c2ac902c871b0d3418a436d862a540c10791e117f2248219dc2d9097207143538085051e498c19d836d0c06451403480492142024c005816706460c140e2838188de222a1b6c2d909720214353828f24c60cec141814f86da0c140a7436d860a14dc2e3846f20450cee0318a67067623dc034809501260c0c9de433b9aaa302c88e408585b20db419d80850d4e0a3c1c0828d0986552c3b092270b1e0d5462d86631002252c2ac90a51c560c321c0c4b91c4e0d641b0835b08ea397433492271f0a0d547c893ad0242522c076d1ef01d90dce84e8dc886db) (ReplayFast.packedGroup 6 0x4d651b83cd194d030e04d809d0c5101ee03d95e9018601ec2b6842f294242f2061c2590ada01ec09a91190186164c1af807e826b096403d842f0ada5284134807b085e0f8c1d7900123a655ac09a93f10c020e9a09ac07b06ae15b4217956b02690966af4807a826b06e409a41a7ab46280a03dd22724ea096431d956b0c8210d4302856d0142163403d80591e0e069c3914259a44e0c9c03d91b303e6373c2b6858d290255ac02c94711f460f141dc94c504b218e2193c56d0bb64adc91343198a36156a09ac55b026a32320b9cf5102e63dca178ca17156a0bcc517427d87c603dc132c0c3295108e661c81b51ab906e613e8bab244906a62b9861e82bb58fc1d78c5a815f02bc0588f6882930bc497a40ef8372522405e8318812341e41a24029812203bc437809100521a5c2b5859304f22ed2014c09101de2a9c0d4802f051e525c905836104ca20e47ca8761005247848ed951f07aa0572014c0291f2a1d849778327240608e40a4815c8473082ca1392d1015253fc1dd85c518fe35c2014c76125de00a41948c7f148500a611c830d240600a40a4d1cd228205242c743cd97be4cdc5bd432986ee29ea132c5710b1d08e611c8377131206bc5ef4239935e06bc60441a9a4ae300c0d440ef85a603bc79782388123024416980ef065208e2048cab1051a0a4c017912503e207cc13c9497079a0f3c048886f107233743348aa7201631fc2648fb7071a0f4413285db1f0601ea1e8d473278d0f3e0f881f310de21521e6c66307c10f16331883903e2163a1dfc02f1ae90ed633a89cb0b390ece2f69332876302b479795bb008a46121d3cef9005d0e6617a9332841f083c3478790872f3fa471f82191f5909b633a826c871f3b8c0bc8e90871b3cec808437d911a3daa0e3c555038d0de657d853686d70f6436e4247848e3e8a1a7c0d3090a146448543458c8201942c743418c720004985840f25c21e0a19dc17d06c90c7e9a889a68607052c8cb42e9836a2672172c3af05f20b942f68e6f0bb2141410f87cf2276549a172c67f05f21b0440187352a4e406c3ed42c18d1a02b42b5835f05d219a47948917243d0a967668dbb042a3b420e6c50b1b3207347cc409f813e530a14fd00f14de3c52136c6830cf62d42130ccf3198a0d1c63d41a78802069a125c06f236105ce0b98e90846f006c65082b6846b0784a7f42338cfe0a7ca0c87ce845b15ac34493290f2602a412b83851b3d0836a7b93c48413083410485ed148a286c3ea822b85e6280a10dd07f1a3201a2106c063148d08260318a47148a082480882d1146e018c2fe869f0faa01c43f387b1041a086c1798a1a84372ddc51b85150a0a15942cd84c7090a3cc40ce837d16dd08365ed82f316e9082651f85f714810776146803083b70b4c0ac41ab85f256fa0b2c68901d34f24074415985ae00ea08dc76f27fd03a643e803b0d51038686a8a2681bb329c5ef82f316f501e603c80dd1b9e03841df83b9012e029c16040e181ba19046e7807b023601e4074823509ca06ac07080ad0ad601147d990f528fe0eec204898081c303846e7945928e20eea070c1ab259e03a403d811b046a037403c863920ca102498b86290b1a14ec0329065256e48040ac81f117f603840b280e301560a3406682c502ae37144538344835703742c793170c71052632e8665046616a2074c1490b1e01e40748f6109d105266e786630ada4e0c27440e989c63d1c2c8807b01ba046c03c863920ca4c5c2c6832d008a40a41498bab04d252e42548bd480f7037403c86410c72419420493170b1a163c5a4807b01d226c4149828d028b3b8c7a881711ee501ee271807b0ab503a685e855a81bb01e41fe81d30ada46e491381ab16920cb406e843500b202841be8fdf02ca2eaa06ec1d32372489c022832d07fa2d240d5856d00f201641b587ef087211441be80cb01d205140ec8fbf01ba038c3c982e51cca0acc0ab84c8828b074c91381ab07fa46e45a4856d00b205141be81f11f7e038c0a4414583a646e419683fd0ada489c5a4805908a206ac1be80e9028a022c21c80d10196046c0ed869b0d4e4f1a0edc1d30ada46e491383fd1692016422881ab06fa03a4345843901a2032c25882d9278d03a633481dd01d23efa0e9cf0312964c7a0d5d1b9244e011403c832d0ada06ac08d81d329163d1c24b902883a7028463441ab87fa46e45a485212759052614682c48237046c8998687005d046e6e783bb27061024368402d824a465c0928149005a046c0d58f1d05623eec89282131f410526092811b228a22b48cb8e8502f23b5a016c11b005a4f4a08dc125228a06ac744824f0ec23fbc7f591971db601a485080930016046a016c125232e00b409287611fd610340658fef228a06ac0498e891db6465408dc11d1a8211fc1f58fec805b046c2cb8125035600b480e8049232e127478e402da28a3a5c3018761204200b480b411b83560494169811b1e3a0a440a491bf1f4202547ed8213041e3eea08dc0692142024c005811a833300bc0cc930b05ae06ec017930b05ae0eac797803b0d0e12bcb01806323ea359c4a88ec71256152c499419983a60494017930b0d0e065c8a28761049e0664797803b00c6580c754832283a700bc092812103322fe2090c687271a048444841bb896600ea0ccc3990389065e01782d70076)) (q (ReplayFast.packedGroup 6 0x84e7af8f6504263da2128c02f018a0b5c11685950ec20b4c797834d00120714090828f177a2fe411fc91f036a24aa11bc1af0a8d08b614680c483ff0ba44b141e7805e031416982d70076518434391d9070e125498241d38cda41720e3c5950b1a197414686a88083318c020419b8336071a0d0d57f1c2d067e27991ce832b15dc47e418b8c260ea2097c68f025d06261fc958282df19fc2de40ebac3603aa0b4c8690cb24f620b1d44d219a57120acc2d30966056203fc2d300fd04d62598164823f0a1424d407b823e02b403d8359076104ae39a82e68253190c999411f9e5e38b411640e9875e1852066cbf9055a4052064c55906e5030e7858e1102523b62059cefb1d3a05e47c640ab85a61a3413c92bb255a0a5203fc4af02b101ee1168f2e80b335d41798c34806700bc02c81e70c3a147c9cd92970a4e1a3c73184b9097e12cc03d80ab0066413c0638f21263a01fc3db82c100c602cc53a82d3103502ce02c868f03ce149c28f939b0972398c30e807b01564a5c019904f1e4201fc3db82c100c612cc98e80c705a605ec956881a80ff016428f81e71cc600cc3479297209e2e42019ce6300b2149c0f3861d00f6147c9cd94c519ea00cc27c407b897e12cc62f803b26150166731851f00b25314059807f005e1a1c44894d7018618dc21a88ed033e01ea062d30b005d030e28f8059298a00bc44880b3064a030c34393c92239030e0cf897b2a2502ce28f83fd080628d2046c009087501ee28f85f302d10166017807b0ab21c1428f8c5f1cc612e42598a67011a59740958163018e561402c8769242d023603d915d1cc61c145db87b7019a57a203fc51f00fd01ee28f807b09d6139c0ca865f223901ee28f807b00ff3f94017407b8a3e102403d807f01260ef4017407f9cc6147c1bd88a91ce6240a03dc51f29ae00ba01cc3c3016500de131958a806709448f740098066002403f803909ce147c004807f007200cc01b801f2ae100de004803300fe00e42738553001201fc01c803309ce14748fb8385011a148428294bd006e01ec83286410f06096c0648f2f015a01140d0836509760b6445381348067373c019408d80fe002401c808d1e5e0a24947408d80fe002401c807b011a074c2a984e6811b0024193807b0ab614743c1403988a20cba01bc07f018500ce03f832700f64e0c781855a805303cc0d783a0801308dc1b7816f007201fc03d80c526260cfc01484b3006600dc00483270a8606840c584b906ca0c6c11f811f17f20234a1481ff01d2062481d41ff86ee0e4c4ea89b713260f4c1cf8189890a3caa046c08d146d047e85284b3023e49f43468c94811b01445fc831f135626b4419898d20763e1c71c8f2b06ea178c0c48027016a034c046834f04be07fc8c7423fa14a4c4c77a8ee30d4e475c1308bf9047d0986154811e847f20c418f4237818a00a4259816f0072068480581db20050686259807f25c21a2425c8df923ae0a9c1d8418b82de0a4c2c7416f853600a2074c97d130a0e7c4bb40c5805212cc074858c805301fc01480c380623f0c193828d052604c2014c02f0066002403f807b0c56030c256802905b20c144468b351fe1030e218802f1a924cf406180c5137633cc13080f31dc1031699e80c51312268c1a39322818b29ac99e90328187265c6629033196900ce019865d0b1e0a3401980c30d2612ec03f865d0b1a1984197928f00f633ac63f80c5286600dc8da93c6818b030c7db84bf00661a4c330807f09760cbc947865d0b1e163401c836506560c6c3b4867100f618ac31d838d269a2a9c19490071f9a4044551823e818712ec03f84bf00f612d4019865d0b1a00149f79187269e0cfc99e80c4806700cc03f84bb065e0992019c0c3006e062c193803302de055c25d807f1925062e06184bb00fe0a4ca5a4033897601fc06194b50cca475c2b584b52bae01ec2b8856f065e12fc01b83270316008c8b1800527de06840198c7c8343317464f8c4b0bc600bc13d418b8ad6575c0d080050ad600bc1689579031506860398c7d1191030e637807f008a00fc2b784bb299a002c01b832700f63eac1978e2b0ad615c463f830c807351dc2c7403780fe030c01b858f0b2a199432e80390976475a01bc065006e190421a907e818700241938aaf0b2a41dc2ad4009818600240d0915b063a154c32041a18342030c004807b046e076c9854237863a08dc040863a834300bc06193f100fe0c740418009064e01ec31d823703420204797828d0526232a11bd3f122ae3102061c5250a4601ec06185530f05030e0568f2f00fe12b4022856b06ca0cbc6759449046d002603d807f04fa12cc29294870012030c26a400980360024056886f06ca378c002427d8132023c6058639236a1902132c58f03030a24334407f864e10bc03f94c52996400477e807b030101fe1939001085e01fc25981db068101fe196832720023cbc945842f00f60d14132807f222a09f4885800f06be101cabb83c10632326426380311a320c2444689c514890d161968327085e400403d8f2f07c6101c3c1432d864e40042178efd00f60d141f191d3074a0cb44c18fff080e162c0228c9918821e0c81b8fb3000a2234149888a868b10bc88c86408653352436343278ab2190483290bc853712cc074c65d01d109a61828a3705363d8a12cc67b2665) (q (ReplayFast.packedGroup 6 0x43c400b8761005e51d49e3401b88f6131a00cc17d011a10e200bc02f002e40dc05a82d1001e51d445380190526055ca0b85590b9900661688e1f1f3a08647eb401785a200d400b869705a20b1432f800f114e200400c815701fe010c07c829320823a9c71581728033051c2ac95830b9a4b2200bd14f05a209e41658255005e55e481b9417016a055c07f8043257603e43fc833a801f09e4017800f0656145c00f80190036005c168914f059655e412a828b2961005e00d8019001e007c195851704f200bc00b80472af22b1401180431d5a013e155804da8ea1d42023c00f065600bc13c85170032006c023804d03ea0e1a023c0170656145c13c920d233241cc5088045008605ec6d5855b0991005e195851704f200bc00b800b008e48347ca8161059e0b242d282d316f2131a023c32b0a2e09e40178047009b02a40b083830915011e22d832b003e002c00b851704f200bc1c3822f059e40dc8d181e30ea1006e00c800f0656145c13c801b008e50fc02684a52891011e195851704f2011a00dc019001e0cac28b82790036011e08a81111422011468c401b801e0cac24e920d1f2a4244839804d012e15ac07b95048033003c195800d0032007400d85771f0a3a941c391d52306025c07b401b803a0cac28b82790036011c02684a50cd1013690680a70239011e195851704f200bc1688115241a3e540b08e00803f0cac28b8279005e1d8405a8053206e04fa00dc01d00320034195851704f2006c0928bb506d22eac08182d31e2d006e00c800d0656145c13c801f070e081416582cf00360aba00fc01d00320034195851704f200bc0b082cf229e0b2402b820505a60e2449a930100620da200dc01d00320034195851704f20e1c1c2820506863ebc165836905a624d47478030801f011c010801f04f2006c19a800f01b20cdc829838b014e013404b83ff24e6476434684c709920f242ad404d808e0cdc007827900360084829801f066a03641c58097016a0ffc16889f8808f00bc023804d206e02d2026c0c7008e0ab415581e704f200bc14b8161070e0e142cb847f0922125402694490b4e3f245b68f2d1c76013c0c88196809f013c0cb903f1fa20fec36c87190e2e4264125805d02190136017804702c20e1424a849108fe0e1c2cb80c7055a0aac0f38279052e126c2d38b6d009a51d47f08e31042e3f02026c3950d7e37fc71e804d03220fb471f823b1c0a1b640e887170402092c6e880bd22863842023c20f070a029c06382d305a2145c263804701ca369c3aa4047818e0b44169820f098e0e141f480a7012e0274848804907124c9c0f3851704f20a5c167822f040a40c441c847728e218f435f8047007a0704035818f015e2fe40598109048a202476c40479072011c1ef8082841f145c13c849d09220b3c0fa83870152379a0f3d07323aa079c0fac279093a126c2d2955683cf00bca3a80c7051a031c15580cb0ea1078e15b856b03e9031e06381e323aa41cc13c8af683c747548398279093a40aa065c0cb0169031e28b802f13f202d404b8387070a40dc13c9259018e0b1a0e4d553154d070e5b28c36837700bc18241ada6fa1d04482415182a206c40d78c0c82a3259c0da89b28297098c51140c7894a08ba01ac035018e44540a591970261052e01a80c702963dca01ad07f006a3b8c034911502a2078a0a5d11502960e3a0cccdff1c6a166471f414382863c220c1c1b714c102d6889821a815f02d40578e7e80df14442fc807080db13f40d685130a9901ae0358db9005e213c39a885100da01bc930887280d72144436806d00de00bc439806b097e066442f406b902e06bc436806d00d606ec42f84b90966216c42e850101e6110c236870d030506ee017887300da01bc0ccd2210e124484930884e81ab1a642278911217e4602062c279018a08a406a40b9860a0df205ac0b5017238420cbd02f207a0e5471e412fa5a214c42ec41279d8a3aca062d43524b1018e9fa82751a5500be017806304e6031416981ba8243059c191410fa312232a031c02f213e03141468062810b4e845214063818a0a0c01780c5049a021412d803b00c61d840874063825e018c0178687018a0934090803b243a539c042825b038a3aa40938603228a465c1914127805e03141268751024e0d32087c19906d90216116824d018a00ec01781c30d0e043c24a8491032e2244042953f0ea1043e087822d025f04bc2ca410f805e1a1c062824d024200eca7381e7228a043c0e48ea91d0d079e031822d025e0934062803b005e070c343921703ce355488e848f21060254107852c825f0934062803b005e01fc343812f050a4ab42c58be70cd20264247911c825f00bc12680c5007606641a68761025d06660178687047e168424d849122da0a1c0cc423f805e01fc34385b5229209448679235047e41043cc4251a25254940cc424d805e0b4c985423f805e0b4c884834d29a61e4a0e4c1c3005e09c4042824d218904be0e18314824f00bc1698199050e01fc0e1868700764aec29981e70ea204bca9f812708ae10f40e441e7805e0b4c0e186871a3a47ac60d911c8393198c84090870936485a087c10f0391070e1d5802f0d0e031416982d7050655441a6807f04a208b401d80630386079ca30890d047e521c1a991ed11ee2be41b1423f8a5a190211bc237047d) (ReplayFast.packedGroup 6 0xbac009401b801a0b4400b8279043a0064ac180f91a32089434b8f2f057a4aec1088123148a004c05d82db061e414c260401984d6008200bc2d1001a09e400d801f00320aec0ec802327920a4c7f18a451dc600940f98009002e13042b5814d234a414a012c1d903da28f4869876b02fe161200cc2d104f200bc16581410031008e135800d05a200860428fd6803f006c168800d04f200bc14c8113022205040b38019259e0764968945518fe008200dc2d1001a09e432f8697003e4b3c0ec92d1057e14c4964801b014a002c0b3863b0041007e168802f0526007c01193c7223251d4162813d2406232a011c0cb00ca190200fc26b006a4f1a00dc00d0d3228dc34b868d0cba197c168827905764b3c0ec92d105860afc29892c9012a0294054838b0036130400f92530042068400482088043290c7eb902504c62d4a00fd2c9012a4b4496782bb005e45840ab863b29fe066c209829e803703fc1e4815680334f1ca3a82c6802f03fc13c916103b215ac72e8188801f24840e283491ee5003600b828f002e0a3400d801f002e0b4c168800d002624d400c8559005e0bc4066400d8032007c2ac801b002e0034007842f0852165401186970041008e16982d104d610440178023062a0ac496882ab17f2009449a81091ace0dac1cb86f90bb2275a011c26b005e189c12b87508043005c1698019003e10bc00682d104d6154c00d800f032a00840118aff0ae63baca57844d05620aac012402384d600bc62982070ea100862d985af0562198c5758444803f006c006800f11ed006e00b82d1001a003c88a80b50196428413791970126002c0904019802e0b4c168800d0992132c2278db4802f00641498017001a003c00d881b00320ccc8c4833922e205e46104017801a003c00d881b0032007c00b833323120ce40bb81790042033c61040219e9a3d2c1c88dcc803f0034007801b103600642ac801702ae480c087401b805e02d400c9125057640dc0a082c48033495c00bc303001a003c7fd92192005003600b800d0272005c168800d240604f40a240178032005c006801b0ad6244c13c928f05a6127c08c8350803715ac34b8279251e1fe4073801b052a2eac9018073011e02640e08172803711e45684019802e1a5c0078279032a00643fc801a8033005c007801f0042006440091390c81006600b8019001a1d84158800f003e022ca5786630662549434b93d70b66182490180230056132401c842f2bd2476c19040398ec2541419e811c80571a5c9eb84ad038a00aa011c36906c6131c265803f293e0b8a00fc017001e003413c8761032a1a5c3fc801b056252bc33182b104d64f5c3a8401baa4a0a7414a40198d2e43ca00bc01f002e006400f8761001a006c0118315051a006c00c8761001e229c40080c90261008e13c82b10ac60a5200dc01f001a09e400d82c30ff2549200dc761001a00bc00d81a3055a45049e3401b801a036c13c828f059a046400d401f80321d84006801f056209ac011858b0ea1008e935801f801a1d8400c826b003e0b0c9e3401f84f2007c14a81f10b16011400c826b0ec200343fc866901ce011c9e3401f803209ac9e48fd705de00c400d858b0d32031200cc019001a4f24821800922a500663b0800d001e4f2400c8009038a007c01188a7240620044654023856a07c42c5827912262b1404c849e803f071413c829500620ac40938bbc80334f240068279005e006415a802307360d8c265815d003e50d472a4023801a006415882b50ec24f2413c8023095a113c9eb813b005708dc5de4023833a1d840178475099219a4146801f2a0a4bbc725830c803f58fc7fb85cf18b500669e48761001e495c4538a7727ba10bc06a84c8802f0b4c05584af01f5003600f801905a6005c3b0800f04f200bc00686970ff200ac0279557102a008c01283cb17f20132011c0170ec2007c13c801905a6003434b87f90056010c011826a804b00bc0268bf90186071402f8bf90096371c7148db11c0a063c178823d004a02c401c87ed0aaa156441b8fb0809b00bc48e891f126e0bcc1c04043811e02640e5402b808611ec72740238046476c12081c4804709e479786970ec200bc011801508ea131c2658363091e4002011c04d059d005600a863b0c7251c48e6876c8043081c305400d802e007c02d80190ec200bc027802300a611d400c802b00420074006801f04f2014c23a801905a6005c3b0802f059e197434c858f03d613241b380570ea2520c6f5826b0602035a02bd1db0ea1008e00f80530032005c3b0802323b647841058750804709e423d847505a61d840178bf9126a00c4009835d080a099c0118057059e1d4434c91cd04d613240ae816a80af09e4159820b022e0294ac7812e80a7007c00c82d3002e1d8413c802f2082131c34c8053059e509c1058249051e18ec8f08bf9126624bc48f8937126a24742fa88d880a70aac01787610099011e480820a803f0a3400cc01704f200bc00c869720560b241029579008249f400f40418ff20a54021898b01be008c2b5839a803f081434b827900ae007c1cd8041098d007e66e91588033005c3b0800f04f2007c1648e9f24b20b1434692d1008e011496488a70136025405280a904ae458400c94ff1296132400d855301d9011e00d8294803f056c00b8279003e0a542c79042803f)))) (q (q (ReplayFast.packedGroup 6 0x1140108a4304c6439c69b83990e8a320c2f687352aa6087ca938a0c8043003c0b28021096e1d14490834925e100fe4f4802f009624840db82f5008a0c4c3a19057008e1d1473c850f146e0084521938f1bba17b40e28a410ae64824026803f075e0b52026c2f506261d0c82b8ddd0bda1d1c396874525c61ff40e986471b0628f485489ef1b9e07dc9af4021801e4b8c00384af2a9e0082025c045001e0b5c970404793d20114007868905ea19fc02382dd1d7e02141d98022808f003c003810b0ed5011651f8043801e010c0038a43143600bc523822b2671010e017800f147a19b4523800d13d2011449084b7146e010c5014045943600344f4802f148e07f433d800d13d20bd40d794a304ee280a021c55f05f209dc33d81fd035608cc395872f28a21ec4240859e807f13f4af84039801a0012007c00d148a001401c8a1b148a003c5218017801a01f400b400f801e44d4115900c807300340de402d8bda44c2013c19f25fa339a012ca1f0a02212c235402184fe1d9a00cc0190cde29ac0048021152a56e428784b114f500660568f2f008a0cfc00481f1003215ac99e81d51c5a2a544378a4514d606e404f8149151229ec34a8f2880331aac00482ec802b1a7c3f4879b000a16ec00c89f313ee01b403781fb0029006617a81fd00c22a3a00bc007005e0034aa580250ada028491391b92072024421685ed00724d6c0168017185e2f8457390e325da07f453195a10fbe0b6414883b51bfe3b441b88729024a050c32b8569004e034c00c4017805a00e4012856d014210b42f691b901220034aa5800d13ce0034017935b2372489c0f6856d207200fc87192ed03fa01c43ea87df05220ed489f8fc71bfe3b440c982fb0e52195c2b3856900a20fdc01380b70546034c00b403f860e2d82016c039004a15b4050842d0bda00b4a07800d005e4d6c4fb800d0b76002403887d505e6283487187e90f360bdc0c986ab00de27a42bf862b002b13f40da92e9190215446ef86db017a211c00a402d805e0094913800d2a962aa401689fe807300942b680a1085a17b4006954b000e00bc5538039156a00340038009152a27f438396068073489c003800d15ca00b60fe828d1f6d0096003800d000a28bc003800d005e0014553826d2a960c144468025005a2ad2012c5ed05fa18e431d8247004900b636088050e5a1f7450b4021801a00bc0e282d90059001e00480210a0a00bc006804f00020d542088039291612dc01f825b000e12bc1d18a61143e09fc86c818d05d1001e003800d009e00bc010800106aa002401c948b096e57e4415849908c6010c9cc828f17f2246a021c00908c6001c006804f005e008400083552a961414a4584b7093220acafc9399007e0a34147825b00864ceca538bbc80872fe448f4007801a013c0178021008618e4207800680870034027802f004210040034039814a020421640078042001c0008009087220d4a3c4021801a00e4017804b096e01ecaa5900b004251cc02182d72abe0612021c039005e012c8e6830b0085008601c91cd005e0c2c0108079008d008601c804b239a00bc185802100870b5c7f94021a3720cfc01c856d01423e8c02584bd096e01ec8058021239a00bc185800910fa197c0d9804308dd012e0e38039239a0024886804f009a552c8f380d120ee20046f594ff1296012c2c786630cba1aa40ed84e701d60a3c186404b809a00e4a388009009620d2026c04d009f01ec797856b25c2047cadd404d8072473431c802f061651cc913944b001201e4025c35b051a4e62023d44b244d010e1348f6304fe11bc1d1818500aa3ec40df8507151501066198ae105f22d8a01cc039007f1904127863b001a3cd401f803b278d00fe31d800d1e6a19041278009095e13c49cc40398c76087479a887d05ae19742c68091278d00b609380b880570034a00401f8322007a012c00920163a940b6837f233a38b441a8782804715ac11a85b0804301948fd8594803f01ac8c7401b80d6253200cc06b078d005e0359104802b01ac37b40139566098c518400f805e291a006c00d001e00641468012801f004c0068017124200bc00d800f003e005400693c91489007eaf491db04f200bc7fb963f20020a341d785cf28ea041c18e400fa7920034522800d2792004c0f68017001e002451e848327ba16142c087b30441003e7e1912512424b8c0e2834905aa003c73f829117f23b247a1944f00ea038c2658c910905006e00693c925c6006c004801f14660b54a278a44803f003400b801b0012004c9e4800f05222034265401ba792004c0f6800d005e28f43b58a45148e003446785611481005651d8a4714364dfc5014013a792003400b8921005e005400d826b010a007c3a880b504de57e481b821300260374016401f851e003400b8921005e0ac4155801f01ba3f6a00fc0132bf2030a00dc015051e003400b8921148a004cafc801b05622fe40e291db2bd1006e1478751054a476c5de8bf9025a480c0b88dd0802b003400b892104f200bc92b8019232e1c6c00a801b18fe4c649808a37148e29140d38a1a8037003400c801724ae465c38d82790d2e08145228013001e3bf402082da802b198c0f2853118fe18eca438014802f006c00682d1002e087400c8225006a387c7ce871b043231fc7eb8a4510ae41041018715239a) (q (ReplayFast.packedGroup 6 0x1660018058818f000c09340c580060efa061c00305e103060018238817f000c55340bd8006061a05dc0032cb102e60018430816f000cb0440b580062e3a059c0031da902c60019238815f000c64340ad80061d62055c0032c8d02a600182ee814f000c9e840a580062232051c00319f502860019384813f000c99f409d80064cf204cc0032581025e00192be812b000c66540918006349a047c00316cd02360018c1e8117000c61a408980062c2a042c00314b1020e0018cba8103000c572407b800629aa03cc003156101de0018a9480eb000c517407380062ab2038c003156901be0018b3680db000c61c406b80063392032c003179901860018d2a80bb000c6ae405b80062d4202bc0031a25014e0018b8680a3000c50b404f80062f22026c003172900fe00189fc8073000c53d40318006343a015c00315622ab42f88ab4804b114400f401b93f6098c4f34017a862007a00ac4e7003d004e13193af21cd0016019801e800700340028003006207c40f98039014600bc8dc80171c4e013c34f87e10fbe1cd482b8013145a00bc55989fb1bba17b4a7f821f209a2852009c00f000600e400280170ada36848dc80a31c4e00c434e802f03e607c4027869f04d6004ca76826305b212ec21b82811fcd004e3f386e10fc21d3c8dc833f296e15b46d0800f03f228c450e81d7044601dc56184f5145228942f6801f007e077c9af4005800a01340018031007215b40178769029d001601280510072000c017857f001e18ac03e800905c24d6c7db8015002600940178003007201f401587e10eea0024315804d006207cc2b680a3001e001433386611b5222ec1db801f26f2006a009c025005e000c01c807d00a20b847db8009001e4d6c315857f002600563558014809b015c0018039014600c40f98e07004a00bc0f8804f0d3e1f843ba804d0d3e1fac3a683a301fa0c42026c039006215b4017805b01d2007c02e8088804b000c01880a3007200bc026869f0fc21dd4029805703e6381c50f81f10ada00bc02d81e301d2009402ec33f0b19016e2b680c105fe007a02bc003002e00e2029c02f009a003c0018a1f00a200e402b807d00123dfc1708a3113ce3edc02994aa80af003c0fc80bf1439014e89a87e90f361f7c39487e70f621f843ba834708d6195432c8a29144a07f49df904b249501460ee8002809f4d6c0f18b22803709fc01780030d5e513c01881ed007216ec2bf801326b61a7c3f5874d0fd21e6c3f3871d13fe21c45548a970bd6411447a824301de23ec12e801a802700bc5364005800600c40f980390ada00bc8dc80170ed2475c13581010026493c3388d8d0bda4aa45a78155226d000e0018004809b19cc33c8ae6800b00144fa403f9e6a00fa025c00d0075011e2f685f50391010e20c800e80470d2c007401f80862a240258a5f001e008c02682d7024a00bc5458501008e013c00f84b7180a06b49708c10803f19fc280834b05ea39e497887450e8e1e8c3ba872d120a11cc23580f101ea195432c84470b0e0a848c681ef003d013e00689f0808f0134006804715b206d425f8b24808f003c011834b009a012c0178a8b008e12dc012877320ae4544602802f151612fc3618c0c808f1404007802f15161aac0da89e503d212dc00784bf1a2a34c469981ad021634ba011c04d0096008c60786ed008e06d425f8d2c808f00bc5458c0f001a2c9c17a866f1e9e4bc43a287470e861cd439690571bba2e84a9395bf008e34e2026c04b001a003c011802f151601344948a23001e012c02f800d009e448c58781af069656f2027c1af001e012c02f802f15160bd418987470e0604cc0798a5e809b2c9c60789b519da0bd40d780f300be4024189404b80fe12f425780450972003c01781c50a6e05447b8931b1351011689291970ec20b7a011c04500862a1c5448a23029600bc5458023008a09ac006800f009a012c87393390e921b8469494ef198501360078135086e56047f3402380862a240118231097245e2011ca23008a008c0178a8b009a2a1c52f933906b602b4541404d801a00bc0258a8a804700bc545800d0046012e17a87c2804700bc54586ab00860114006866f15122a1c4f8814b2672534433f839915064d042f686890045011602180071511010e0068003008600145934043808a18ac0214045808a2a1a023c21f0bda16fcaa98d3a808b00344f8814b005e2a2c339869f0fd61d349ff8a2280870034543800913e200bc5458a2305ea23d453f4005808a0a5c0018043206a2fac5af82770d620a5c0028679005e30ac45f8f931846504c6139495043e1ed434f404580860a5c00180050cf219ac0228c07005e30ac0238a1f0d3e110c3f087df0e6a415c5af88bf034a5142023c043052e000c0178c2b008a301c5af88bf1f4a23bc4b584bb183101160228043052e000c0028679005e30ac0238c23292a087c34f87e10e6a549c5af404780860a5c001802f02ea30aa022c2970006010c0178679008a287c2808c2b0d56241c75e4045852e1a7400784b112d60b64afc8c1280870a5c0018043005e2a82021c2f50236096c02193070fa9010e08d82970006038201fc1e12aa5008617987fc801f003c01084bf0042003c2598a3712420034017804302ca326c5ed8b7515ea06bc0b14021801a286c0178a47007e27a433f82f5008e) (ReplayFast.packedGroup 6 0x6d42a18003005e002c16982d7038a269400481bb001e0e8c6ed401194ba00343558a1f036a19b40088f4f00422af2008c57f143e417c52489ed017239e2005c00b001a00bc45e400b801a00bc1828ff2801300d400182d72142002c034809302ce09bc0339115001a00bc18288bd1115001650f818303fd000e0018011001200bc002800d008a01c400a8018802300bc0028003001a02a413580110b820b6406180ca8023003405a801100ea021403c803f05ea010c0094003803a005c01780ab018600ac00b802f000619b406685e900d500760028025005e011400680c3060a009c064804b1fda012404c4017805e0014022800d005a005c00e801980e201d403b95b9007d005e001866d006600bc055802d002e01cc2f080050186011400680cd00c600543f24017805e0014061802d004a011400b801921b604dc80e402d800a00bc022800d004e032402595f901860c1404c402789760012012c025005e01c4013802b8d56029c001866d000a01d40428f7d21d201dc25d80c8804f00cc0128027015e00bc001866d000a011401c80710cfa382c3f288b50a0a005c0154027804a00cc01780030cda00140228027006202b403a803900e241c433e8f7d04b622d40168076806300bc0028045007201c401b80d30cfa1e5405f90572a5200c4865801d010500de002804500ea00e403880d3012e02fc03b8031885e001402285ff2a5215cc0c594a12262020c8e690bd0112156a013c005008a1aac35780a1016e02f2012c02f018500660c58045004a020c1bc80178106017a00ac0770a1e00e2002c005002a00cc00b8031011619bc05d802f018a1aac0279070802f00640198005002e287c017805704c601340138037227a17b432391bd0e8a04aca7f40178066001401d866f005e01b4047800d014a005c040403b805e00140558046803300bc039805100da00ec33780050be200cc047955500310146002803b00e61ab4023c66f0066030ca68403b802a01cc02b80b3004f287c0198005009a028c1318129006d005e33f801700ba22d200bc67f0d621f6445a91210bda17c4a9381a900e50056017801501560024001800500f6008c0198104802b01d4017800504fe0054050807b00ee19bc3b38745005e01c4b008050802b00bc038807b04fe005c002866f002a54a42b98083016201da00ac6ab04fe001400b866f0fb21e1405f867b00ee009c001856d0076073400a40278d5615fc00180232161005e03a8005006600443558017237a1fc43bd87670e8a000c03d802f010a009c03b80471e3e00e2023c0512b5e12d4064402781863df200bc07b0022001400b80748033003404040178d560024019866f0ece1d14028960100ed00460178070800b001401780b5014e0274004807100a2005c01c805100ee15b403a80d5002205bc0379449007d005e004804700ed001602c8051003200bc00280030bc201cc35b86b300f601c403b802300b654a405f855f0cf6009c3df803900e219ec00680c3002e00fa013c277004d016e1ce8789010501660288019000a000c2f0807300f60eb4579839d0106000c011815f1aed011e03a80d50419006600280ae802f09dc35a81fd2b7e08cc395850509a6005a002c047001200bc002800d0032016402d808d011e01b4113808080b70044060805b2c4e0192008c07b00a2004403b4019805e0294004805100ea01dc038803f01aa19fc13b801900c2528a02cc56d0029011e0238078800b001401dc02f001a00fc03d803900ee01c403a80d51211009e006803e800b027c02386b70ada031c01880910886130400280590b2600bc0388515004e17b43af88030f0e135c1ce803a804f011c063803101221304002802f00e214542b686b70baa0e740138047018e00c404884c1000a00bc03885150cfa1e3440390cb008e013a02cc047018e00c404884c1000a1adc19f90a70ee61e1402c839d1c1e031202cc6b7008e031c048833f0062429c3b990570982001492785ed0ebe0312002c6b7000a020c06b8071249e0cfc33e85ed214e1dcc82b86c1009f016402740d78106493c2b685db04a6428c2c940c78012130205cc5050a16005a00ac06f0029011e315802f00e202a403a85df00e6003401f9325008e087c3738050816f020ca944045805e12bc00680a5060a12c406482d9008a02660078e1280c307f405f405d8bea02fa00fc50f05ea05a200ec09900ba141c030401581063bac00f8015003a542a058c6ab0fb21e140e68d990cf60e74a9480be812f143c47d405f804a0052007c05f001d025620f800e811313342a0401f89da007a041c3af003d01be22b801e80a700bc680403ba896053a019c03b012e140c041806f0172025401984bb001a032404483f100a500ee04a806f097600bc00680a5060a003c04b80c92bf200ec02f8e12812f0254256806e806701bc05c80330a0601aa029c50300a50256280807a80df01bc04b809504fe0d6c776807308a2497406b86b703aa02dc61e80bf073a43f417980b080df000c06b809504fe025c05b800d016201bc3d582e50f7a031c03987a101fe0ae206bc02f09fa0172037c4fd00dd03560da807481a70ddc00740cf849e0b5c01a40cd805e01747be806c81970c147ea409f8012027a001c003153d011e00180468033000c00c40c9800624d2031c00300c5))) (q (ReplayFast.packedGroup 5 0x40018a99002a1aec01081bb001201140c28a65004600cc7149017042a29dc7d0400380061aac2f6802d00fa002c00c82f50c72104431d825b0cda007413f801520e2178466890d91521006600c802d1449006600585ed0cda00b400e827f00fa005431c8411184a08dc043400b805a007435d88bf144e17b4546827f002a18ec31c825b0822006c496400380021aec2f6800300162cec56e802d165e005400e8941117e09fc0db90c921b1002e00185ed0002002c00e802d04fe01f433686bb00321af402a802715c2178431c86ab08221fca013c02d00fa524400cc01d04fe0054336863b0c72096c20880190072006c4a28027123900e63368b33141a009e2f09540803706dc18b92448033005431c84110cda2adc570893b15b61784701400b958e2b7c00a89430c7618e412d8411227a1d2c3cd801d00322c5472f8b3080071aec00a800904d60c1400d80030a7a3f6a001c00f1c21000600680150006002c2fb81bb001200ec00a81bb0bda17dc0058003007e00e42cb80012a96009a01cc5970376002401c803b928a2b24007803a807f000c00585f5001a00544a381bb0012003c565803b85e638a201ccd7d0c71009e17e86bd10f5000e00585f50b2e17b400680151be224ec57186392a96000c2cb800f1afa0662005c5f70bea165c35d8297001600540dd8009004e07f401986bd0a7a010400780011c7900ce7dd87530e020e02013c01500120a5c0dd89710386007e0078e2880170bd414b85f70bea1aac00a800b003e009c4998aab00720074534803300322a4a019c1b7006500e600a89330cda295c52890e8804f0bd42f682970b2e07f4aa5863b0c723eec06891a2803f002c2f6801f0c76096c8e18a0e803f002c2fa8a9c801700542fb85f50bda001c0058019126621ac5558a93249e15b4913801f1b9e2eac0c0845b14f1002e013800a806f0a140054035801a06ea015c00b02a600ac0e2403393f6242473c80b914f100c61d18023117d000e0678002805b04d40014007800e000a015c159000500060008002804f1a9c00140258522002a010c04b00150076001807f0015005600182d700150046008800308fe0052008c01104fe006600980168023004400b801900a6287c0068b1305ea004c53081b5003a267c0e2800f001206ec6ed401d896e000a00cc00d0006005c0038a1f005e002c00481bb05ae0e8c00c82630966298400281c5012a3ddc8f58f668033000c1d181cf000e287c58b8d111726268433f82772b5e06bc007963d0e8a05bc6bd87350ece342c2df89bc802f000c00ac1db00150046001801114c2056400540138966000a008c011143e) (q (ReplayFast.packedGroup 4 0x3c718904301e636ea001c009005e0054006802b005a000c29e8055001e06c46f24003800e008400a80030046006c4b54003805a00cc0858007002a006c4b5961d12dd0006006802f0002000c0058015003624ca001c02b005e00540068007005a042c0198003000a14f400e800f005100160038003005e526c00a8033000a22cc66880230209001601a8f7a800700d40178015001a009c0028f7a800300bc0068001030a006400d8007005e005400689db0006005c00a800d1286247433f95f500262702000c02f002a003400880010016006c0184001805e003445e8001005e005449b801b806a002400f4001800e00d4004802f002a003400d8001117e007c4a04001805e003401188bd0abe000433d86c1100620143d187a504b2368c2c3402580020092018c9e10036251a00ec01d0061001600e80048067007413f4027803a0e8a010c01d143d006e00081fd05ea377456b88050cae507a00cc009004e09ac017800d060a005400d853d0702006401e800d0f26026c0ec8701006e00540f18020803300340178015003614f4182826b005600640848f6702f23a12013c26b002a006c006802f0a7a0c14004942a8037006c0798011803a0042012c55f0dc9006e017800d04d600240dd88bd00330e040128ee88017457c84694148007) (ReplayFast.packedGroup 1 0x862b003100060008019004200bc00a800d000e000c002800912d625b448e8975004a24ea004c021003600160038009005e0054006853d003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35375 : (runProg 6 (evenMask 217) (s35375,get4 s35375 0) p35375).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h52 h64 h84 h90 h94 h100 h108 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have good : Claims4 f s35375 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R Z7751 u28 28),(R u1 Z12 1)⟩,⟨Z943,(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),Z943,Z943⟩,⟨(R u71 Z2012 71),(R Z5615 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2853,Z6817,Z2853,Z2853⟩⟩,⟨⟨(R Z295 u78 78),Z4342,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1277 121),(R (R Z5286 u22 22) u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2200,(R Z5688 u100 100),Z2200,Z2200⟩,⟨(R u57 Z3032 57),(R (R Z6969 u52 52) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4654,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1598,Z5455,Z1598,Z1598⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5778,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3430,(R Z7192 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4843 u100 100),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1805,(R Z5535 u93 93),Z1805,Z1805⟩,⟨Z2566,Z6265,Z2566,Z2566⟩,⟨Z3719,(R (R Z7466 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3996 u93 93),(R (R Z7789 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z1038,(R (R (R Z5238 u22 22) u86 86) u96 96),Z1038,Z1038⟩,⟨Z2048,(R Z5637 u96 96),Z2048,Z2048⟩,⟨Z2873,Z6848,Z2873,Z2873⟩⟩,⟨⟨(R u71 Z328 71),(R Z4432 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1364 u28 28),(R (R Z5302 u22 22) u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2226,(R Z5704 u100 100),Z2226,Z2226⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7043 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z544,(R (R (R Z4772 u22 22) u86 86) u100 100),Z544,Z544⟩,⟨(R u1 Z1668 1),Z5479,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2431,Z5805,Z2431,Z2431⟩,⟨Z3521,Z7266,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z746 71),Z4865,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,(R Z5560 u93 93),Z1893,Z1893⟩,⟨Z2651,Z6719,Z2651,Z2651⟩,⟨Z3775,(R (R Z7537 u52 52) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4042,(R (R Z7852 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R u7 Z1146 7),(R (R (R Z5254 u22 22) u86 86) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5656 u100 100),Z2083,Z2083⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6887,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4492 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,(R Z5423 u93 93),Z1386,Z1386⟩,⟨(R u108 (R Z2289 u100 100) 108),Z5726,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R Z3233 u64 64),Z7073,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z581 108),Z4807,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1715,Z5498,Z1715,Z1715⟩,⟨Z2453,Z5829,Z2453,Z2453⟩,⟨Z3613,Z7302,Z3613,Z3613⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z4884,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1923,(R Z5580 u93 93),Z1923,Z1923⟩,⟨Z2726,Z6755,Z2726,Z2726⟩,⟨Z3821,(R (R Z7610 u52 52) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4232 u22 22) u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z1199 20),(R (R Z5270 u22 22) u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2131,(R Z5672 u100 100),Z2131,Z2131⟩,⟨(R u121 Z2957 121),Z6919,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4564,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1464,(R Z5439 u96 96),Z1464,Z1464⟩,⟨Z2334,Z5750,Z2334,Z2334⟩,⟨Z3335,(R Z7132 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z615,(R Z4827 u96 96),Z615,Z615⟩,⟨Z1758,(R (R Z5516 u93 93) u96 96),Z1758,Z1758⟩,⟨(R u57 Z2512 57),Z5857,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,Z7412,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),Z4902,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1973 u118 118),(R (R Z5597 u96 96) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u62 Z2777 62),Z6788,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,(R (R Z7710 u52 52) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z7760 u28 28),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5226 u22 22) u86 86) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5623 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2857,Z6830,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z315 7),Z4365,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z5290 u22 22) u86 86),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2210 u44 44),(R Z5692 u100 100),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u121 Z3046 121),(R Z6992 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z514,Z4674,Z514,Z514⟩,⟨(R (R Z1603 u93 93) u96 96),Z5459,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2403,Z5782,Z2403,Z2403⟩,⟨Z3451,(R (R Z7225 u52 52) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z714 7),(R Z4847 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u100 100),(R Z5541 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2586 u52 52),Z6497,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3737,(R (R Z7481 u52 52) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4004 u100 100),(R (R Z7806 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z1062,(R (R (R Z5242 u22 22) u86 86) u96 96),Z1062,Z1062⟩,⟨Z2058,(R Z5641 u96 96),Z2058,Z2058⟩,⟨Z2877,(R (R Z6854 u52 52) u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z332 71),(R Z4450 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1370,(R (R Z5306 u22 22) u86 86),Z1370,Z1370⟩,⟨Z2234,Z5709,Z2234,Z2234⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7054,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z548,(R (R Z4776 u22 22) u86 86),Z548,Z548⟩,⟨(R u1 Z1678 1),Z5485,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2437,Z5815,Z2437,Z2437⟩,⟨Z3572,Z7278,Z3572,Z3572⟩⟩,⟨⟨Z754,Z4869,Z754,Z754⟩,⟨Z1900,(R Z5566 u93 93),Z1900,Z1900⟩,⟨Z2657,Z6724,Z2657,Z2657⟩,⟨Z3782,(R (R Z7559 u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4195 u22 22) u86 86),Z88,Z88⟩,⟨(R u71 Z1161 71),(R (R Z5258 u22 22) u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5660 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2938 57),Z6892,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4508 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,(R Z5427 u93 93),Z1390,Z1390⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5732,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨Z3257,(R (R Z7080 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z586,Z4811,Z586,Z586⟩,⟨Z1724,Z5503,Z1724,Z1724⟩,⟨Z2469,Z5834,Z2469,Z2469⟩,⟨Z3617,(R Z7353 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z809 u96 96),Z4888,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1928,(R Z5584 u93 93),Z1928,Z1928⟩,⟨Z2741,Z6764,Z2741,Z2741⟩,⟨Z3827,(R (R Z7625 u52 52) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4242 u22 22) u86 86),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5274 u22 22) u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2154,(R Z5676 u100 100),Z2154,Z2154⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6924,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4580,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u30 30),(R Z5443 u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5759,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3372,(R (R Z7143 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R Z647 u78 78),(R Z4831 u96 96),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1762 u100 100),(R (R Z5521 u93 93) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2522 57),Z5863,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3675,(R (R Z7442 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5210 u22 22) u86 86) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R Z5601 u96 96),Z1977,Z1977⟩,⟨(R u62 Z2789 62),Z6799,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3863,(R (R Z7732 u52 52) u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z969,(R (R (R Z5230 u22 22) u86 86) u93 93),Z969,Z969⟩,⟨Z2030,(R Z5627 u96 96),Z2030,Z2030⟩,⟨Z2862,(R (R Z6837 u52 52) u116 116),Z2862,Z2862⟩⟩,⟨⟨(R u71 Z319 71),(R Z4394 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1328 90),(R (R Z5294 u22 22) u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u108 Z2217 108),(R Z5696 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u121 Z3056 121),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z522,Z4706,Z522,Z522⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5466,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2409,Z5787,Z2409,Z2409⟩,⟨Z3458,(R Z7254 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),Z4853,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,(R Z5547 u93 93),Z1822,Z1822⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R (R Z6561 u28 28) u52 52) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3756,Z7494,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R (R Z7821 u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R (R Z5246 u22 22) u86 86) u96 96),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2071,(R Z5648 u96 96),Z2071,Z2071⟩,⟨(R (R Z2899 u52 52) u64 64),(R (R Z6861 u52 52) u116 116),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4473 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1375,(R (R Z5310 u22 22) u86 86),Z1375,Z1375⟩,⟨(R u108 Z2272 108),Z5713,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7059,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4780 u22 22) u86 86),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z1695 65),Z5489,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2443,Z5819,Z2443,Z2443⟩,⟨Z3579,(R (R Z7292 u52 52) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u14 Z771 14),Z4875,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1908,(R Z5570 u93 93),Z1908,Z1908⟩,⟨(R Z2661 u116 116),(R (R Z6729 u52 52) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3789,Z7581,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4203 u22 22) u86 86) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5262 u22 22) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z5664 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2942 57),Z6896,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4516,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1423 90),(R (R Z5431 u96 96) u100 100),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2306,Z5740,Z2306,Z2306⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7105 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4818 u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1732,Z5508,Z1732,Z1732⟩,⟨(R (R Z2480 u44 44) u64 64),Z5838,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3635,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z823 1),Z4892,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1942,(R (R Z5588 u96 96) u100 100),Z1942,Z1942⟩,⟨Z2758,(R (R Z6777 u52 52) u116 116),Z2758,Z2758⟩,⟨Z3833,(R (R Z7680 u52 52) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4249 u22 22) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5278 u22 22) u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2161,(R Z5680 u100 100),Z2161,Z2161⟩,⟨Z3018,Z6933,Z3018,Z3018⟩⟩,⟨⟨(R u14 Z447 14),Z4602,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1556,(R Z5447 u100 100),Z1556,Z1556⟩,⟨(R u62 Z2351 62),Z5765,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3385,(R (R Z7156 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z653 14),(R Z4835 u96 96),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1768,(R (R Z5525 u93 93) u100 100),Z1768,Z1768⟩,⟨(R u121 Z2542 121),Z5869,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3706,(R Z7450 u28 28),Z3706,Z3706⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5214 u22 22) u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1990 7),(R Z5607 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2827,(R Z6808 u28 28),Z2827,Z2827⟩,⟨Z3873,(R Z7738 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z3984 u22 22) u86 86),Z7777,(R u65 Z29 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5234 u22 22) u86 86) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2042,(R Z5632 u96 96),Z2042,Z2042⟩,⟨Z2866,(R Z6842 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u71 Z324 71),(R Z4412 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1355,(R (R Z5298 u22 22) u86 86),Z1355,Z1355⟩,⟨(R u108 Z2222 108),(R Z5700 u100 100),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u121 Z3060 121),(R (R Z7014 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z538,Z4732,Z538,Z538⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5471,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2426,Z5792,Z2426,Z2426⟩,⟨Z3503,Z7258,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z739 71),Z4858,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5553 u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2632,Z6714,Z2632,Z2632⟩,⟨Z3760,(R (R Z7520 u52 52) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4026,(R (R Z7832 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u7 Z1139 7),(R (R (R Z5250 u22 22) u86 86) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),(R Z5652 u96 96),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z6872 u52 52) u116 116),(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4478 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1379,(R (R Z5419 u93 93) u100 100),Z1379,Z1379⟩,⟨(R u108 Z2280 108),Z5719,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7068,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4799 u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u65 Z1703 65),Z5493,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,Z5823,Z2449,Z2449⟩,⟨Z3594,(R Z7297 u28 28),Z3594,Z3594⟩⟩,⟨⟨Z778,Z4879,Z778,Z778⟩,⟨Z1919,(R Z5575 u93 93),Z1919,Z1919⟩,⟨Z2665,Z6745,Z2665,Z2665⟩,⟨Z3805,Z7597,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4212 u22 22) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5266 u22 22) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5668 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2947 57),Z6911,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4530,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5435 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2318,Z5745,Z2318,Z2318⟩,⟨Z3323,(R (R Z7126 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z4823 u93 93),Z599,Z599⟩,⟨Z1746,(R (R Z5512 u93 93) u96 96),Z1746,Z1746⟩,⟨(R u108 Z2498 108),Z5848,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3653,(R (R Z7386 u52 52) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z840 65),Z4896,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1954,(R (R Z5592 u96 96) u100 100),Z1954,Z1954⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6783 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3840,Z7697,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5282 u22 22) u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2171,(R Z5684 u100 100),Z2171,Z2171⟩,⟨(R u57 Z3022 57),Z6938,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u90 Z469 90),Z4624,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1566,(R Z5451 u100 100),Z1566,Z1566⟩,⟨(R u62 Z2360 62),Z5772,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3413,(R (R Z7170 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u14 Z663 14),(R Z4839 u100 100),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1787,(R (R Z5529 u93 93) u100 100),Z1787,Z1787⟩,⟨(R u121 Z2550 121),(R Z5991 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3712,Z7458,Z3712,Z3712⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5218 u22 22) u86 86),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1996 7),(R Z5611 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,Z6812,Z2842,Z2842⟩,⟨Z3877,(R Z7745 u28 28),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z16 1)⟩,⟨Z954,(R (R (R (R Z5223 u22 22) u86 86) u93 93) u100 100),Z954,Z954⟩,⟨(R u71 Z2013 71),(R Z5616 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2854,Z6821,Z2854,Z2854⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z4350,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5287 u22 22) u86 86),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2204,(R Z5689 u100 100),Z2204,Z2204⟩,⟨(R u57 Z3033 57),(R Z6982 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4662,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5456,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5779,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3434,Z7195,Z3434,Z3434⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4844 u100 100),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1808,(R Z5536 u93 93),Z1808,Z1808⟩,⟨(R Z2581 u52 52),Z6313,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3722,Z7471,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3998 u96 96),(R (R Z7794 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z1041,(R (R (R Z5239 u22 22) u86 86) u96 96),Z1041,Z1041⟩,⟨Z2050,(R Z5638 u96 96),Z2050,Z2050⟩,⟨Z2874,Z6849,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z329 71),(R Z4434 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R (R Z5303 u22 22) u86 86),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2228,(R Z5705 u100 100),Z2228,Z2228⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7046,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z545,(R (R Z4773 u22 22) u86 86),Z545,Z545⟩,⟨(R u1 Z1672 1),Z5480,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2432,Z5806,Z2432,Z2432⟩,⟨Z3522,Z7267,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z748 71),Z4866,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,(R Z5563 u93 93),Z1894,Z1894⟩,⟨Z2652,Z6720,Z2652,Z2652⟩,⟨Z3776,Z7539,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1148 7),(R (R (R Z5255 u22 22) u86 86) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),(R Z5657 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2933 57),Z6888,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4496 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,(R Z5424 u93 93),Z1387,Z1387⟩,⟨(R u108 (R Z2290 u100 100) 108),Z5727,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R Z3234 u64 64),Z7074,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u108 Z582 108),Z4808,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1718,Z5500,Z1718,Z1718⟩,⟨Z2454,Z5830,Z2454,Z2454⟩,⟨Z3614,(R (R Z7305 u52 52) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R Z806 u78 78),Z4885,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1924,(R Z5581 u93 93),Z1924,Z1924⟩,⟨Z2731,Z6757,Z2731,Z2731⟩,⟨Z3823,Z7613,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4233 u22 22) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u20 Z1200 20),(R (R Z5271 u22 22) u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2136,(R Z5673 u100 100),Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z6920,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4566,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u30 30),(R Z5440 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,Z5751,Z2336,Z2336⟩,⟨Z3337,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z618,(R Z4828 u96 96),Z618,Z618⟩,⟨(R Z1759 u100 100),(R (R Z5517 u93 93) u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2515 57),Z5858,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3668,(R Z7413 u28 28),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z851 65),Z4903,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5598 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u62 Z2780 62),Z6790,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3860,Z7715,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3895,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R (R (R Z5227 u22 22) u86 86) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5624 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2858,Z6831,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4372 u93 93) u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1322 90),(R (R Z5291 u22 22) u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2212 u44 44),(R Z5693 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u121 Z3047 121),(R Z6993 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z515,Z4698,Z515,Z515⟩,⟨(R Z1604 u96 96),Z5462,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2404,Z5783,Z2404,Z2404⟩,⟨Z3452,(R (R Z7246 u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R Z4848 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u100 100),(R Z5543 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2596,Z6513,Z2596,Z2596⟩,⟨Z3738,(R (R Z7486 u52 52) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4006,Z7809,(R u1 Z41 1)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R (R Z5243 u22 22) u86 86) u96 96),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2059,(R Z5642 u96 96),Z2059,Z2059⟩,⟨Z2878,Z6857,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z333 71),(R Z4464 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,(R (R Z5307 u22 22) u86 86),Z1372,Z1372⟩,⟨Z2241,Z5710,Z2241,Z2241⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7055,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z551,(R (R Z4777 u22 22) u86 86),Z551,Z551⟩,⟨(R u65 Z1689 65),Z5486,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z5816,Z2439,Z2439⟩,⟨Z3574,(R (R Z7281 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨Z758,Z4871,Z758,Z758⟩,⟨Z1902,(R Z5567 u93 93),Z1902,Z1902⟩,⟨Z2658,Z6725,Z2658,Z2658⟩,⟨Z3784,(R (R Z7564 u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4196 u22 22) u86 86),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5259 u22 22) u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),(R Z5661 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2939 57),Z6893,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4510 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1391,(R Z5428 u93 93),Z1391,Z1391⟩,⟨(R u108 (R Z2294 u100 100) 108),Z5736,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7086,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z587 108),Z4812,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1726,Z5504,Z1726,Z1726⟩,⟨(R (R Z2475 u44 44) u64 64),Z5835,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3618,(R Z7354 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4889,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1930,(R Z5585 u93 93),Z1930,Z1930⟩,⟨Z2743,Z6766,Z2743,Z2743⟩,⟨Z3828,(R (R Z7630 u52 52) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4244 u22 22) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5275 u22 22) u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R Z2157 u44 44),(R Z5677 u100 100),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6925,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),Z4584,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,(R Z5444 u100 100),Z1553,Z1553⟩,⟨(R (R Z2345 u110 110) u125 125),Z5761,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3373,Z7146,Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4832 u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1763,(R (R Z5522 u93 93) u100 100),Z1763,Z1763⟩,⟨(R u121 Z2535 121),Z5864,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,(R Z7444 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z859,(R (R Z5211 u22 22) u86 86),Z859,Z859⟩,⟨(R u7 Z1984 7),(R Z5602 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2795 u22 22),Z6801,(R Z2795 u22 22),(R Z2795 u22 22)⟩,⟨Z3864,(R Z7733 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,Z7769,(R u65 Z26 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2035,(R Z5628 u96 96),Z2035,Z2035⟩,⟨Z2863,(R Z6839 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z320 71),(R Z4396 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R Z5295 u22 22) u86 86),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u108 Z2219 108),(R Z5697 u100 100),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z3057 121),Z7001,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z525,Z4710,Z525,Z525⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5467,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2411,Z5788,Z2411,Z2411⟩,⟨Z3469,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z725 7),Z4854,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,(R Z5548 u93 93),Z1825,Z1825⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R (R Z6563 u28 28) u52 52) u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3757,(R (R Z7499 u52 52) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R (R Z7825 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5247 u22 22) u86 86) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2072,(R Z5649 u96 96),Z2072,Z2072⟩,⟨(R (R Z2900 u52 52) u64 64),Z6864,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4474 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R Z5311 u22 22) u86 86),Z1376,Z1376⟩,⟨(R u108 Z2274 108),Z5714,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u62 Z3181 62),Z7060,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4781 u22 22) u86 86),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z5490,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z5820,Z2444,Z2444⟩,⟨Z3589,Z7293,Z3589,Z3589⟩⟩,⟨⟨(R u14 Z772 14),Z4876,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1909,(R Z5571 u93 93),Z1909,Z1909⟩,⟨(R Z2662 u116 116),Z6732,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3792,(R (R Z7586 u52 52) u116 116),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4204 u22 22) u86 86) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5263 u22 22) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z5665 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2943 57),(R (R Z6899 u52 52) u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4518,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1424 90),(R Z5432 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2308,Z5741,Z2308,Z2308⟩,⟨(R Z3263 u125 125),(R (R Z7116 u52 52) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4819 u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1735,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1735,Z1735⟩,⟨(R u108 Z2485 108),Z5841,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3644,Z7367,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),Z4893,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1945,(R (R Z5589 u96 96) u100 100),Z1945,Z1945⟩,⟨Z2761,Z6779,Z2761,Z2761⟩,⟨Z3835,(R (R Z7687 u52 52) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4251 u22 22) u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5279 u22 22) u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R Z2162 u44 44),(R Z5681 u100 100),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z3019 57),Z6934,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4610,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1557,(R Z5448 u100 100),Z1557,Z1557⟩,⟨(R u62 Z2354 62),Z5766,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3386,Z7158,Z3386,Z3386⟩⟩,⟨⟨(R u14 Z654 14),(R Z4836 u96 96),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1770,(R (R Z5526 u93 93) u100 100),Z1770,Z1770⟩,⟨(R u121 Z2544 121),Z5871,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3707,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z5215 u22 22) u86 86),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1992 7),(R Z5608 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2828,Z6809,Z2828,Z2828⟩,⟨Z3874,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3990,Z7779,(R u65 Z30 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R (R Z5235 u22 22) u86 86) u96 96) u100 100),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2044,(R Z5634 u96 96),Z2044,Z2044⟩,⟨Z2868,(R Z6843 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 Z325 71),(R Z4416 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R (R Z5299 u22 22) u86 86),Z1358,Z1358⟩,⟨(R u108 Z2223 108),(R Z5701 u100 100),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3069,Z7019,Z3069,Z3069⟩⟩,⟨⟨Z540,(R (R Z4769 u22 22) u86 86),Z540,Z540⟩,⟨Z1659,Z5472,Z1659,Z1659⟩,⟨Z2428,Z5794,Z2428,Z2428⟩,⟨Z3508,Z7262,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z740 71),Z4860,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5557 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2634 u52 52),Z6715,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,(R Z7524 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4030,(R (R Z7840 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5251 u22 22) u86 86) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),(R Z5653 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z6876 u52 52) u116 116),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4482 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1381,(R Z5420 u93 93),Z1381,Z1381⟩,⟨(R u108 Z2281 108),Z5723,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3211,Z7069,Z3211,Z3211⟩⟩,⟨⟨Z578,(R Z4800 u96 96),Z578,Z578⟩,⟨(R u65 Z1704 65),Z5494,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2450,Z5824,Z2450,Z2450⟩,⟨Z3595,Z7298,Z3595,Z3595⟩⟩,⟨⟨Z783,Z4881,Z783,Z783⟩,⟨Z1920,(R Z5576 u93 93),Z1920,Z1920⟩,⟨Z2719,(R (R Z6746 u52 52) u116 116),Z2719,Z2719⟩,⟨Z3806,(R (R Z7603 u52 52) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4215 u22 22) u86 86),Z141,Z141⟩,⟨Z1182,(R (R Z5267 u22 22) u86 86),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R Z5669 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2948 57),Z6912,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4552,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,(R Z5436 u96 96),Z1458,Z1458⟩,⟨Z2319,Z5746,Z2319,Z2319⟩,⟨Z3327,(R Z7128 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u14 Z602 14),(R Z4824 u93 93),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1755,(R (R Z5513 u93 93) u96 96),Z1755,Z1755⟩,⟨(R (R Z2504 u110 110) u128 128),Z5850,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3656,Z7398,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z843 65),Z4897,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1957,(R (R Z5593 u96 96) u100 100),Z1957,Z1957⟩,⟨(R (R Z2770 u118 118) u125 125),Z6784,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3841,(R (R Z7703 u52 52) u116 116),Z3841,Z3841⟩⟩⟩,⟨⟨⟨Z247,Z4330,Z247,Z247⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5283 u22 22) u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u108 Z2177 108),(R Z5685 u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u57 Z3029 57),Z6939,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u90 Z476 90),Z4638,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1571,(R Z5452 u100 100),Z1571,Z1571⟩,⟨(R u62 Z2362 62),Z5773,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3424,(R (R Z7172 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z665 14),(R Z4840 u100 100),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨Z1788,(R (R Z5530 u93 93) u100 100),Z1788,Z1788⟩,⟨(R u121 Z2551 121),Z5993,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3713,(R (R Z7459 u52 52) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5219 u22 22) u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1997 7),(R Z5612 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z6813,Z2848,Z2848⟩,⟨Z3878,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R Z7753 u28 28),(R u1 Z18 1)⟩,⟨Z958,(R (R (R Z5224 u22 22) u86 86) u93 93),Z958,Z958⟩,⟨(R u71 Z2016 71),(R Z5617 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2855,(R (R Z6827 u52 52) u116 116),Z2855,Z2855⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4361,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u90 Z1316 90),(R (R Z5288 u22 22) u86 86),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2207,(R Z5690 u100 100),Z2207,Z2207⟩,⟨(R u57 Z3034 57),Z6983,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z493,Z4666,Z493,Z493⟩,⟨(R (R Z1601 u93 93) u96 96),Z5457,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2401,Z5780,Z2401,Z2401⟩,⟨Z3437,(R (R Z7200 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z710 7),(R Z4845 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u100 100),(R Z5539 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2582 u52 52),(R (R Z6341 u52 52) u116 116),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3733,(R (R Z7472 u52 52) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4000 u96 96),Z7800,(R u1 Z36 1)⟩,⟨(R Z1044 u22 22),(R (R (R Z5240 u22 22) u86 86) u96 96),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2053,(R Z5639 u96 96),Z2053,Z2053⟩,⟨Z2875,Z6851,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z330 71),(R Z4440 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1368,(R (R Z5304 u22 22) u86 86),Z1368,Z1368⟩,⟨Z2230,(R Z5706 u100 100),Z2230,Z2230⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7050,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4774 u22 22) u86 86),Z546,Z546⟩,⟨(R u1 Z1674 1),Z5481,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2433,Z5809,Z2433,Z2433⟩,⟨Z3524,(R (R Z7270 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z749 71),Z4867,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1898,(R Z5564 u93 93),Z1898,Z1898⟩,⟨Z2655,(R Z6721 u28 28),Z2655,Z2655⟩,⟨Z3778,Z7547,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1149 7),(R (R (R Z5256 u22 22) u86 86) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z5658 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2936 57),Z6889,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4501 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,(R Z5425 u93 93),Z1388,Z1388⟩,⟨(R u108 Z2291 108),Z5730,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨Z3254,Z7075,Z3254,Z3254⟩⟩,⟨⟨Z583,Z4809,Z583,Z583⟩,⟨Z1720,Z5501,Z1720,Z1720⟩,⟨Z2458,Z5832,Z2458,Z2458⟩,⟨Z3615,(R Z7343 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4886,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1925,(R Z5582 u93 93),Z1925,Z1925⟩,⟨Z2735,Z6761,Z2735,Z2735⟩,⟨Z3824,Z7615,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4235 u22 22) u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z1201 20),(R (R Z5272 u22 22) u86 86),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2141,(R Z5674 u100 100),Z2141,Z2141⟩,⟨(R u121 Z2962 121),(R Z6922 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4570,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u30 30),(R Z5441 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,Z5752,Z2339,Z2339⟩,⟨Z3339,Z7137,Z3339,Z3339⟩⟩,⟨⟨Z638,(R Z4829 u96 96),Z638,Z638⟩,⟨(R Z1760 u100 100),(R (R Z5518 u93 93) u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2518 57),Z5860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R (R Z7421 u52 52) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5208 u22 22) u86 86) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5599 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u62 Z2783 62),(R (R Z6791 u52 52) u116 116),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3861,(R (R Z7716 u52 52) u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3931,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5228 u22 22) u86 86) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5625 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2859,Z6832,Z2859,Z2859⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4374 u93 93) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R Z5292 u22 22) u86 86),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R Z2213 u44 44),(R Z5694 u100 100),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u121 Z3048 121),(R Z6994 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z518,Z4700,Z518,Z518⟩,⟨(R Z1605 u93 93),Z5463,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2405,Z5785,Z2405,Z2405⟩,⟨Z3454,(R Z7248 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),Z4850,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1817,(R Z5544 u93 93),Z1817,Z1817⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z6527 u52 52) u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3739,(R (R Z7488 u52 52) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4010,(R (R Z7810 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5244 u22 22) u86 86) u96 96),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2064,(R Z5645 u96 96),Z2064,Z2064⟩,⟨Z2888,Z6858,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z335 7),(R Z4470 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R (R Z5308 u22 22) u86 86),Z1373,Z1373⟩,⟨(R u108 Z2269 108),Z5711,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7056,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z557,(R (R Z4778 u22 22) u86 86),Z557,Z557⟩,⟨(R u65 Z1692 65),Z5487,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2440,Z5817,Z2440,Z2440⟩,⟨Z3575,(R (R Z7285 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u14 Z762 14),Z4872,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1903,(R Z5568 u93 93),Z1903,Z1903⟩,⟨Z2659,Z6726,Z2659,Z2659⟩,⟨Z3786,(R (R Z7566 u52 52) u116 116),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4197 u22 22) u86 86) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5260 u22 22) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2105,(R Z5662 u100 100),Z2105,Z2105⟩,⟨(R u57 Z2940 57),Z6894,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4512 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1392,(R Z5429 u93 93),Z1392,Z1392⟩,⟨Z2295,Z5737,Z2295,Z2295⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7093 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4813 u93 93) u96 96),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1729,Z5506,Z1729,Z1729⟩,⟨(R (R Z2477 u44 44) u64 64),Z5836,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3619,(R Z7355 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z811,Z4890,Z811,Z811⟩,⟨Z1931,(R Z5586 u93 93),Z1931,Z1931⟩,⟨Z2744,(R Z6769 u28 28),Z2744,Z2744⟩,⟨Z3829,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4247 u22 22) u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5276 u22 22) u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R Z2159 u44 44),(R Z5678 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6927,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z436,Z4590,Z436,Z436⟩,⟨Z1554,(R Z5445 u100 100),Z1554,Z1554⟩,⟨(R (R Z2346 u110 110) u125 125),Z5762,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3382,Z7147,Z3382,Z3382⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4833 u96 96),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R Z1764 u100 100),(R (R Z5523 u93 93) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2538 121),Z5866,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3689,(R Z7445 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z864,(R (R Z5212 u22 22) u86 86),Z864,Z864⟩,⟨(R u7 Z1986 7),(R Z5603 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2825,(R (R Z6804 u52 52) u116 116),Z2825,Z2825⟩,⟨Z3866,(R Z7734 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3963,Z7771,(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5232 u22 22) u86 86) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2038,(R Z5630 u96 96),Z2038,Z2038⟩,⟨Z2864,(R Z6840 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z321 71),(R Z4399 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5296 u22 22) u86 86),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u108 Z2220 108),(R Z5698 u100 100),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u121 Z3058 121),Z7006,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z529,Z4712,Z529,Z529⟩,⟨(R (R Z1630 u30 30) u64 64),Z5468,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2413,Z5789,Z2413,Z2413⟩,⟨Z3471,(R Z7256 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),Z4856,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,(R Z5549 u93 93),Z1831,Z1831⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z6645 u52 52) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3758,(R Z7512 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4018,Z7826,(R u65 Z63 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5248 u22 22) u86 86) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2076,(R Z5650 u96 96),Z2076,Z2076⟩,⟨(R (R Z2904 u52 52) u64 64),(R (R Z6867 u52 52) u116 116),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4475 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1377,(R (R Z5312 u22 22) u86 86),Z1377,Z1377⟩,⟨(R u108 Z2275 108),Z5715,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u62 Z3188 62),Z7061,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z573,(R (R Z4782 u22 22) u86 86),Z573,Z573⟩,⟨(R u65 Z1700 65),Z5491,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2446,Z5821,Z2446,Z2446⟩,⟨Z3591,Z7294,Z3591,Z3591⟩⟩,⟨⟨(R u14 Z774 14),Z4877,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1911,(R Z5573 u93 93),Z1911,Z1911⟩,⟨(R Z2663 u116 116),Z6733,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3801,(R Z7590 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4206 u22 22) u86 86) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5264 u22 22) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z5666 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2945 57),Z6901,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4524,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1430,(R Z5433 u96 96),Z1430,Z1430⟩,⟨Z2310,Z5742,Z2310,Z2310⟩,⟨Z3319,(R Z7118 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u108 Z592 108),(R Z4821 u93 93),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1743,(R (R Z5510 u93 93) u96 96),Z1743,Z1743⟩,⟨(R u108 Z2487 108),Z5842,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3645,(R (R Z7368 u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),Z4894,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1950,(R (R Z5590 u96 96) u100 100),Z1950,Z1950⟩,⟨(R (R Z2766 u118 118) u125 125),Z6780,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3837,(R Z7688 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4316 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R Z5280 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u108 Z2164 108),(R Z5682 u100 100),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3020 57),(R Z6936 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z458 14),Z4614,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1560,(R Z5449 u100 100),Z1560,Z1560⟩,⟨(R u62 Z2356 62),Z5767,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3388,(R (R Z7161 u52 52) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z656 14),(R Z4837 u96 96),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1771,(R (R Z5527 u93 93) u100 100),Z1771,Z1771⟩,⟨(R u121 Z2547 121),Z5872,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z7453,Z3708,Z3708⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R Z5216 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1993 7),(R Z5609 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2830,Z6810,Z2830,Z2830⟩,⟨Z3875,(R Z7741 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3992,(R (R Z7780 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z5236 u22 22) u86 86) u96 96),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2046,(R Z5635 u96 96),Z2046,Z2046⟩,⟨Z2869,(R Z6845 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z326 71),(R Z4420 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1361,(R (R Z5300 u22 22) u86 86),Z1361,Z1361⟩,⟨(R u108 Z2224 108),(R Z5702 u100 100),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3071,(R (R Z7036 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z541,(R (R (R Z4770 u22 22) u86 86) u93 93),Z541,Z541⟩,⟨(R u1 Z1663 1),Z5475,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,Z5796,Z2429,Z2429⟩,⟨Z3512,(R (R Z7263 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z742 71),Z4861,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1871,(R Z5558 u93 93),Z1871,Z1871⟩,⟨(R Z2635 u52 52),Z6716,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4034,(R (R Z7846 u52 52) u116 116),(R u65 Z67 65)⟩,⟨(R u7 Z1143 7),(R (R (R Z5252 u22 22) u86 86) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2081 u100 100),(R Z5654 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z2927 u116 116) u118 118),(R (R Z6881 u52 52) u116 116),(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4486 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,(R Z5421 u93 93),Z1384,Z1384⟩,⟨(R u108 Z2284 108),Z5724,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3231,Z7070,Z3231,Z3231⟩⟩,⟨⟨(R u108 Z579 108),(R Z4801 u100 100),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1706,Z5496,Z1706,Z1706⟩,⟨Z2451,Z5825,Z2451,Z2451⟩,⟨Z3596,Z7299,Z3596,Z3596⟩⟩,⟨⟨Z791,Z4882,Z791,Z791⟩,⟨Z1921,(R Z5578 u93 93),Z1921,Z1921⟩,⟨Z2722,Z6749,Z2722,Z2722⟩,⟨Z3810,Z7605,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4219 u22 22) u86 86),Z159,Z159⟩,⟨(R u20 Z1187 20),(R (R Z5268 u22 22) u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2126 121),(R Z5670 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2955 121),(R (R Z6915 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4554,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1459,(R Z5437 u96 96),Z1459,Z1459⟩,⟨Z2320,Z5747,Z2320,Z2320⟩,⟨Z3328,(R Z7129 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z605 14),(R Z4825 u93 93),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1756,(R (R Z5514 u93 93) u96 96),Z1756,Z1756⟩,⟨Z2507,Z5852,Z2507,Z2507⟩,⟨Z3658,Z7400,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z845 65),Z4898,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1963,(R (R Z5595 u96 96) u100 100),Z1963,Z1963⟩,⟨(R Z2771 u125 125),Z6785,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3854,Z7704,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4334,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5284 u22 22) u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5686 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3030 57),Z6941,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u90 Z480 90),Z4644,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1574,(R Z5453 u100 100),Z1574,Z1574⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5776,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3425,Z7173,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z667 14),(R Z4841 u100 100),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨Z1791,(R (R Z5531 u93 93) u100 100),Z1791,Z1791⟩,⟨Z2556,(R (R Z6021 u52 52) u116 116),Z2556,Z2556⟩,⟨Z3715,Z7461,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5220 u22 22) u86 86),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2007 71),(R Z5613 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2850,Z6815,Z2850,Z2850⟩,⟨Z3879,(R Z7747 u28 28),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z19 65)⟩,⟨Z961,(R (R (R Z5225 u22 22) u86 86) u93 93),Z961,Z961⟩,⟨(R u71 Z2018 71),(R Z5619 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2856,(R Z6829 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z306 7),Z4364,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u90 Z1317 90),(R (R Z5289 u22 22) u86 86),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2209,(R Z5691 u100 100),Z2209,Z2209⟩,⟨(R u121 Z3045 121),(R (R Z6990 u52 52) u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z503,Z4670,Z503,Z503⟩,⟨(R (R Z1602 u93 93) u96 96),Z5458,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2402,Z5781,Z2402,Z2402⟩,⟨Z3439,(R (R Z7213 u52 52) u116 116),Z3439,Z3439⟩⟩,⟨⟨(R u7 Z713 7),(R Z4846 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),(R Z5540 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2584 u52 52),(R Z6493 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3735,(R (R Z7477 u52 52) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4002 u100 100),(R (R Z7801 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R Z1046 u22 22),(R (R (R Z5241 u22 22) u86 86) u96 96),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2054,(R Z5640 u96 96),Z2054,Z2054⟩,⟨Z2876,Z6853,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z331 71),(R Z4442 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1369,(R (R Z5305 u22 22) u86 86),Z1369,Z1369⟩,⟨Z2232,(R Z5707 u100 100),Z2232,Z2232⟩,⟨(R u108 Z3107 108),(R (R Z7051 u52 52) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z547,(R (R Z4775 u22 22) u86 86),Z547,Z547⟩,⟨(R u1 Z1675 1),Z5482,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2435,Z5814,Z2435,Z2435⟩,⟨Z3525,(R (R Z7276 u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z751 71),Z4868,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,(R Z5565 u93 93),Z1899,Z1899⟩,⟨Z2656,Z6723,Z2656,Z2656⟩,⟨Z3780,(R (R Z7550 u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4193 u22 22) u86 86),Z87,Z87⟩,⟨(R u71 Z1158 71),(R (R (R Z5257 u22 22) u86 86) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2091 57),(R Z5659 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2937 57),(R Z6891 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4503 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,(R Z5426 u93 93),Z1389,Z1389⟩,⟨(R u108 (R Z2292 u100 100) 108),Z5731,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3255,Z7077,Z3255,Z3255⟩⟩,⟨⟨(R u108 Z585 108),Z4810,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1723,Z5502,Z1723,Z1723⟩,⟨Z2463,Z5833,Z2463,Z2463⟩,⟨Z3616,(R (R Z7351 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),Z4887,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1926,(R Z5583 u93 93),Z1926,Z1926⟩,⟨Z2740,(R (R Z6762 u52 52) u116 116),Z2740,Z2740⟩,⟨Z3825,(R (R Z7616 u52 52) u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4240 u22 22) u86 86),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1202,(R (R Z5273 u22 22) u86 86),Z1202,Z1202⟩,⟨Z2145,(R Z5675 u100 100),Z2145,Z2145⟩,⟨(R u121 Z2963 121),Z6923,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4578,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u30 30),(R Z5442 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5758,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3341,Z7142,Z3341,Z3341⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4830 u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1761 u100 100),(R (R Z5519 u93 93) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2521 57),Z5862,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3672,Z7435,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5209 u22 22) u86 86) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5600 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u62 Z2786 62),(R Z6796 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3862,(R (R Z7725 u52 52) u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3939,(R Z7767 u28 28),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5229 u22 22) u86 86) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),(R Z5626 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2860,Z6834,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z318 71),(R Z4379 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z5293 u22 22) u86 86),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u108 Z2216 108),(R Z5695 u100 100),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z3055 121),(R Z6998 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z519,Z4702,Z519,Z519⟩,⟨Z1614,Z5465,Z1614,Z1614⟩,⟨Z2407,Z5786,Z2407,Z2407⟩,⟨Z3456,(R Z7249 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),Z4852,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,(R Z5546 u93 93),Z1819,Z1819⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6533 u28 28),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3741,(R Z7491 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4012,(R (R Z7815 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R (R Z5245 u22 22) u86 86) u96 96),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2070,(R Z5646 u96 96),Z2070,Z2070⟩,⟨Z2894,Z6860,Z2894,Z2894⟩⟩,⟨⟨(R u7 Z336 7),(R Z4472 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1374,(R (R Z5309 u22 22) u86 86),Z1374,Z1374⟩,⟨(R u108 Z2271 108),Z5712,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7058 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4779 u22 22) u86 86),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1694 65),Z5488,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2441,Z5818,Z2441,Z2441⟩,⟨Z3577,(R (R Z7290 u52 52) u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u14 Z770 14),Z4874,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1905,(R Z5569 u93 93),Z1905,Z1905⟩,⟨(R Z2660 u116 116),Z6728,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3787,(R Z7578 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4199 u22 22) u86 86) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5261 u22 22) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z5663 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z6895,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4514,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,(R Z5430 u93 93),Z1393,Z1393⟩,⟨Z2302,Z5739,Z2302,Z2302⟩,⟨(R (R Z3260 u125 125) u128 128),Z7100,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z589,(R (R Z4814 u93 93) u100 100),Z589,Z589⟩,⟨Z1731,Z5507,Z1731,Z1731⟩,⟨(R (R Z2479 u44 44) u64 64),Z5837,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3620,(R Z7359 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),Z4891,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R (R Z5587 u96 96) u100 100),Z1937,Z1937⟩,⟨Z2757,Z6771,Z2757,Z2757⟩,⟨Z3830,(R (R Z7671 u52 52) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4248 u22 22) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5277 u22 22) u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R Z2160 u44 44),(R Z5679 u100 100),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6932,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,Z4594,Z440,Z440⟩,⟨Z1555,(R Z5446 u100 100),Z1555,Z1555⟩,⟨(R Z2347 u125 125),Z5763,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,(R (R Z7150 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z651 u93 93),(R Z4834 u96 96),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1765,(R (R Z5524 u93 93) u100 100),Z1765,Z1765⟩,⟨(R u121 Z2541 121),Z5868,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,(R Z7446 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u20 Z868 20),(R (R Z5213 u22 22) u86 86),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1987 7),(R Z5606 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2826,Z6807,Z2826,Z2826⟩,⟨Z3868,(R Z7736 u28 28),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3983 u22 22) u86 86),(R (R Z7774 u52 52) u116 116),(R u65 Z28 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5233 u22 22) u86 86) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2041,(R Z5631 u96 96),Z2041,Z2041⟩,⟨Z2865,(R Z6841 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R u71 Z322 71),(R Z4410 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1341,(R (R Z5297 u22 22) u86 86),Z1341,Z1341⟩,⟨(R u108 Z2221 108),(R Z5699 u100 100),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨(R u121 Z3059 121),(R (R Z7007 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z535,Z4722,Z535,Z535⟩,⟨(R (R Z1631 u28 28) u64 64),Z5470,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2423,Z5790,Z2423,Z2423⟩,⟨Z3501,Z7257,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z736 71),Z4857,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5550 u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2613,Z6713,Z2613,Z2613⟩,⟨Z3759,Z7515,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4022,(R (R Z7830 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u7 Z1137 7),(R (R (R Z5249 u22 22) u86 86) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2077 u100 100),(R Z5651 u96 96),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2914,Z6869,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z340 7),(R Z4476 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1378,(R (R Z5418 u93 93) u96 96),Z1378,Z1378⟩,⟨(R u108 Z2278 108),Z5716,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u62 Z3191 62),Z7063,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z575,(R (R Z4783 u22 22) u86 86),Z575,Z575⟩,⟨(R u65 Z1701 65),Z5492,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2448,Z5822,Z2448,Z2448⟩,⟨Z3593,Z7295,Z3593,Z3593⟩⟩,⟨⟨Z777,Z4878,Z777,Z777⟩,⟨Z1914,(R Z5574 u93 93),Z1914,Z1914⟩,⟨(R Z2664 u116 116),(R Z6738 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3803,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4208 u22 22) u86 86) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5265 u22 22) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z5667 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z402 1),Z4526,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u90 Z1436 90),(R Z5434 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2316,Z5744,Z2316,Z2316⟩,⟨Z3321,Z7119,Z3321,Z3321⟩⟩,⟨⟨Z593,(R Z4822 u93 93),Z593,Z593⟩,⟨Z1744,(R (R Z5511 u93 93) u96 96),Z1744,Z1744⟩,⟨Z2489,Z5845,Z2489,Z2489⟩,⟨Z3647,(R (R Z7375 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z828 1),Z4895,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1951,(R (R Z5591 u96 96) u100 100),Z1951,Z1951⟩,⟨(R (R Z2767 u118 118) u125 125),Z6782,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3839,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4318 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5281 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2166 108),(R Z5683 u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3021 57),Z6937,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4618,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1562,(R Z5450 u100 100),Z1562,Z1562⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5769,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3390,(R (R Z7165 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z657 14),(R Z4838 u100 100),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1773,(R (R Z5528 u93 93) u100 100),Z1773,Z1773⟩,⟨(R u121 Z2548 121),(R Z5989 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,Z7456,Z3710,Z3710⟩⟩,⟨⟨Z917,(R (R Z5217 u22 22) u86 86),Z917,Z917⟩,⟨(R u7 Z1995 7),(R Z5610 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2836,Z6811,Z2836,Z2836⟩,⟨Z3876,(R Z7743 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3994 u93 93),Z7788,(R u65 Z32 65)⟩,⟨Z1023,(R (R (R Z5237 u22 22) u86 86) u96 96),Z1023,Z1023⟩,⟨Z2047,(R Z5636 u96 96),Z2047,Z2047⟩,⟨Z2872,(R (R (R Z6846 u28 28) u52 52) u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4422 u96 96) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R (R Z5301 u22 22) u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2225 108),(R Z5703 u100 100),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7037,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z543,(R (R (R Z4771 u22 22) u86 86) u96 96),Z543,Z543⟩,⟨(R u1 Z1666 1),Z5476,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2430,Z5800,Z2430,Z2430⟩,⟨Z3519,Z7265,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z745 71),Z4862,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,(R Z5559 u93 93),Z1879,Z1879⟩,⟨(R Z2637 u52 52),Z6718,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3764,Z7531,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4038,(R (R Z7848 u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5253 u22 22) u86 86) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2082 u100 100),(R Z5655 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z6883 u52 52) u116 116),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4490 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1385,(R Z5422 u93 93),Z1385,Z1385⟩,⟨(R u108 Z2287 108),Z5725,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3232 u64 64),(R Z7072 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z580,Z4802,Z580,Z580⟩,⟨Z1712,Z5497,Z1712,Z1712⟩,⟨Z2452,Z5826,Z2452,Z2452⟩,⟨Z3610,Z7300,Z3610,Z3610⟩⟩,⟨⟨Z802,Z4883,Z802,Z802⟩,⟨Z1922,(R Z5579 u93 93),Z1922,Z1922⟩,⟨Z2723,(R Z6754 u28 28),Z2723,Z2723⟩,⟨Z3817,Z7607,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4227 u22 22) u86 86),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1189 20),(R (R Z5269 u22 22) u86 86),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 Z2128 121),(R Z5671 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2956 121),Z6918,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4562,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R Z5438 u96 96),Z1461,Z1461⟩,⟨Z2332,Z5748,Z2332,Z2332⟩,⟨Z3333,(R Z7130 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z4826 u96 96) u100 100),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1757,(R (R Z5515 u93 93) u96 96),Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z5855,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R (R Z7409 u52 52) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),Z4901,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5596 u96 96) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u62 Z2774 62),Z6786,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3858,Z7707,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),Z4340,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 Z1276 121),(R (R Z5285 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2189,(R Z5687 u100 100),Z2189,Z2189⟩,⟨(R u57 Z3031 57),(R (R Z6944 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u90 Z482 90),Z4646,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1597,Z5454,Z1597,Z1597⟩,⟨(R u62 Z2365 62),Z5777,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3427,(R (R Z7186 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u14 Z670 14),(R Z4842 u100 100),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1802,(R Z5534 u93 93),Z1802,Z1802⟩,⟨Z2560,(R (R Z6023 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3716,Z7465,Z3716,Z3716⟩⟩,⟨⟨Z930,(R (R Z5221 u22 22) u86 86),Z930,Z930⟩,⟨(R u71 Z2010 71),(R Z5614 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2852,(R (R Z6816 u52 52) u116 116),Z2852,Z2852⟩,⟨Z3880,(R Z7749 u28 28),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35375 ok35375)
