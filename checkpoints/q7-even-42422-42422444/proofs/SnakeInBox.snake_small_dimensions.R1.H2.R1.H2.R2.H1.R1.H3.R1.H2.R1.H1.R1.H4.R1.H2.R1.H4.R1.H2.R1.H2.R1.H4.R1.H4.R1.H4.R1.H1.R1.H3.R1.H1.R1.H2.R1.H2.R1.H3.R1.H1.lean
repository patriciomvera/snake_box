import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s33777 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211601) (lf 8191102050933888303130) (lf 155653)) (node (lf 11208532131) (lf 918820094346887196) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 125352782102582) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1603338648727339076) (lf 972870987127914538) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1663115) (lf 954848891969896476) (lf 999889284209819684) (lf 1663115)) (node (lf 12550791339) (lf 918836583665713192) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 954875279644983372) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723248842) (lf 666609717644263436) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14161240211) (lf 1080962874132037643) (lf 7969930297422576746566) (lf 14161240211)) (node (lf 1080961229026328720) (lf 7822257251347178405932) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855378520966094717072) (lf 1117012562409160794) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523817079) (lf 6124994653782087483412) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 119855828156506) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 8855392017465150701620) (lf 12685058205) (lf 12685058205)) (node (lf 136903762026697) (lf 882786899952435220) (lf 136903762026697) (lf 136903762026697)) (node (lf 3440925) (lf 693636812966674454) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597575) (lf 3391835) (lf 747685506053357600) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8855419025868775440412) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 102261024538682) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273252903) (lf 936849886690279480) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 98965375057960) (lf 7969876236634862157862) (lf 385035)) (node (lf 103915728511141) (lf 112156629106728) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510062301325) (lf 981901273039814740) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826572574823) (lf 6272586616372495335436) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 810733704834072708) (lf 9328918582) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387139475112755220) (lf 8855392013067104190508) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531272257522515988) (lf 1117024657037197408) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905775325369) (lf 6272613642368306118676) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 121506572230797) (lf 1117024658043895920) (lf 121506572230797) (lf 121506572230797)) (node (lf 12685090977) (lf 98964503003188) (lf 12685090977) (lf 12685090977)) (node (lf 122610245066955) (lf 909809597228335126) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 7231871356900223533078) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074084997) (lf 3211625) (lf 999887085186564128) (lf 11074084997)) (node (lf 88858040197222780681601030) (lf 837764092583575592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57730333745221) (lf 918844283602698312) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 909835985507401798) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695903) (lf 9060728872) (lf 828759095439196208) (lf 1695903)) (node (lf 4228259887) (lf 8456421416) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 116556689047636) (lf 6375989323) (lf 6375989323)) (node (lf 132507192107217) (lf 7305649320498383061004) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825393685) (lf 1117002667811340360) (lf 3825393685) (lf 3825393685)) (node (lf 1515577) (lf 9150620983040286703660) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 134704671031384) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 991329) (lf 738671709728833556) (lf 991329) (lf 991329))) (node (node (lf 4228128799) (lf 85770363011100) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1117002666804314166) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 891800696276959264) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 828744801788035094) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3473785) (lf 7969786163542802956324) (lf 1630343)) (node (lf 31339370061861) (lf 98962489376808) (lf 31339370061861) (lf 31339370061861)) (node (lf 972891882211819656) (lf 109959619280968) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66527500738601) (lf 130851011412072) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14026940553) (lf 837768496066019380) (lf 936849884542795832) (lf 14026940553)) (node (lf 16040452263) (lf 1117024657037197352) (lf 16040452263) (lf 16040452263)) (node (lf 53331750412365) (lf 126450683084886) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 792710507210866700) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 116557561708628) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414162721943142426) (lf 837768492509249588) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 5973401685) (lf 855760904141651980) (lf 5973401685) (lf 5973401685)) (node (lf 3162383) (lf 8781478922788425629716) (lf 3162383) (lf 3162383))) (node (node (lf 14966579351) (lf 810733703289798684) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853827) (lf 126450683002934) (lf 117111478853827) (lf 117111478853827)) (node (lf 6510338129) (lf 90169081135140) (lf 6510338129) (lf 6510338129)) (node (lf 3195205) (lf 8781587010278994346006) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3375445) (lf 8191327230915257237530) (lf 548875)) (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 131949851967542) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1603338648727093284) (lf 882802293115224112) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81000833945388945089052676) (lf 85771235803164) (lf 7010591501604692099110) (lf 81000833945388945089052676)) (node (lf 26941055131685) (lf 1116994970222805032) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 1080976068271849548) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857051963562) (lf 6124994649384040972300) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3557007381) (lf 102263909990454) (lf 8191327255104513048646) (lf 3557007381)) (node (lf 3959873587) (lf 900814489917128748) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1026940570264436826) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 7010438369321756573716) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 126450683084811) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 98962489655348) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16644776136) (lf 972858892500008980) (lf 16644776136) (lf 16644776136)) (node (lf 3227941) (lf 720658410730946582) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3277151) (lf 7969786161343779700768) (lf 1335443)) (node (lf 99517413499013) (lf 1116978477548699676) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 1035930175722487866) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108203214782563847118798886) (lf 1071957875511640120) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187979) (lf 116557292929064) (lf 891803992664358950) (lf 1187979)) (node (lf 130304007577741) (lf 1117004865827602472) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 1080980466318360660) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194319) (lf 8191048000041778364428) (lf 16175194319) (lf 16175194319))) (node (node (lf 7822230220957683957892) (lf 9329164342) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 1035922479141011500) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307530437) (lf 9150621013826612281444) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905573990584) (lf 7969714097152671875092) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 103914654638221) (lf 136348771008632) (lf 103914654638221) (lf 103914654638221)) (node (lf 104466222612640) (lf 9150666023434607001652) (lf 104466222612640) (lf 104466222612640)) (node (lf 999920078253867210) (lf 82472499740694) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457325) (lf 8191102048734865047574) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3162479) (lf 6789149506826970382372) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 94563771711528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 954873080621727816) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498697) (lf 108860778807366) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731789) (lf 918828887084204043) (lf 972874283515314224) (lf 2214731789)) (node (lf 7449468971) (lf 125351037239336) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 9150621005030519259220) (lf 7449862223) (lf 7449862223)) (node (lf 132507124990160) (lf 6789149493632830849036) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 5973155863) (lf 1080976068271767563) (lf 5973155863) (lf 5973155863)) (node (lf 3825655849) (lf 1116987274044571692) (lf 3825655849) (lf 3825655849)) (node (lf 52232775720983) (lf 1103483074781839396) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293443) (lf 7969741118750436147220) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 8412490002516081475612) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 112158642372662) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451415) (lf 87970057879584) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424567) (lf 8191210135125922136086) (lf 3424567) (lf 3424567)))) (node (node (node (lf 900799099506311300) (lf 3416479) (lf 7453340379872779288612) (lf 900799099506311300)) (node (lf 89464347826477860678582308) (lf 1116991671687872552) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12175202411205714526218) (lf 1026930674659786824) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129453998121) (lf 6051198665889813790732) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1204243) (lf 954862082686615563) (lf 8781650079365475319864) (lf 1204243)) (node (lf 11215841098488869093392) (lf 6862999537914772619308) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298487368) (lf 1035953265466703958) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 2023651) (lf 7453340366678639755276) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 6443155467) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844221098) (lf 7822320306140008218676) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 5973401673) (lf 936825697434468364) (lf 5973401673) (lf 5973401673)) (node (lf 3326223) (lf 7969876226739257507860) (lf 3326223) (lf 3326223))) (node (node (lf 2214830097) (lf 85768349859868) (lf 2214830097) (lf 2214830097)) (node (lf 125908377182403) (lf 119853210615862) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 855775197792813094) (lf 6913040483) (lf 6913040483)) (node (lf 3227975) (lf 999881587628425238) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3490133) (lf 6789140497428692369440) (lf 1106053)) (node (lf 15235113123) (lf 981870486714236956) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 900822186498523194) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099008066820260004) (lf 972874285662797872) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95118293049477) (lf 85768349646859) (lf 7674674288259443916838) (lf 95118293049477)) (node (lf 1351106279510458404) (lf 109956934729768) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724082829) (lf 1117004865827766348) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 7231799293808627335180) (lf 1941677) (lf 1941677))) (node (node (lf 46732801187861) (lf 116553870131211) (lf 972891875701358672) (lf 46732801187861)) (node (lf 12550824099) (lf 918828888426643500) (lf 12550824099) (lf 12550824099)) (node (lf 14698586323) (lf 1117012562812010586) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 6051225691885624573972) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279038238836817932) (lf 136348770959456) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015844126878) (lf 98964502921268) (lf 105015844126878) (lf 105015844126878)) (node (lf 1558297154224275530) (lf 720658412878430230) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260711) (lf 6789140491931134230550) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3375461) (lf 855771897110446112) (lf 1089541)) (node (lf 810742502000967812) (lf 9150611967044938924060) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 8855464078357723643962) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 104462732296254) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 9060483112) (lf 8781587019075087368230) (lf 1695889)) (node (lf 8707709976289488486564) (lf 1026937269984591912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854107422429315212) (lf 8412697198885266473044) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911055) (lf 6493974566855176880140) (lf 16040911055) (lf 16040911055))) (node (node (lf 5838725143) (lf 1080966172666970123) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424645268) (lf 981879285223211052) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 1117018060370149476) (lf 117112149942421) (lf 117112149942421)) (node (lf 134156258083004) (lf 6493992585651732906004) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 6936696433977169445004) (lf 900805692213231644) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1597507) (lf 102261024309302) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 891797397742075930) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244337) (lf 8191120063133374562326) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 747687705076613156) (lf 7231862348606289805445)) (node (lf 126455515504774) (lf 1080958476085461032) (lf 126455515504774) (lf 126455515504774)) (node (lf 119311039013061) (lf 1117002666804428872) (lf 119311039013061) (lf 119311039013061)) (node (lf 62129454243881) (lf 111059802062922) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5436088337) (lf 94567328907308) (lf 855785091249979448) (lf 5436088337)) (node (lf 11879702699) (lf 8456503336) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 1117009264277127252) (lf 16040730831) (lf 16040730831)) (node (lf 132506990543024) (lf 747674510937079820) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 5973155873) (lf 116557561380948) (lf 5973155873) (lf 5973155873)) (node (lf 66524279119913) (lf 98961818304564) (lf 66524279119913) (lf 66524279119913)) (node (lf 65426780905495) (lf 666609719791747084) (lf 65426780905495) (lf 65426780905495)) (node (lf 3547567) (lf 7674611227969055965204) (lf 3547567) (lf 3547567))) (node (node (lf 10805829787) (lf 7379508363183486566428) (lf 10805829787) (lf 10805829787)) (node (lf 46734412161093) (lf 1026937269984591926) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967062734) (lf 828752500516913188) (lf 14967062734) (lf 14967062734)) (node (lf 3506491) (lf 7969876227838769135638) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1138699) (lf 85764591550475) (lf 882795693897973796) (lf 1138699)) (node (lf 1400875) (lf 116553870131240) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 9150666034429723279432) (lf 13758980291) (lf 13758980291)) (node (lf 108807751488355205353373736) (lf 6789068428839538032652) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10134659219) (lf 98965375336500) (lf 8191327250706466537534) (lf 10134659219)) (node (lf 11216124826914795094032) (lf 810742497369554988) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901350691461298454544) (lf 1080990361923141718) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859763) (lf 8781541968785162420236) (lf 1859763) (lf 1859763))) (node (node (lf 120407194820755) (lf 131950455947350) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548475) (lf 918833285802065972) (lf 1548475) (lf 1548475)) (node (lf 6510288981) (lf 675621317093015572) (lf 6510288981) (lf 6510288981)) (node (lf 3408153) (lf 7969903248337021779988) (lf 3408153) (lf 3408153))) (node (node (lf 10805813393) (lf 837755299040804892) (lf 10805813393) (lf 10805813393)) (node (lf 125908377215173) (lf 125351037239350) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 972868788104658982) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 6272613645666841002010) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 738678306798600224) (lf 1597573)) (node (lf 55528357437477) (lf 1080949679992782876) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 954865381355978810) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892455) (lf 855785093397463096) (lf 1892455) (lf 1892455))) (node (node (lf 7526974222789667537028) (lf 1080949679992307723) (lf 8781478932684030279718) (lf 7526974222789667537028)) (node (lf 97318390292621) (lf 1080973869248479272) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 9150621000632472748108) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906676941) (lf 8191029985643268849676) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516339626117) (lf 119852807667723) (lf 999917871512141912) (lf 99516339626117)) (node (lf 1387139475112869924) (lf 954857684774584364) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14698569875) (lf 125352782102624) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 7010456383720266088468) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682651) (lf 1080989262411497483) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819308721) (lf 1026919677798645812) (lf 12819308721) (lf 12819308721)) (node (lf 122610379350219) (lf 828744803935518742) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408169) (lf 8191093041535610290198) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483200005) (lf 3506533) (lf 936836690403262496) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1080949680932519964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 918844281589432392) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846534) (lf 972885280779075652) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302663) (lf 126452897726504) (lf 8781650069469870669862) (lf 1302663)) (node (lf 8707709976289488437388) (lf 119852807929896) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465223) (lf 1026937269984690260) (lf 5436465223) (lf 5436465223)) (node (lf 62129856913489) (lf 7674566187574735667212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 86871553228934) (lf 109960223260744) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638307581975) (lf 8486529189186280128556) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510330671253) (lf 134700107628564) (lf 121510330671253) (lf 121510330671253)) (node (lf 1040505) (lf 7453223277486374420500) (lf 1040505) (lf 1040505))) (node (node (lf 8117414157133615890572) (lf 85768349745180) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6644392003) (lf 954873077803057206) (lf 6644392003) (lf 6644392003)) (node (lf 14832804045) (lf 747685508200841248) (lf 14832804045) (lf 14832804045)) (node (lf 3375413) (lf 7969786155846221561878) (lf 3375413) (lf 3375413)))) (node (node (node (lf 581639) (lf 3506547) (lf 8191120070829955956772) (lf 581639)) (node (lf 57727112241189) (lf 918833285130780712) (lf 57727112241189) (lf 57727112241189)) (node (lf 972891882211819716) (lf 1026930672914923592) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 66528037642341) (lf 999917873659625560) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879456909) (lf 94567329153068) (lf 8781532985775163473976) (lf 11879456909)) (node (lf 11745452199) (lf 125352782102568) (lf 11745452199) (lf 11745452199)) (node (lf 14966972615) (lf 1080983764853276758) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 7969759128750899150860) (lf 811091) (lf 811091))) (node (node (lf 1261056277933719572) (lf 116554675683339) (lf 1261056277933719572) (lf 1261056277933719572)) (node (lf 16644513972) (lf 1080962874132054068) (lf 16644513972) (lf 16644513972)) (node (lf 1777753) (lf 738667313829806092) (lf 1777753) (lf 1777753)) (node (lf 3244301) (lf 7674674278363839266836) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 8412526031313100505116) (lf 10671579287) (lf 10671579287)) (node (lf 97926090784102505085681668) (lf 116556688949302) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14966964382) (lf 909817293809729572) (lf 14966964382) (lf 14966964382)) (node (lf 3309887) (lf 7674755344256643710998) (lf 3309887) (lf 3309887)))) (node (node (node (lf 614411) (lf 85765531074571) (lf 8191291207615796346916) (lf 614411)) (node (lf 102816082665643) (lf 125351036895272) (lf 102816082665643) (lf 102816082665643)) (node (lf 8043708269824413548682) (lf 954875277631717452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878283) (lf 7453151215494289850380) (lf 16040878283) (lf 16040878283))) (node (node (lf 10403111059) (lf 98962489376779) (lf 891820485338775620) (lf 10403111059)) (node (lf 11879686289) (lf 94564442882092) (lf 11879686289) (lf 11879686289)) (node (lf 132505178579089) (lf 136347898544214) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007269) (lf 1071933684510949388) (lf 2007269) (lf 2007269))) (node (node (lf 8043492070650799079562) (lf 9329164374) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548469) (lf 954862082821095476) (lf 1548469) (lf 1548469)) (node (lf 66526963769417) (lf 747678911131074580) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277083) (lf 8781623037976501747732) (lf 3277083) (lf 3277083))) (node (node (lf 2885984291) (lf 900805693824106524) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 8456503350) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859779) (lf 792727002032767018) (lf 1859779) (lf 1859779)) (node (lf 3440973) (lf 6272631660065350516762) (lf 3440973) (lf 3440973)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 7453250302382673575962) (lf 286725)) (node (lf 11476967587) (lf 954848888681562140) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 1080990361923141686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1603338648727339044) (lf 93467616018474) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1155085) (lf 954848888546885643) (lf 6789167522324991524902) (lf 1155085)) (node (lf 12550758563) (lf 102260353220648) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 112156629188684) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723248810) (lf 8781316788803793485836) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7748434236364146507923) (lf 1116991672695062580) (lf 8191291226307494019142) (lf 7748434236364146507923)) (node (lf 1466419) (lf 837764095133827116) (lf 1466419) (lf 1466419)) (node (lf 1080978823360118928) (lf 119855223930970) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147495) (lf 6272568606372032331796) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 119856096591962) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 9150539922645040398388) (lf 12684992669) (lf 12684992669)) (node (lf 14564360392) (lf 891794099207192596) (lf 14564360392) (lf 14564360392)) (node (lf 3490077) (lf 6125039690877872898070) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3440987) (lf 7231916398394055458848) (lf 1204363)) (node (lf 99517413499043) (lf 981870489130188828) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 1080966172667199546) (lf 127007486173379) (lf 127007486173379)) (node (lf 56631493189671) (lf 972878683709308984) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647199) (lf 9060139048) (lf 7674737338654227218470) (lf 647199)) (node (lf 97318390243469) (lf 1026932871938015272) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 116554675699796) (lf 130306155323533) (lf 130306155323533)) (node (lf 13503521126143398363182) (lf 7010456379322219577356) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 954848892909928580) (lf 126452897726518) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973740197) (lf 9150539918246993887276) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531270608053633044) (lf 131949851967584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136905708437720) (lf 6493974571253223391252) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88521223348365) (lf 131949851967499) (lf 88521223348365) (lf 88521223348365)) (node (lf 12685025441) (lf 8855464075059188760628) (lf 12685025441) (lf 12685025441)) (node (lf 122610245066907) (lf 936831194992607254) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 7305658333195195957270) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 1071944679627227168) (lf 13221568645)) (node (lf 88859811084653856798556166) (lf 900814488306286632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 954873077937373256) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870067985174806694) (lf 936857583271673926) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 8456044555) (lf 8191246178216592326704) (lf 1695919)) (node (lf 7449485359) (lf 119853210615848) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 8855464092651374805076) (lf 7449731147) (lf 7449731147)) (node (lf 132507192107185) (lf 7969732107153134878732) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972877333) (lf 109960223506504) (lf 5972877333) (lf 5972877333)) (node (lf 31339772813353) (lf 1035922480751755308) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834291348) (lf 16442785896) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 925793) (lf 6789149498030877360148) (lf 925793) (lf 925793))) (node (node (lf 6375612447) (lf 6641602571436743295004) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 109959619084342) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 936836692550746144) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 8781478923887937257494) (lf 3522869) (lf 3522869)))) (node (node (node (lf 110510650499205) (lf 3506553) (lf 792723701350400036) (lf 110510650499205)) (node (lf 57727649128485) (lf 1026919677798285352) (lf 57727649128485) (lf 57727649128485)) (node (lf 972891882211803272) (lf 8486529204579442917448) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 57731139051561) (lf 5534689831825006821388) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11879587985) (lf 900818890580885556) (lf 8781587028970692018232) (lf 11879587985)) (node (lf 16040583343) (lf 131949851967528) (lf 16040583343) (lf 16040583343)) (node (lf 62127843418185) (lf 131948912312406) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007267) (lf 8191183108030599725068) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 119855827861590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 837768493180338228) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769431) (lf 882782501905924108) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 7969849205141493235732) (lf 3211535) (lf 3211535))) (node (node (lf 14966841503) (lf 837755296490635292) (lf 14966841503) (lf 14966841503)) (node (lf 125907571876035) (lf 131948912230454) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332689952801) (lf 1071946880395362340) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227973) (lf 8191327228716233981974) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3391829) (lf 972862188887408666) (lf 286739)) (node (lf 12013854883) (lf 8855392004271011168284) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 136347898544182) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 891809492369981488) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000834017446539126980612) (lf 981870486713761803) (lf 7231952430489609371686) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 102263037575208) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 112158642454604) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974509) (lf 6272568601973985820684) (lf 1974509) (lf 1974509))) (node (node (lf 5704491029) (lf 109960223064118) (lf 972886378143219782) (lf 5704491029)) (node (lf 12550840499) (lf 900814491930394668) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1035947769519194202) (lf 5839167571) (lf 5839167571)) (node (lf 8523800663) (lf 7305586274501646270484) (lf 8523800663) (lf 8523800663))) (node (node (lf 10477894764999764770828) (lf 131948912312331) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11732696719070564040734) (lf 1026919677798563892) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 136354006204616) (lf 999880490264281108) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162407) (lf 6125057705276382412822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3318163) (lf 792721502327144480) (lf 1597587)) (node (lf 125906229502117) (lf 85770363469852) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177416278150) (lf 1080966172667281466) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 891817188951375934) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 116557561364520) (lf 7969930279830390702118) (lf 1187975)) (node (lf 103915460010125) (lf 112158642372648) (lf 103915460010125) (lf 103915460010125)) (node (lf 8117504253868195217548) (lf 1117009263874195540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175194287) (lf 6051252709085342334988) (lf 16175194287) (lf 16175194287))) (node (node (lf 954862087519248516) (lf 954865384912748602) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9002857885867424759972) (lf 1080958476085805100) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311307530389) (lf 1035953267077333092) (lf 119311307530389) (lf 119311307530389)) (node (lf 1941725) (lf 720657311219318804) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 774704900767809564) (lf 121506840682637) (lf 121506840682637)) (node (lf 104466222547104) (lf 1080962875072053300) (lf 104466222547104) (lf 104466222547104)) (node (lf 999920078253867162) (lf 720660611901685786) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506477) (lf 747680008495218710) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 7010510435711887654948) (lf 11074183301)) (node (lf 95668720124038) (lf 94564442800168) (lf 95668720124038) (lf 95668720124038)) (node (lf 119311039013063) (lf 981894675970048072) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731273498665) (lf 1071965572093034566) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473613) (lf 954857688331354156) (lf 8781623053369664536624) (lf 3288473613)) (node (lf 4228243495) (lf 126450683084840) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 1035944470984310868) (lf 14027448523) (lf 14027448523)) (node (lf 132507124990128) (lf 7305658327697637818380) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 3825475605) (lf 1117004865827602443) (lf 3825475605) (lf 3825475605)) (node (lf 66524279136297) (lf 837768490630168628) (lf 66524279136297) (lf 66524279136297)) (node (lf 48934106488855) (lf 1103496270263746616) (lf 48934106488855) (lf 48934106488855)) (node (lf 3318163) (lf 747678908983590932) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 774704906270769180) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 116554004594742) (lf 15235375299) (lf 15235375299)) (node (lf 105784551419033653416149022) (lf 747687707224096804) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3522871) (lf 855766399552307222) (lf 3522871) (lf 3522871)))) (node (node (node (lf 109960357789828) (lf 3383707) (lf 7969849213937586257956) (lf 109960357789828)) (node (lf 10920940896786378440740) (lf 98964502642728) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12175256455500754599946) (lf 8855473093253559795784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500509225) (lf 6124985642184786214924) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1543675923) (lf 954862086377865268) (lf 1071957873766760504) (lf 1543675923)) (node (lf 11216124826914795126824) (lf 7379508371979579588652) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 101553310987325458780586000) (lf 1080989262411497558) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 7453376395475658784780) (lf 2023635) (lf 2023635))) (node (node (lf 102814874558611) (lf 9328918614) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221082) (lf 900818887963639860) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8120901719) (lf 972854494453497868) (lf 8120901719) (lf 8120901719)) (node (lf 3227927) (lf 7969885233938512265236) (lf 3227927) (lf 3227927))) (node (node (lf 6509830173) (lf 85770363125788) (lf 6509830173) (lf 6509830173)) (node (lf 117111747322053) (lf 1026940568519524406) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 882796795557085222) (lf 15504023779) (lf 15504023779)) (node (lf 3260743) (lf 1071939182069088278) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 7305649331493499338784) (lf 1138821)) (node (lf 8338730055520019054755) (lf 85768350122012) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 918836585008037946) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099004218327990436) (lf 999895883427070000) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112710479093893) (lf 85771235885084) (lf 7969822193439333613606) (lf 112710479093893)) (node (lf 1351104630041640972) (lf 109957605818408) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121509793849541) (lf 112158642536524) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177957) (lf 7453160222693544607756) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626131) (lf 116557561364534) (lf 8781623070961850581072) (lf 99516339626131)) (node (lf 12550824083) (lf 8412634126500250615852) (lf 12550824083) (lf 12550824083)) (node (lf 14295916739) (lf 1035953265466703968) (lf 14295916739) (lf 14295916739)) (node (lf 7986667575) (lf 6125012668180596998164) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305586188) (lf 9060728928) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819341497) (lf 981883681256456244) (lf 12819341497) (lf 12819341497)) (node (lf 1558297154224275482) (lf 738672811387944982) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309863) (lf 7231862349700968775702) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 7969903254934091546656) (lf 1409392645)) (node (lf 1026919682631049378) (lf 1026906485403975708) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933166964805) (lf 9150611983537613340730) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 891820487486259268) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 6442778635) (lf 8191327237512327004198) (lf 1302667)) (node (lf 8707655931444491223180) (lf 1080980466318344232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898083468) (lf 8855419056655101018196) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911023) (lf 7010483400919983849484) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 1116994971498381370) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930791) (lf 1026915279752134700) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 9150666050922397696102) (lf 121510599237829) (lf 121510599237829)) (node (lf 8523735103) (lf 6789140490831622602772) (lf 8523735103) (lf 8523735103))) (node (node (lf 8117414157133615939732) (lf 954848888546983964) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 4765294659) (lf 1080966172666970166) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 936833394015862810) (lf 14832853205) (lf 14832853205)) (node (lf 3260721) (lf 7231916392896497319958) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1105927) (lf 3482023) (lf 7010528450110397169700) (lf 1105927)) (node (lf 1035923583015338118) (lf 1116987273641295912) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455598217) (lf 109959619199048) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755017) (lf 972891877848842320) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436219409) (lf 1026915282100977708) (lf 8781505964177399201848) (lf 5436219409)) (node (lf 11879702695) (lf 1035953265466703912) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 119853210615894) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 8781397853597086302220) (lf 974947) (lf 974947))) (node (node (lf 1261038684136980500) (lf 981901273039798283) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 8120639541) (lf 98962489393204) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215151126) (lf 675616919046504460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 7969786154746709934100) (lf 3383707) (lf 3383707))) (node (node (lf 10805829783) (lf 7822230220953321111580) (lf 10805829783) (lf 10805829783)) (node (lf 55530505183301) (lf 1035944469373550646) (lf 55530505183301) (lf 55530505183301)) (node (lf 122610177917086) (lf 855774098281185316) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522875) (lf 7969885235038023893014) (lf 3522875) (lf 3522875)))) (node (node (node (lf 106507) (lf 810733703893778460) (lf 7969885242734605287460) (lf 106507)) (node (lf 90067113590792198824411146) (lf 5771804712) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698520779) (lf 1080973870188331080) (lf 14698520779) (lf 14698520779)) (node (lf 16040960203) (lf 7010429357724455305228) (lf 16040960203) (lf 16040960203))) (node (node (lf 10403094675) (lf 981883680853491723) (lf 972881980096708670) (lf 10403094675)) (node (lf 11879702701) (lf 810742499382820908) (lf 11879702701) (lf 11879702701)) (node (lf 132505178595533) (lf 126452293746774) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 909804097522712588) (lf 1728691) (lf 1728691))) (node (node (lf 120409073901723) (lf 136348502523990) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107381) (lf 918833286473154612) (lf 12685107381) (lf 12685107381)) (node (lf 66526426865737) (lf 693635715602530324) (lf 66526426865737) (lf 66526426865737)) (node (lf 3490073) (lf 7969930269934786052116) (lf 3490073) (lf 3490073))) (node (node (lf 88521290514576) (lf 9150422815860589019164) (lf 88521290514576) (lf 88521290514576)) (node (lf 117111478853765) (lf 126450683084854) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892579) (lf 999890385868931110) (lf 1892579) (lf 1892579)) (node (lf 3195211) (lf 7010483408616565243930) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3490135) (lf 6494001599448057430048) (lf 1138823)) (node (lf 55528894308389) (lf 1116978477548617756) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768159698950) (lf 954865382027067450) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273482279) (lf 882806691161735224) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 7527046280383705464964) (lf 85770362912779) (lf 7969849215037097885734) (lf 7527046280383705464964)) (node (lf 130304007577771) (lf 1117002666804314152) (lf 130304007577771) (lf 130304007577771)) (node (lf 121510062301381) (lf 1035940072937799756) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676909) (lf 675616916899020812) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670533) (lf 119856096297014) (lf 1071975465952804952) (lf 117108525670533)) (node (lf 1387139475112869908) (lf 954857685445673004) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 981901281160872082) (lf 1080990361923141728) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121032761) (lf 7969687075554907602964) (lf 8121032761) (lf 8121032761))) (node (node (lf 86322065875085) (lf 1080990363466727526) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819308705) (lf 1035926877187604532) (lf 12819308705) (lf 12819308705)) (node (lf 122610379350171) (lf 855766401699790870) (lf 122610379350171) (lf 122610379350171)) (node (lf 3457321) (lf 738672809240461334) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 8781587015776552484896) (lf 4630814725)) (node (lf 1026919682631049348) (lf 1116978477951549468) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57730333745223) (lf 8412634141893413404744) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 999906878543347780) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 131948911853575) (lf 7969786166841337839658) (lf 1433735)) (node (lf 1433647) (lf 6443155496) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 1035944469373648980) (lf 6376005711) (lf 6376005711)) (node (lf 62129856913457) (lf 7969714092754625363980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134634630) (lf 109957605818379) (lf 10134634630) (lf 10134634630)) (node (lf 93696104730989123407855654) (lf 8855464070661142249516) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 134700241846294) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1040497) (lf 7674584206371291693076) (lf 1040497) (lf 1040497))) (node (node (lf 1302559) (lf 1026906483658653724) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 109956934729782) (lf 13356277955) (lf 13356277955)) (node (lf 14832803997) (lf 792721504474628128) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 8191147084731138834454) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122439) (lf 3252619) (lf 765702103586127908) (lf 1122439)) (node (lf 31339370061863) (lf 954862082686615592) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 1035937872303882312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227529) (lf 118756383457368) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14026940557) (lf 98965106638900) (lf 8191246182614638837816) (lf 14026940557)) (node (lf 12819226795) (lf 1080990361923141672) (lf 12819226795) (lf 12819226795)) (node (lf 16040714439) (lf 1117012562409111638) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 8191120057635816423436) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 116557561462868) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1116991671687888948) (lf 1531963) (lf 1531963)) (node (lf 53332287348821) (lf 747674513084563468) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260685) (lf 7969822183543728963604) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 8486313007608072929308) (lf 12819095707) (lf 12819095707)) (node (lf 97926681079912863791333380) (lf 119852807929910) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 122610177917086) (lf 936838891574001700) (lf 122610177917086) (lf 122610177917086)) (node (lf 3350935) (lf 7969903249436533407766) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155211) (lf 85771235541020) (lf 936838889426518052) (lf 1155211)) (node (lf 11745468587) (lf 126450682740776) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 8486457149184428113996) (lf 1679437) (lf 1679437)) (node (lf 16040878251) (lf 7674512144379207122956) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013723795) (lf 98965375418420) (lf 7969930296323065118788) (lf 12013723795)) (node (lf 16174686381) (lf 1026915279751790636) (lf 16174686381) (lf 16174686381)) (node (lf 132505178546321) (lf 1026940568519573594) (lf 132505178546321) (lf 132505178546321)) (node (lf 2007253) (lf 5682272796012252938260) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539944263818) (lf 119853210615819) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548461) (lf 954862083492184116) (lf 1548461) (lf 1548461)) (node (lf 6510288969) (lf 792714907404861460) (lf 6510288969) (lf 6510288969)) (node (lf 3293467) (lf 999880488116797460) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 8486403079600620503068) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1035953265466703926) (lf 125907840311429) (lf 125907840311429)) (node (lf 1859747) (lf 828755799051796522) (lf 1859747) (lf 1859747)) (node (lf 3457357) (lf 6493992588950267789338) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155659) (lf 3293521) (lf 8191183115727181119514) (lf 155659)) (node (lf 12013838499) (lf 8043735265026314502172) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 126452293746742) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13134550210374361710628) (lf 828759097586679856) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 42334217805837) (lf 954848892238331932) (lf 6789194543922755797030) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 102261024309288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104516) (lf 1026932871938097228) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 130857723052202) (lf 5682272791614206427148) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1220629) (lf 98965107228724) (lf 936857581124190278) (lf 1220629)) (node (lf 3691421747) (lf 8412553061706957799468) (lf 3691421747) (lf 3691421747)) (node (lf 1080978823360086160) (lf 8855464095949909688410) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8121147479) (lf 6493929535256949604372) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236557) (lf 125351037239307) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 954862085505450036) (lf 1564735) (lf 1564735)) (node (lf 16644776148) (lf 909808497716707348) (lf 16644776148) (lf 16644776148)) (node (lf 3522845) (lf 7305631311597431685142) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3490139) (lf 7305703374689027883040) (lf 1335435)) (node (lf 125905692565667) (lf 1035913683048071196) (lf 125905692565667) (lf 125905692565667)) (node (lf 927851487757353094) (lf 1116994970223034426) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61029808136231) (lf 999900281473581112) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 3624206347) (lf 7969885243834116915238) (lf 647215)) (node (lf 130304007577765) (lf 1035940071326973992) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 1026937269984608340) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332299202606) (lf 7453178237092054122508) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 954862087519248530) (lf 9060728886) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101716973740181) (lf 954857687458938924) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531272257522401300) (lf 136347898544224) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 136905708437688) (lf 6789122476433113088020) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 103914654638229) (lf 136348502573176) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416589985) (lf 9150611980239078457396) (lf 12416589985) (lf 12416589985)) (node (lf 122610245001371) (lf 972859992011636758) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375405) (lf 7674593214670058078230) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 6272640672762163413028) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 918828887084204072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 954873078608461896) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129454243941) (lf 972886380290703430) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7600842271574581133446) (lf 9329164328) (lf 7969930285327948841008) (lf 7600842271574581133446)) (node (lf 3154468903) (lf 1026940568519524392) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 9150611997831264501844) (lf 6375989319) (lf 6375989319)) (node (lf 132507191877809) (lf 738667311682322444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3825475607) (lf 112159514869836) (lf 3825475607) (lf 3825475607)) (node (lf 3825655861) (lf 9150666019036560490540) (lf 3825655861) (lf 3825655861)) (node (lf 48934106587207) (lf 1103463281961631756) (lf 48934106587207) (lf 48934106587207)) (node (lf 3195139) (lf 7231871355800711905300) (lf 3195139) (lf 3195139))) (node (node (lf 2080595991) (lf 7822194192156302082076) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 112156629106742) (lf 14161600707) (lf 14161600707)) (node (lf 69825498701915) (lf 972865489569775648) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 7305766419586253045782) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79174032212100) (lf 3187075) (lf 8191183121224739258404) (lf 79174032212100)) (node (lf 57728185999397) (lf 1035926877187244072) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663051) (lf 8855464086054305038408) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 5682263784414951669772) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14027071633) (lf 918833289358835764) (lf 972878681561825336) (lf 14027071633)) (node (lf 1450033) (lf 136347898544168) (lf 1450033) (lf 1450033)) (node (lf 62128917192777) (lf 136347495694422) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007251) (lf 828739304229896204) (lf 2007251) (lf 2007251))) (node (node (lf 87421711769747) (lf 119852807929867) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 9150422829054728552500) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288983) (lf 891789701160681484) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 7453367392674450538516) (lf 3244303) (lf 3244303))) (node (node (lf 8191210140627843104918) (lf 954848888547098652) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289283) (lf 136347495612470) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 792724803009511462) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162439) (lf 972859989864153110) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 6125057710773940551712) (lf 548899)) (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 7822320309438543102010) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307497435301) (lf 909823890879496240) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 95118293082253) (lf 981870490002604060) (lf 7305739406784581795878) (lf 95118293082253)) (node (lf 24741897609229) (lf 918844280247222312) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301387) (lf 981896875395989580) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941733) (lf 6493929530858903093260) (lf 1941733) (lf 1941733))) (node (node (lf 3556941829) (lf 112159514787894) (lf 999907975907491910) (lf 3556941829)) (node (lf 12148170915) (lf 7822338316140471222316) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 9150666044325327929434) (lf 6107603027) (lf 6107603027)) (node (lf 8523800631) (lf 7969669061156398088212) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279039888305635348) (lf 136348502524000) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12819325103) (lf 1035926877187522612) (lf 12819325103) (lf 12819325103)) (node (lf 1794139) (lf 81372988112916) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 6272631657866327261206) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597603) (lf 3342687) (lf 8781442900588476366880) (lf 1597603)) (node (lf 125905692565637) (lf 8486529180390187106332) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 1116994970223116346) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 936853185225162814) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 9060401192) (lf 8191291208715307974694) (lf 1302673)) (node (lf 130303739076749) (lf 116554004594728) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 116556688965716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507192058063) (lf 6125039685380314759180) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 102260353220619) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 94566456410156) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330785989) (lf 9150666049822886068324) (lf 121510330785989) (lf 121510330785989)) (node (lf 1941693) (lf 6125057704176870785044) (lf 1941693) (lf 1941693))) (node (node (lf 103914386137229) (lf 810733698323644444) (lf 103914386137229) (lf 103914386137229)) (node (lf 104465954111648) (lf 1116991672091082804) (lf 104465954111648) (lf 104465954111648)) (node (lf 999920078253801626) (lf 828747002958774298) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178801) (lf 8781397859094644441110) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 7453232293481722200100) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1026915279751708712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 109957605933128) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642343) (lf 936859782294929482) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 981879286095626284) (lf 7305766438277950718008) (lf 5435957261)) (node (lf 7449468967) (lf 131948912312360) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 9150666041026793046100) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919390896) (lf 7453232280287582666764) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972959253) (lf 116557292945492) (lf 5972959253) (lf 5972959253)) (node (lf 8120639543) (lf 900818886352879668) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 1103500668310323256) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 6494019607249497178132) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 810733698457960476) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 981901273039798326) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 105785658228184424664121374) (lf 765702105733611556) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359035) (lf 7453367393773962166294) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109960827576454) (lf 126452897726475) (lf 7969876235535350530084) (lf 109960827576454)) (node (lf 10920940896786848227366) (lf 102258474139688) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 120410416455883) (lf 9150620998433449492552) (lf 120410416455883) (lf 120410416455883)) (node (lf 108807456308923179341512744) (lf 6272559594774731063308) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1812111379) (lf 98965106901044) (lf 7969885257028256448574) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 7822230229749414133804) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901283135817486237712) (lf 1117018059967332438) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 7969885229540465754124) (lf 2023603) (lf 2023603))) (node (node (lf 120407060603027) (lf 125353386082390) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844155546) (lf 8486403092794760036404) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287332425) (lf 999876092217769996) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 891794097059708948) (lf 3277079) (lf 3277079))) (node (node (lf 6509830161) (lf 7822257242551085383708) (lf 6509830161) (lf 6509830161)) (node (lf 125907840344261) (lf 1035947767908483126) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876195) (lf 891803994811842598) (lf 1876195) (lf 1876195)) (node (lf 3293511) (lf 6051252716781923729434) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 7969732118148251156512) (lf 1204357)) (node (lf 1351717) (lf 1026906483659030556) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 8412634134196832010298) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 96766150901808) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552966797) (lf 1026906486276390940) (lf 8191183122324250886182) (lf 112711552966797)) (node (lf 1351106279510409228) (lf 1026930672914726952) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 130305886871749) (lf 8855464088253328293964) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177933) (lf 7674521151578461880332) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108525670547) (lf 9060401206) (lf 999913473465630800) (lf 117108525670547)) (node (lf 837768498751226002) (lf 9150503889449974857772) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14295916691) (lf 1080989262411497568) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 6272586620770541846548) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521223397525) (lf 8456503307) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819341489) (lf 8412697181293080428596) (lf 12819341489) (lf 12819341489)) (node (lf 1558297154224209946) (lf 747680010642702358) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326247) (lf 7305649325995941199894) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 8191264183819008819232) (lf 2483134469)) (node (lf 1026915284114751620) (lf 8855473069064303984668) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 1080966173606936634) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 909834885995774020) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 9328918568) (lf 972868785957175334) (lf 1433739)) (node (lf 8707709976289488486540) (lf 1117009263874179112) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 9150566961834990714964) (lf 1695823) (lf 1695823)) (node (lf 1080995317645164718) (lf 7231844329804901122060) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 84023517546408279781031942) (lf 102263910547514) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930775) (lf 1116987273641721900) (lf 34638441930775) (lf 34638441930775)) (node (lf 121510599237781) (lf 1117019159881777254) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523604031) (lf 7010501419716539875348) (lf 8523604031) (lf 8523604031))) (node (node (lf 8117414157133615939724) (lf 85767678656540) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5033730115) (lf 1116994970222805046) (lf 5033730115) (lf 5033730115)) (node (lf 14832853197) (lf 84671522996250) (lf 14832853197) (lf 14832853197)) (node (lf 3309873) (lf 7305703369191469744150) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3359091) (lf 7453250307880231714852) (lf 188423)) (node (lf 26940786663461) (lf 94566456066088) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502109321) (lf 981894676372734024) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500754985) (lf 999913475613114448) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9731940489) (lf 1026915282369413164) (lf 8191237175415384080440) (lf 9731940489)) (node (lf 12819243183) (lf 1080989262411497512) (lf 12819243183) (lf 12819243183)) (node (lf 14966972619) (lf 1026940568519524438) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 7305676342096147333132) (lf 974931) (lf 974931))) (node (node (lf 10330573028833030750228) (lf 981901276328181844) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 8120639529) (lf 1026919677798301748) (lf 8120639529) (lf 8120639529)) (node (lf 103367511405016791359471638) (lf 693631317556019212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 7231952420594004721684) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 810733700605444124) (lf 12819112095) (lf 12819112095)) (node (lf 55531042054213) (lf 1080980466318344246) (lf 55531042054213) (lf 55531042054213)) (node (lf 14967062686) (lf 882795696045457444) (lf 14967062686) (lf 14967062686)) (node (lf 3244351) (lf 8191246163922941165590) (lf 3244351) (lf 3244351)))) (node (node (node (lf 221195) (lf 810733698323546123) (lf 891802893152731172) (lf 221195)) (node (lf 10994466657705893576714) (lf 119852807667752) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 1117002667207360584) (lf 14698537163) (lf 14698537163)) (node (lf 16040960171) (lf 7231790286609372577804) (lf 16040960171) (lf 16040960171))) (node (node (lf 12013707411) (lf 981883684142137396) (lf 7674737355146901635140) (lf 12013707411)) (node (lf 132503030849709) (lf 954857684640120876) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595529) (lf 1117024657037197398) (lf 132505178595529) (lf 132505178595529)) (node (lf 1108019663920054450) (lf 8781559983183671934988) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120409073868947) (lf 9060728918) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107373) (lf 9150503893848021368884) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 720657313366802452) (lf 5973385289) (lf 5973385289)) (node (lf 3522841) (lf 8191327227616722354196) (lf 3522841) (lf 3522841))) (node (node (lf 1335331) (lf 837755301054070812) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 131948912312374) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007363) (lf 91268592762918) (lf 15504007363) (lf 15504007363)) (node (lf 3260747) (lf 7969714100451206758426) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204359) (lf 3539287) (lf 6789149504627947126816) (lf 1204359)) (node (lf 55528894341157) (lf 85770363387932) (lf 55528894341157) (lf 55528894341157)) (node (lf 113812943986883) (lf 9150539925943575281722) (lf 113812943986883) (lf 113812943986883)) (node (lf 61029942616135) (lf 891813890416492600) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046286980976582794) (lf 85771236130844) (lf 8191210143922015158310) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 109959619084328) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306155323589) (lf 9150666036628746534988) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 6051225687487578062860) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136348821) (lf 9060483126) (lf 1071978764487688286) (lf 117110136348821)) (node (lf 11363446580124630417428) (lf 8412670155297269645356) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 48933972254741) (lf 1117019159478976608) (lf 48933972254741) (lf 48933972254741)) (node (lf 66527500640313) (lf 6051252713483388846100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103914386186389) (lf 126452897923174) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819243169) (lf 1080962874132398132) (lf 12819243169) (lf 12819243169)) (node (lf 121510733439179) (lf 882787999464062998) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522857) (lf 6494001593950499291158) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 8191327234213792120864) (lf 9463472261)) (node (lf 1368103) (lf 810742494416699432) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 8855355999663247949896) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071983720075411622) (lf 107761267179588) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 131948911853579) (lf 792726999885283370) (lf 1695879)) (node (lf 3288719403) (lf 125351037157416) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 1080980466318442580) (lf 7449747535) (lf 7449747535)) (node (lf 62129856716849) (lf 6125057699778824273932) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10604437638) (lf 1026930675263766600) (lf 10604437638) (lf 10604437638)) (node (lf 93696104730989123407855638) (lf 9150611975841031946284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406036) (lf 134702523547704) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1040481) (lf 7969732111551181389844) (lf 1040481) (lf 1040481))) (node (node (lf 2214846491) (lf 1035913683047612444) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 109957605818422) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 828750301493657632) (lf 14832738461) (lf 14832738461)) (node (lf 3424565) (lf 7969822184643240591382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3408249) (lf 6789194542823244169252) (lf 1237127)) (node (lf 57727649128487) (lf 98961818288168) (lf 57727649128487) (lf 57727649128487)) (node (lf 936859236700815496) (lf 1080973869248675912) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 62129454227497) (lf 1071975467697684568) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805715081) (lf 98959670804491) (lf 891813888269008952) (lf 10805715081)) (node (lf 16040452267) (lf 1117019159478976552) (lf 16040452267) (lf 16040452267)) (node (lf 16040845519) (lf 119855223881814) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 765688909446594572) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 1035944471588290644) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 98964502659124) (lf 34638576050203) (lf 34638576050203)) (node (lf 48934106603593) (lf 765688911594078220) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293453) (lf 8191183112428646236180) (lf 3293453) (lf 3293453))) (node (node (lf 14966579355) (lf 8855247889082935050268) (lf 14966579355) (lf 14966579355)) (node (lf 97926681115941660810297348) (lf 6443155510) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690018385) (lf 972867688593031204) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 8191291199919214952470) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1269899) (lf 837755301926486044) (lf 8191327236412815376420) (lf 1269899)) (node (lf 11611234467) (lf 136347495350312) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921925) (lf 8855392030659290234956) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040681643) (lf 7969660049559096819724) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161207443) (lf 1026919680415924276) (lf 936856481612562500) (lf 14161207443)) (node (lf 132503030833297) (lf 1116987273641377836) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823360118984) (lf 1035947767908532314) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2007221) (lf 5903633724897170210836) (lf 2007221) (lf 2007221))) (node (node (lf 8043618171440365453450) (lf 119856096346202) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548445) (lf 8412670159695316156468) (lf 1548445) (lf 1548445)) (node (lf 8120967257) (lf 828743704423890964) (lf 8120967257) (lf 8120967257)) (node (lf 3326235) (lf 6051225692985136201750) (lf 3326235) (lf 3326235))) (node (node (lf 3422871587) (lf 9150485866255372320796) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 1080989262411497526) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 891806193835098154) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7453223280784909303834) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286731) (lf 3342673) (lf 8191210137324945391642) (lf 286731)) (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 1117024657037197366) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603336999258325028) (lf 855780695350951984) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 80999653353768227677749252) (lf 85767678558219) (lf 792724800862027814) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1026922976333217832) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 1035940071327055948) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129757540335786) (lf 6051207673089068548108) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 3556941843) (lf 102258474139659) (lf 8781587036667273412678) (lf 3556941843)) (node (lf 3959857203) (lf 9150422824656682041388) (lf 3959857203) (lf 3959857203)) (node (lf 1080978823225868432) (lf 9150612001129799385178) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8121147447) (lf 6789077440436839301140) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 126452897726560) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705591) (lf 981883680853770292) (lf 69823216705591) (lf 69823216705591)) (node (lf 136354006204616) (lf 936830095480979476) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195173) (lf 7969714098252183502870) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597579) (lf 3539291) (lf 7674638256163890004000) (lf 1597579)) (node (lf 125906229436579) (lf 1080949679992864796) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 1026922976333529146) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108203214782563847118798918) (lf 101164197412920) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 8191246172719034187814) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 1080976068271767592) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 1035944469373567060) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194343) (lf 7969687071156861091852) (lf 16175194343) (lf 16175194343))) (node (node (lf 954862087049461892) (lf 8456159243) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916265447573) (lf 1026915279752052780) (lf 103916265447573) (lf 103916265447573)) (node (lf 121510599237843) (lf 8855473108646722584676) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 7010483405318030360596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 121506840682645) (lf 136347898544139) (lf 121506840682645) (lf 121506840682645)) (node (lf 104466222612656) (lf 1026919679543509044) (lf 104466222612656) (lf 104466222612656)) (node (lf 120410684874907) (lf 999881589775908886) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440941) (lf 7969741119849947774998) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 6494001601647080685604) (lf 11074117765)) (node (lf 88859811120685952419553286) (lf 954857684640038952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 119310502125765) (lf 9150539933640156676168) (lf 119310502125765) (lf 119310502125765)) (node (lf 66527500755045) (lf 999907978054975558) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187857) (lf 810742500255236140) (lf 8191327243009885143088) (lf 1187857)) (node (lf 4228243499) (lf 119855223881768) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 1026937271729553492) (lf 7449731143) (lf 7449731143)) (node (lf 132507057660081) (lf 6272640659568023879692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5972959255) (lf 1026932871938015243) (lf 5972959255) (lf 5972959255)) (node (lf 66524279136309) (lf 1080958477025542188) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232775721031) (lf 1103483074513403936) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 7674593213570546450452) (lf 3227907) (lf 3227907))) (node (node (lf 4228112411) (lf 774704903586414620) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1080976068271767606) (lf 15235342531) (lf 15235342531)) (node (lf 69825498701911) (lf 999887087334047776) (lf 69825498701911) (lf 69825498701911)) (node (lf 3408183) (lf 7969849206241004863510) (lf 3408183) (lf 3408183)))) (node (node (node (lf 900799099506311300) (lf 3219847) (lf 828752498369429540) (lf 900799099506311300)) (node (lf 57728186064937) (lf 1080962874132037672) (lf 57728186064937) (lf 57728186064937)) (node (lf 99739700883462732043010058) (lf 9150611991234194735176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642281) (lf 5903624713299868942348) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14027202705) (lf 954862086109429812) (lf 999900279326097464) (lf 14027202705)) (node (lf 62125695672361) (lf 810742494550982700) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750363153) (lf 8456503382) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007219) (lf 8781478918390379118604) (lf 2007219) (lf 2007219))) (node (node (lf 102815008792731) (lf 9060483158) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 837768495193604148) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526426882121) (lf 909804099670196236) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 7674728321559367811092) (lf 3293455) (lf 3293455))) (node (node (lf 1318945) (lf 85767678771228) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 8456421430) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 828753600028540966) (lf 1859683) (lf 1859683)) (node (lf 3211591) (lf 8781623039076013375510) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473749) (lf 6493992592248802672672) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 954848891365916700) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 900822185827434554) (lf 56630151028807) (lf 56630151028807)) (node (lf 1099008066820260036) (lf 936845488643768368) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552868493) (lf 85770967449628) (lf 7453313359374526644262) (lf 112711552868493)) (node (lf 26941055082509) (lf 954873077803057192) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 1035940071327137868) (lf 130306155323595) (lf 130306155323595)) (node (lf 1941709) (lf 6789077436038792790028) (lf 1941709) (lf 1941709))) (node (node (lf 5704687637) (lf 116557292929078) (lf 8781650087062056714310) (lf 5704687637)) (node (lf 12148170899) (lf 918828887755554860) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1080983765792981082) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 675621314945531924) (lf 7986798679) (lf 7986798679))) (node (node (lf 1279039888305635340) (lf 136347495694347) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325087) (lf 1080962874132316212) (lf 12819325087) (lf 12819325087)) (node (lf 52232909840411) (lf 693636815114158102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 6493992586751244533782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 828750299346173984) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 8855464061865049227292) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 102263037886522) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 972881982244192318) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 119856096297000) (lf 936839988938145830) (lf 1433745)) (node (lf 6936768500368374268044) (lf 116554675683368) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8707854109071898132620) (lf 981901273442500692) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058031) (lf 6272613637970259607564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691241495) (lf 102263910301754) (lf 3691241495) (lf 3691241495)) (node (lf 9002857884217955877012) (lf 981879283209945132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510330785941) (lf 1080989263351119972) (lf 121510330785941) (lf 121510330785941)) (node (lf 1810621) (lf 6272631656766815633428) (lf 1810621) (lf 1810621))) (node (node (lf 121506572181645) (lf 85765531172892) (lf 121506572181645) (lf 121506572181645)) (node (lf 103366442483872) (lf 954865381221548086) (lf 103366442483872) (lf 103366442483872)) (node (lf 990912328639266970) (lf 882790198487318554) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211569) (lf 6494019608349008805910) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 7969741127546529169444) (lf 13221798021)) (node (lf 126455045701766) (lf 1035922479140667432) (lf 126455045701766) (lf 126455045701766)) (node (lf 119310502125705) (lf 1080973869248593992) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454243913) (lf 972888579313958986) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3288604689) (lf 94564442800139) (lf 8191210153817619808312) (lf 3288604689)) (node (lf 7449600047) (lf 136347495694376) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 1080980467258097748) (lf 14966989007) (lf 14966989007)) (node (lf 132507124760752) (lf 8191102043237306908684) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 5973155861) (lf 116554004594699) (lf 5973155861) (lf 5973155861)) (node (lf 3825639465) (lf 954862082686631988) (lf 3825639465) (lf 3825639465)) (node (lf 52232641372183) (lf 1103503966845255736) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 6789167512429386874900) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 6862999529118679597084) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 116554675683382) (lf 1613893) (lf 1613893)) (node (lf 105785658228184424395685918) (lf 792723703497883684) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440955) (lf 7674728322658879438870) (lf 3440955) (lf 3440955)))) (node (node (node (lf 109960827576452) (lf 85764591550471) (lf 8191237164420267802660) (lf 109960827576452)) (node (lf 10920940896786848227364) (lf 112155286749224) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 13893214411) (lf 1035937873914544200) (lf 13893214411) (lf 13893214411)) (node (lf 108807751456828358694338600) (lf 6493920523659648335884) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1812127763) (lf 98961818288139) (lf 8191246185913173721150) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 810742496698466348) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553901350691461298487312) (lf 125352782102614) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859795) (lf 891789699013197836) (lf 1859795) (lf 1859795))) (node (node (lf 120409073885339) (lf 126452897726550) (lf 120409073885339) (lf 120409073885339)) (node (lf 846779546229620890) (lf 900818889976905780) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526963769429) (lf 76974941601804) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 7674755343157132083220) (lf 3293463) (lf 3293463))) (node (node (lf 10805829789) (lf 837755298369716252) (lf 10805829789) (lf 10805829789)) (node (lf 112713432342661) (lf 119855223881782) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 936839991085629478) (lf 15369789635) (lf 15369789635)) (node (lf 3342663) (lf 6125039693076896153626) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 8191093047033168429088) (lf 1335429)) (node (lf 29140078370853) (lf 1035913683047989276) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 9150503897146556252218) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099008066820014244) (lf 1071953477465129008) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 6346382602072256233604) (lf 1035913685262712860) (lf 828753597881057318) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 1035937872303685672) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 9150611993433217990732) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177901) (lf 7969669056758351577100) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136283283) (lf 5771804683) (lf 1071971067906293840) (lf 117110136283283)) (node (lf 1482805) (lf 918828890439909420) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1117018059967332448) (lf 14698569923) (lf 14698569923)) (node (lf 16645021926) (lf 6789095454835348815892) (lf 16645021926) (lf 16645021926))) (node (node (lf 88521223397517) (lf 9329164384) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819341473) (lf 981883683269722164) (lf 12819341473) (lf 12819341473)) (node (lf 1558295504352788506) (lf 792716006916489238) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375401) (lf 7969732112650693017622) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 8191291205416773091360) (lf 4630618117)) (node (lf 1026919682161262724) (lf 9150666010240467468316) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933703852103) (lf 1116994970625966138) (lf 48933703852103) (lf 48933703852103)) (node (lf 135805189808295) (lf 936856483760046148) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 125353386082344) (lf 999890383721447462) (lf 1695883)) (node (lf 8707709974640019669132) (lf 116556688949288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465227) (lf 981901275455766612) (lf 5436465227) (lf 5436465227)) (node (lf 1974385) (lf 7453205258689818394636) (lf 1974385) (lf 1974385))) (node (node (lf 86871553228934) (lf 109960223178824) (lf 86871553228934) (lf 86871553228934)) (node (lf 31339772698647) (lf 94566456492076) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 1117024657439916144) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826438225983) (lf 7305649324896429572116) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 8117414155484147122316) (lf 981870486713860124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5033746499) (lf 102263037575222) (lf 5033746499) (lf 5033746499)) (node (lf 14832853149) (lf 738678308946083872) (lf 14832853149) (lf 14832853149)) (node (lf 3326257) (lf 7674638250666331865110) (lf 3326257) (lf 3326257)))) (node (node (node (lf 319495) (lf 3391859) (lf 7969759141945038684196) (lf 319495)) (node (lf 31338833174565) (lf 98959670804520) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013001) (lf 981894678385999944) (lf 119311039013001) (lf 119311039013001)) (node (lf 57731273269289) (lf 114358336946256) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10805715085) (lf 1080958476085461003) (lf 882806689014251576) (lf 10805715085)) (node (lf 16040468655) (lf 1117018059967332392) (lf 16040468655) (lf 16040468655)) (node (lf 16040714443) (lf 1035947767908483158) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 7453250294686092181516) (lf 974899) (lf 974899))) (node (node (lf 1261056277933637652) (lf 116557293027412) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 16711622837) (lf 1035926877187260468) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215052822) (lf 720652915320291340) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195149) (lf 7305739396888977145876) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 810733701276532764) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 1117009263874179126) (lf 55531042086981) (lf 55531042086981)) (node (lf 122610177917086) (lf 891802895300214820) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277119) (lf 891795196571336726) (lf 3277119) (lf 3277119)))) (node (node (node (lf 352267) (lf 810733704162213916) (lf 8781559996377811468324) (lf 352267)) (node (lf 10994520702000933650442) (lf 6442893352) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14698504387) (lf 8043735291414593568844) (lf 14698504387) (lf 14698504387)) (node (lf 15906463915) (lf 7305577262904345001996) (lf 15906463915) (lf 15906463915))) (node (node (lf 14161191059) (lf 98965106982964) (lf 7969885260326791331908) (lf 14161191059)) (node (lf 16174686383) (lf 94563771793452) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579145) (lf 131949851967574) (lf 132505178579145) (lf 132505178579145)) (node (lf 2040053) (lf 972854492306014220) (lf 2040053) (lf 2040053))) (node (node (lf 6862900449933387776138) (lf 8456421387) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12685107357) (lf 918833288486420532) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 738671711876317204) (lf 8120901717) (lf 8120901717)) (node (lf 3195163) (lf 972858890352525332) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 7822320292945868685340) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 136347495694390) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 1071947979906990118) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 8191075029336124031002) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335431) (lf 3359067) (lf 7969741125347505913888) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 981870487116922908) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007083520195) (lf 954865384040333370) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616103) (lf 909828288926007352) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 7527046286980775231620) (lf 98965106622504) (lf 855775195645329446) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 954875276826345512) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 1117004866230616140) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 6125012663782550487052) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 6442893323) (lf 117110136283269) (lf 117110136283269)) (node (lf 1387137825643986964) (lf 8486457131592242069548) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522516036) (lf 126452293746784) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 13872496543862660726840) (lf 6125039689778361270292) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 121506572230805) (lf 126452293746699) (lf 121506572230805) (lf 121506572230805)) (node (lf 12685090993) (lf 1116991671688233012) (lf 12685090993) (lf 12685090993)) (node (lf 121510733373595) (lf 891795198718820374) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195179) (lf 6789149499130388987926) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3457383) (lf 972865487422292000) (lf 10000343173)) (node (lf 56628540153895) (lf 94561624227880) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 9150503904843137646664) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108012517094375590) (lf 1071964472581406788) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433759) (lf 136348502523944) (lf 972870984980430890) (lf 1433759)) (node (lf 3288719399) (lf 136347495612456) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 1117009263874277460) (lf 5302214727) (lf 5302214727)) (node (lf 62129454063665) (lf 6789140486433576091660) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214780949) (lf 1035937874518523976) (lf 2214780949) (lf 2214780949)) (node (lf 93696104703966975552176150) (lf 1026915281496997932) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9002984002601856041108) (lf 134703463071814) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991345) (lf 8191093040436098662420) (lf 991345) (lf 991345))) (node (node (lf 2214846487) (lf 1116978477548240924) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1080973869248479286) (lf 14161584323) (lf 14161584323)) (node (lf 995415378645057692) (lf 882793497022201888) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 3473717) (lf 8191183113528157863958) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3449251) (lf 7305703376888051138596) (lf 1368199)) (node (lf 57728185999399) (lf 981883680853491752) (lf 57728185999399) (lf 57728185999399)) (node (lf 972888033719779464) (lf 1117002666804510792) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500738633) (lf 122054918340702) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456905) (lf 98965375074356) (lf 8781541992974418231352) (lf 11879456905)) (node (lf 12819226791) (lf 126452293746728) (lf 12819226791) (lf 12819226791)) (node (lf 1712209) (lf 125351037239382) (lf 1712209) (lf 1712209)) (node (lf 1666396739890462770) (lf 7969786150348663422988) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85231410240267290920763402) (lf 116557293273172) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1414164371814629402) (lf 7822257255745224917044) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 66526426882133) (lf 792710509358350348) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326221) (lf 828743702276407316) (lf 3326221) (lf 3326221))) (node (node (lf 12819095703) (lf 9150395794262824747036) (lf 12819095703) (lf 12819095703)) (node (lf 97926681115943860034904068) (lf 125351037157430) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690018337) (lf 999889286357303332) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178821) (lf 936831192845123606) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1400971) (lf 918820095219302428) (lf 972867686445547556) (lf 1400971)) (node (lf 12550774955) (lf 8456159272) (lf 12550774955) (lf 12550774955)) (node (lf 44535388921869) (lf 9150539935839179931724) (lf 44535388921869) (lf 44535388921869)) (node (lf 15235375275) (lf 8191020978444014092300) (lf 15235375275) (lf 15235375275))) (node (node (lf 12013756563) (lf 1035926879402246196) (lf 972885278631592004) (lf 12013756563)) (node (lf 16174686353) (lf 94566456148012) (lf 16174686353) (lf 16174686353)) (node (lf 941365585509941392) (lf 1080983764853325914) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 6051207677487115059220) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 1080983764853276683) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685058221) (lf 8486457135990288580660) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 855765302188163092) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 8191048005539336503318) (lf 3375389) (lf 3375389))) (node (node (lf 6644097059) (lf 900805695837372444) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 1117018059967332406) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731139018789) (lf 936842190108885034) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 6789149501329412243482) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p33777 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x183a30bc6f90c2d184e37c86128c2b1be430a45438df6150a29fc6fb0a7d14ee37d853a8a831bec2a0406980b601a2196c6fd06590cc637e833086571bf419547278dee1c9a892c07d224905e603e817882ef01f40bb417d80fa05f2214c061085110ae030842aa4b31c548c6515d8dfa45728abc3c322ad495e0209142a28f010c8a3425380be094a155c2ab0e61495617191eea4a717e401752518d1e1cc2927c7bf0f53214c3d4524d8d161b42925c69d24930dec1585247846a491634c8730826f017409b41b186fa06c2921c2c1019e0ba23bcc077038e0d743bc815ea34701740e991a2a43300548a547a18d3a12a2216c06108591de613b87a10ef11f6641587d8a36f0b2c02b81c724321e3c8db52418e5e0e9a3c7c78f10b61f523fbc7db0fed48fe27b84a8a47b00ac203523b81e600ba91cc05f026f074c09b523783a603128ecc43923b148d602d804100d148ce26c8642a37f00f402d91bea46301048a5516f808245ba917c0e7099a0312916c0e72457133c0624747801e1d1c3ac4065803e005c03251dfa3be022a8d1c137002a468a037c04300dd1ed61db846a814f1ed40535229858a46da3f9c8670fe5489e03f82d10189489617e80c4a447038c0f9522180be0b4c062521f838e01d407783390ed548763d882f08ed31da4053474790b61d1a90dc5370b1521a62f1913c8ec31d84053423b8476090a42bc86910ae1b7a8aac04b22a948661ae8388a42f127c27f51c38bc613c23dac7b5048d1f5e42687d68e8b003c05391c30e891e8e41587a2a42b01740f081388fc7216c3f1521384060ad2908c0f123511fbe3ed87eea3bf477c053520f808e0a7c906c20304611d8e3b180a6a27b029c278913d0ec1482e16b86c8a4131c641ac427386ba09ca903c74118c1481628785c30b25480e2e18d18a357017c8d5520180ee09ca3d0c84d0f4147fe02d803f234547d602d91f4a3fb201c3ed875e8ebb1e8c415875ca3cb01ec06c82a323c91d363a6880684970b4c12551fb8f7e1e6e429879aa3a302b405c91d08e9f1d3c40851ab85a646aa8fcc2a30371208643488208ecf1d9c053480b90d2202a8fbc307063547d606f91d0a3e70c1c18c51f183b60e428d8c0d7236147be26880c4a3db13742eb51dd81aa47728d4c05d235147ae1948230a3d307ec3128248a3cf216c3c7476b80aa029c3b581348f9b21ac3e647af81820e423cfc79f0f5e0bb23abc8670ead46f636f91bd106147960238096a3c7219c3cf47b58f6a1e3a8ebc05723ad47860de8185014e02248efc76110ca1d528eec07b007a025a8edc03d007e06da3a6c0a70e9a1da23b2c765014d476605384150eca1fa642d87e88f271e4c41587eca3af07ec12151d5876e153c20d42ef85de029a8e9c08705d21d5c3d7c8670f5d474601f8064a39f00fc03351cd8102132c062476b8ed61ed642d876485df1d9c177874b8e961ed28d8c07b034646c28e5c2df2393017c12551c7909a1de28e2c21b19bd1dde43387768fcb21943f251c390ce1d8a3fac779109a1fd20bdc07d02f547061c882d5075d46fe06a80648edb1db44268790a37b21ac42a51bb8e961e4a11dc793014e1d2c3b342338466005c11d51b988aa01aa0bfc07d02fd46de0fd824082ff03e40bf51b585d246ce05387ad10ca1d828d8c045012d46be05680af072146b602f82df2357080412551a983be04da035c05b00d5469e00c91a5805a08c289ac0432269468e06e8064a34301f40bf47cb8df60fac2dc853a8ea31d443e55199a3321f32106c20b041a1bd2431c23f1f4d1c8e37b85810e451d3e3a78862a33f05740c647bb90d21eea8cec0c30bb1466e8ac802e8f8b21ac3e2519990d61ee28cbc50d0a4146562da8730a32704cc19e481f8f02203642f880c8eff207c435877e8e4b1bdc39247738e9e1dca8c8c5691b491d4e3a9881f0b21209602582348fa3209441787d0a31f21ac40f518d8dee1c8a8c5c809102b21ac40a51898636461e3c087bd90be1ef28c2c2ff05ee03128c1c50f0b254606389856522ff04cc2a9512d8dc644b28bec37d0e6145ee16d82848a0f1a3c2da8473095113f627e80b10a0d45e637c860f0e5614ea8bbc50b0a3d45d600a802b080145ce102820306dd45c6101829d050945be02d80df00c945b639781f303aa0e9a89cc3c3227145ae8b58e53087239128b5d1611cae10ec7215169824200a411b478b8f1621943d6516786ea0dba8b2c37b0e61458e05880c103e5458622184371c911096030842480cf016c06e8066a2bf1fac426876ca2bb0dcc185832aa2b702dc05e802ea2b3081410386f4a2af01842698424a2ab0ca4090515380c21c8c38a842ca2a31374062451b81ee146a8a7c1d70ba5453606e81d303e5452e06e914980b601928a3c0dd00b611540335145865204aa394c6f70e51450e02d80df00d14506275913f8fca44f643287fea2770b5c35a51398102134c23c513381020ef489945d5899a018422283bb084d17462ea80c10ba144de02d84cd089a109a89ac05b01c2114c03351338916132c23c5131845e089c017512f8dca44b61be912b8b7a1cc2894c2090509449e42e883390d220ca892c10102f1448e37786eb0c7e18e4170824a8ac7158c65e855f19c5158e2b1856f195144862898515005d094e10482d904a5447e2e1850f0b21) (ReplayFast.packedGroup 6 0x2b4281537f81ce140a9bec62508314dee2ef85e51ca90a6602280d90532026a9bcc0e326ef0754062537581c64dce0eb80c4a6e3136c215536f85a20a5c9b6c20305094da69b48e14a6d73b940198f5ea6d3099c12d8df4a6cf11fc23e8e74a6cb1a243478478a6c7163c233475d85161d72900c04b024d1d76043875d24014d8631a824ca6bf01fc16d80c4a6bb1a3c341535b81d603bc732478f809e00ba1c5c2c703f60ce4124878f07154d6617c837b0d3a023c15a5357898e187420a5355818602c4126801700d103e60ec80f902714d4e26c842a933f134c4cf535186ca45ea154c2a9269f036404d4ba585620ad45d1c1ab055529a62de80950371299e5338ba314d219745d24ba38cce19645314a679752299c3308ba2a69b0b541c8534b89ba44ea97cc38525f14d262f48602a68f142c2ad8520a68b18a49a1c83d10614d064198602825703cc0bb412582560054092533f903e064299ec5110f954cee288853aa6731a2c398499f8786109a4c4c99f0e7a262299bc6930da110262f882250c210ffe1ff801908114cd606d809aa667012424b9331877a1002997d18d0dd21842996c7c306314cae3788614a65316cc288853ca64f0c2c1b75325901620cc30086d90a3d4c8e2888540a64308ac19743bf8dde1844307804f077e100298fc3790e614c761bc832ca6370fdc30a531984fe459a98bc5ed0d014c562da84730b514c4e2db816f0b554c461f89178a61f17142ca530d8fc22002985c5f10bde00ba984c5110b51489617a9224a60f0dd43985305823a0cba981c2fb07554c0613f8682a5ff17b430852fd84fe0da297dc30706c14be60f383a8a5ef14342cb52f585b60d948f852f380ae1fb43f491bb0eca001c12152f180f2130c3b052ef802a08c2976c5b50b5d4bae1dd844708494ba60248098a5cf0ca40258236a5cb1d5c3f352e380aa153c42a915f02694b8637e86f9046d4b7e2f98680a5bb00f404c52db83b203e40bb45a38b46449296cc04f046a08cc016811d080d4b5e35c861d0d454b5607f830b02ed4b4e07981d1032a05da968c233046a0c3419652cf819a00dc241808aa51b1a3494652cd82ee05ec08085a88f3f0a240fc879ea597115c03652c98a9204d2945d28b0d69494e2fd9252a58f16342e8462b8c5618c437a52c58e5a1b22961c5bb0e610a9e1538730a5830ce492e52bfa37e06c295ec3c7078a1bd295dc38106554ae625081ab01310e8e1d18730a56f133421352b5824e16ec0da52b38a1a1642958d1e70481493e9278290a55f136421652ad804604e2955c3bb25054aa602e81df01894a9e0148120a54b0e7c39852a38d1e1a1a950c5ed0c1d48de02e9236a53f1b1c398529d8bd2181a94dc0c309fd4a661c780c4a45b0b540f1922ca2a3078c8a852978d6a17cc34352958766104a949c6a901894a460278400a4ab077c02e9254a51f090c0068414a4eb137493a515185c64542946c5ed0d0d4a2e2f9863ea5131a2c343528789b21092942c48301113bce2dc853c9dd73bac3108ef2a507133421252818776100293fc02d080549f68ac8234a4f71bdc39843dd84861e343ca87e10fde211c1ee84170abe19ba93cc54f026949de3658504a4eb0b8c35a5273877610b2938c5b90e6149be0568390a4db136c1dd8426a4d71d243dc52698d7a0bc2933c62124cb0ecc20a5263899a10b2159c69105610abe159872d055d206e27b86d08f3f0af43cf82748dbf206c36f52618d220ad292fc0e503e506a60d4922f83561cc2156c3c1077e1bd2155c2ad0555487e0e48760a3d70c6419d91e98f8a1ee28f0c03f2291477e2dd91d586fa06d28e9c2bf04aa470e0658035051e45128b6c0e509fd45a60209148a2a7091c3c9c7930829451603991d290d701cc8ef423b80ae08ea053c057014d219e06491e08ef30b1c3bc427380ee09ca432c4bb2385217e16082f08f6b01e43da485b8596487a42cc05923d1215626091d490a71bdc8a948518b7645b2427c04b22d12136030922e9093012c8f54843809645120afc07502bd090602b8240811701cc045427580ee09d20b1c07502c5105e02c8416882b016420a408780e6021a234c07908d1104e02c84128837016420d441980b210620b0c07502c1091602b82448493015c124424380ae090a123c057048d04d602a813488cf01e4233408980e6022213bc07704ed11ae03c846a9033217c40c47c990be1f2241ac85f106920be42d88428f13216c3c4476190ca1d823f8c86510911f7643287f08fa71f743e947c38fba1f0a3cec7dd0f391e163ee87848eeb1f743ba481b905e206a408c82f10211ff641787fc8f0720bc3c1483f90a620fa3fdc8530ff520de42988368e9321ac3a4483d90d620f23edc7db10a1211e3ed8846905b1f6c41648078fb6201a415c82b109d211641588449053213441447e190ce1f823c3c8670f0d1b7e42c86de8e93215436f400f8e92003a92ec35d038e0b1c1c4522980ae48a2125c05f0495496e38a8722a2f701fc8bd517180fe45c223cc08108f1027e03d809e813701ec04d46118df21842197c6fd065d093e02f824e849b017c126425180be0942142c07f050944a603f91288a7b1bec29e442780c2109a09ec05d027901b602d806c813301ec04c409780f6025a04ec07b013904ee02e813a8273017409c460f8df2)) (q (ReplayFast.packedGroup 6 0x4e4e6dc825d1b754e361b883aa91a7085c10d88d2a66316dc398532d821e47dc3e088112749498e9ca91f6a47b004400f82fb0461471e02d91c71bb6017c02d82591bdd471e02d8e56914722b409988a2a3731a6c115932b0655427684e83450692227a84ec8a3069e236a829c69b0c2d4116030805f200317ac31f4efb82123bea3c3c50b0cde462c8c0466f821e4d1a122c59f08f108860fb87e70fda1e1c8dd8845044209141a3866e9ff745247f9c017239119fe33e867f0c713fc615f92f29f9f0afc11d4fb18b6e06e2790c3b30866104a78cc1f71e2b0b3412148e78b7614ea3d1c03d11cd1d7602191b88eb700640108027005a448429f449789b6109a139c6b10be618e20afc497010f0ef423c4003841a4722000c35d0516000c0af800100161d72001c77b238e1e8c3ad82730006021a784c37722553c0e2c781628ebb0af43ae40ef838a03bc09a4ee387360e841b44ecf87961bd2759c0f5002e0c340904a07858a0922473c0d500d122064408109021e281a440c9d902162df2439c8e710e6043c44048e7821604244734eaf9e6e3cf42a58efe903f021440f4e9586e21cc2748c45f24c6118a6e9c03f00d51b5e2c087ca8dab1b5436b93989b1f07549af4ba584360c743df87c1106e204430186d90a4126a6396872b036a06cc022809a932f17ac30749838c22183c027933092fb0c3c08b832e92f30e0c34e8095056925ae1f183f5005d207e0c9881f0a45258600a923c92ab012404f4951a65a20ea499c07b00fe1a6c11582b690f721ec4a88f19126525460a9892f0e4924d640488150aa524be05b80b5010201fc374871511b124a608593a492370de4195487b90ee21ec4c8489d8e5a227247ac2190c1121ee43d896b0e7a25e244ec391074d21ee44e887b0b8224a4040807d0b6e16b2470c8e11d2a11f474848e188fe12047e7487b90f6054c47a89a9016e02d405983910bb22382489c7150e49238603f807d123624ac1ae81331f61227643d8153135202dc05a80b3004a01f447085d312261c5412683911252246c49583871d66057444e492ba19e3f2419b909c925324a44be85c7130524a62e185c9132d246e8028f7f066e4002489c1530e4923f67718e99066e3b3a47ac0b5004a4722470c15311c21c92475c301075d238605b80b3010201f437585d90b61237e349873091b31a1c344868b0d69234635386ca919b4e4c3e048cb8c06231e41b87be918b0dec03d807f05f63fc2457c30502120c6a455c3050635228678e81851cd1224e1c883aa82a7054c43b8990911b01fc78a888d030a061c790488d9e2a01ec03f8e6d03063aba43bc7410e72265a0a9c9a9016a02a4040801300fe009437b83572292472443b837d256a0e941cd887b02a6238445088930462231c4468219251a23f2446c07f1119224e1d2837d00fe22ac5d2415386ae0df495a839b074a02a400991490dee0d040a985bb0e62224c45588d10e7a2362455c013004a3fcc34d82369127004c0128287046222ac39e8935118a01fc44948ab80fe24bc45a8893842e22367fd888d06ba374a446d0531f1a0ce482248898cba180a0a9d2b503ce01ec011801300fe009403e8127036e1cac2db82b50462054c4578955119a043c10b8eff1e5a0ce479a4153860a054c495939b125d054e18280a90026452444687c111121dcc4ad810f02a522368fb8319021e22ac10b88ca91132224087873d12c122263e088110f721f1403f807d1126254443ec571232d21ee490873d125121de1ab89a9122621dc43d887d0212237a43ec01306ae02a48a489090212238447a815d10fa04cc478487d80fa363a43dc01301524524446887a90ef008c009835702420d044d4807f00fa23ac43d887d10ee0c2418d87b90f8a2224449c30927512236484888d016e02cc44485d3112604cc2e18da69213020403e85b3271923ae011801306ae0484054914911d602cc054892f03e64e82475c9090046004c1ab8121015245244d480b300f601fc03e88eb026607cc6ba81eb12d52426489802300260d5c0908341135201ec03f807d1212237c475830706361f043b98783123605640f58920923715640a39329031a057448d491386ae0d0444293a7121221ec46f8913060e0c6c3e0877327462482475cf031df60e6c7844885910a042c08488ea910b21dc0878884a7531c4c0998f0306794e9e011801306ae048405a8025239202a48a489a9016635e46b88339072235fa0a9c1531afe0ce46bc4efd83d63ca277dcefb1cc6061477e4f039e060d7477d51938e26464a9d2c50b0ac214829d1c3410ae207ac0ac53a183d635d29cfc713026615840858553273b462c290539b8a1a15c408793998a424e5e18d93958f86204a95ac07b0046004c03e92b503613fee03d807f00fa3a747fc828b1ff54e3628885aea55b0ca41ac4ff386fa01ec03f807d055e0adc1d2872b036926a605992ac9323264439e89a89fe31a5c15a4f2784324d2278ac07b00fe01f47508ff103123c52759c983070e246a751cea3271a3c9c0c38eb29d473a8c7f9531f8dfa4c7a9c9c8110a414e461fb8238a71f1cbc1d74f198e8224ba751cf1903123a8a9c6c183030a39ca75dc1871d754e2e1699382a713012404d538795622a7c1e98a8e841f083c10886f4a70b01dc15e8766a707080412653818bb2) (ReplayFast.packedGroup 6 0x2ec4c690b78e72264a7f4c43b1b1907f60ff81fd0e9134fe6c484371b0d1d3e3a7871e894b016c05d857b094a362445fc42f0b1112962bd80bb09ca129402d80611a7e10bc721911d1c8a162c45cc535003a0044398931f221d12962bd84a4916f1efc3cd826a894b129427288b7085e02ec02d88b92436162c29a88bf1fd138fe21a8e36917f447445f4d439cc210d471f48bf8df6007400893b10e6122e621780bd0156016c00e8011003e394c6a08ddd1cb613fc88e8329240210d409085b91c721cc41c19390916f016c713842f00b6388c05d84352436386a252c42f017602f4055805f00b642dc282911d1a861b1445b8df5094a385245bc215085e10ec21a923d04b222e445f865f116e4e662f58610a47b017c02d8df1243637aa6a1c42f216e447405e80ab09fe018402f805b0c7a48f46a18de71c4e22e631088b89a8710bc05d8d430b161bec29a92a49a87016c1cf92770e62350c21d8d40a4ef16e4886523d885e42dc88e80bd015649da8fcd3a91be922e612c88b8a21b007400881270246440e37e9398894b095425250b789ca016c85b857b1ca542de02d84e5085e02ec90d8fe99c6e10d472b4fd58fe61e326e3c73d134936ae27f911d275e4e9a320d3af0e610e4e1c987308c7b1904374863c9b4f06fc73144a58e8222fa0d6c1ad012d0a9e25282a6933711cc34044e58af60184272805b1c8a10bc05d858889cb139405d899b087210dc21780bb00b6396c2c580bb00b610e421b8e5b086238f4299842f1aae236c90d8d8d1a861cc49d7813f1151355e01080110d2a1a4c20149a1934235d46a881851ae526864d08d57030e36aa4d0c189030635524cdc741134124f609989238692243e11f8f9e9217018402d8e1d0872389a47fc06100b6363421c8d8291b7018402e805b1b5210e46cf48a980c2016c6e484391b81229e349860e91470dec17d83ae913f16d498f487380ba016c88140bb91fe02ec26f86f7017a02e4030805b114e160422e88a906ae227c451910d0ba6017c02d801d0022049c02e801f1bea35e46ca813f10e636e41be85b7074a1cc46f282631b96183411b48a391fe229c2c088a906ae227c39088a304ba227c12c801d0022049c030805b003e236c4858d7b1b0635dc1cc8621046e35fc82283391245242e46d80bd017204fc48585d9216d242e05e80b900b60e942ec8dc691b700740088127017a02e402e805b003e35c46d38d971b2621cc2e9839f074a08c42db91f89147017402d8da91146017c02d8df49147228c00e8011024e016c00f88db208a08dc6c68de1027e09546e483a51c29236e451801d0022049c02d93b711b604cc487810f1b1922a639287152772242c886805d00b638946d38e5f066e22a2453c93d114d24fe390806100be016c008801f1bda392449f86690cae096412e8dd71c1608dc91e9045133524fe02d806100ba228c6cf493d8176016c9dc890b0872397a485c06100b6391a453c06100be017448593c3114e0d5c3928715277224fc7d48fd50c423fa2453c90b00ba016c9e1805f114e3652471c69b0e61229e471805d00b6004400f88a7047e24fc38a9045127a08dc10d8d92a78704cc49b48ff91fe4ee402d8e5891ff02ec26f806100b611849de48db91b608fc47f53c184aa38424a8c95126913976030805b1cba189472253bf9b2e050c6bd40bba77202ea8dec305043617a49a4871123794ef69de89670af624da9dec5650ad224e29dcc0bd0172176205dc0bb27724eb29ddc91d130e08fc45853b980c2017402d8e591b4e152c72353b792de245411f88aca76736440a48dbc817702f405c85d90175440e88193b3276b35f40a28d70a767017402d814b232b04fc6cc510380ba016c6c88d75028236f285cc2490eda04d244bc8ff2732225a84ecda31fbb04fc6c34e0f817a02ac27f911d232902ee05d86f7017202ac02e910321721c849d9909d03e60d5c2dd8731223a3f7470788a2a13b02ec88190b92766016c37b8e55213a447429a8730a767007400893af213a4ec6193910f86fa048285cd10301761bdc05e80ab221e13fc88e85b90e6242e49d7c0b901564eae1be81f2a23b02f405585050d2a13fa887c05b1ca9440e05d8582a173017402d90ad9c4a369c0a28dc6a13b017402d8da7213a371a454c621124502ee05e80b90b02176488680bb215a22a41d290b780ba016c6d38e5f1c26097445150ad817202f42ec801d002242e402e805b1b4e427609f8d8a9153016c6e340bb915202e405e85d9221a1bdc03089130e4a1bb49d590ad22061b14360909d017602e41d683af06e20e4284ec05b017202ac0f9837d0e62069c196909d1c4922a605c80bd0bb242dc4548913275522a605c80bd0bb2016c02e910f1b4d227e45688b111524ebc3c3889ea21f02e405e85d90b02016c00e801106ae4ebc09381331b16253408788eca21b017c02d8df2a1730d5c09350b7817a02ec030805f0c321ad4853d103216e429c30e90b8a207440c886861f221d440e3108625223942b6030805f222a440c31090aca75f247439e8924a75b25d439e8966a757267439e8986a753095470a4a69870629a28e3c7bb063540c619c90309c1f018402f805b0022007c8e38237046241147218e571bde188412e893f1c1e19a417d899aa74f126c39853a384ba373a9ccc3812255))) (q (q (ReplayFast.packedGroup 6 0x69600c842480a7189478a4033835a014c019805d00b6369421d8da88067017402d8053085e00cc69d8d9110da1902019c1e70066014c0d681a5020a10bc05e80ab00ba016c010801108d2354c0c4875509fe443c6d1840109ca14cc0dc4755834a014c02e805b08d2354c0c481e7006606b4082842f0a0213946d1911d0eaa126c7f8475580b6017469d87308a0316f40dc446980b6014c02e81ad0c82016c02e842f111e3fc2019c053035a017402d8fe9275e017402d8053035a069421780bd015636446ce87891b4613fc447847b0916354c6d08033097e0edc28087550fba11a23c4c05311b5190646d8da2843f1d643c4821e8a3f16e42a0405380a6242c0d281ad027e22fc217805b0dee38fc26f886d115210d46df440f8a1a147a029c053121623fc0d681a5081e10bc44b86410b11225e9d88021002210142009391112e41143908586912f017c02d88a9112e18846f7886d1b71225e4ae810f0216225a320c721085e4ec405d854f0c8225b44548663115922a602d8e5710da3722320c0bd0156017c02d83f7208a13fc4b78e570c4237ba207c13f0349014e0d2813f00a504be0fb93c480a706b421c842f1216014c45493b1017202ac02d8021002207cc9d7812f0802100c29987310d36026c6b7412fa762016c2de8731094e35ba029c1ad1216069447f80331a86103c299842f27620084008801f11524ebc1d287310c82100c23d869d248e033421c805f00b6014c6fa8e15025e3782320c0cd0872017c02d80530c1a37d47288e151bc211fc097440f885e103c4858d430a664ec4320440f8042004424a868d080504be0fb82bf04aa36142078759025e4ac26a1c42f27624e4401080831a86004420084930c8319044544d43885e0084008840109be02e40558d430b7a07cc4544d43804200442009391095d35062c685d29a7b1a9c31e4d398b4a05e24c3c2310c2924fe0c481831d4d242e0d2814300b606b490d81ad085e069402d813f1b8a4f3402d8d41121523fe897805b034a34f40828873085e23fc485c0bd015636aa47fc90b1c4122e605e80ab09fd223e05e80ab242d21b605e80b9015644740f984ff0b7a1902433c021002216d4299840089cb223c2f184e48a0306240648088894b4634375853c835b016c03081ad1c390c9e30781ed8dde15020d6c05b00c210bc9de8e450b120d5c49f41a5885e02f4055806100b612940d2850126f613fc88e93a71a7206b46c188b9221906b669c842f223a02f4055850500c2017c02e805b098a06b46c08deb1b3a38f447f81cd0a9e18846df81ed1c121b1431e896e83db188412e82bf019e4bcc20d8009001a3f3a0d6c42f098a34e405e80ab09fe11ec88e850500be017402d8053003a00441d984351b1a36a42a788ff039a37246fa81ed0d8a385488682bf0a6a1cc419381ad024235bc0ce8073006e219c6da41ed80c2017c02d863d1a86014c1668625130e21b420d87e903da1d929d3c501225f018402d912ea6f7140493bc06100b648f671f923d1c6538fe71f8e3d0862395a91ece43087e3922897d23d1c3906b69e181aca21f017402d8d9d0862368a71fc4391c7d34e602d801d00221bf437d81271a713fc66ce8fe9886a36a26c3d12f0b7a15026c2c28f011535ce349899691ff3fa43204501834a140402d842f004200442008537017a02ac47f84ff1b0d1d361bc832e8a03069421793a90e9a1294887842f0a0121563f984688a03016c23d84c5276202e402f805d00a600746c38d711af2140424d848b093e36141db8d8d0c4221543f387f308ce16342c78d731fe205e432081b88e9b443c02d84391b1913be3a684eea21f018402d8d83034a10bc29b910e9fe302e400e91a106ee05e269fc8130f860c820d2c42f034a4ef402d8d88834b0694395842f1a7e02f4055927709fd34fe0d284a51a7e3fa49e6937a9fd302e405581a703e5069625281a5279a018402d805d1c8639146cf85dd27a506960d284a5085e4ef421780bd015613fc030805f00ba016c0298e111c8a36946f884c5039a396c21a862104ba38e4245849f1c9e35ac42a80cb1fe1397621d84411c650696030805b034a360c7f48d889a7f018402d8d3f1b05069625293a7034a0e7c9e541a5885e02f4055806100ba016c9ea81a50a0a1b1472e8e451b3e37042a485df12cd397602f80610c7a017402d93d71b4a37c472e854f12dd4f5e02d85470876259c2ef8dc8a7ab018402d8e1d1c4610ec71353a7885e02f4055805b274e4f2c69e929f0a094e9e9d384a4a79b018402d93cca74f4e9c39883a5085e44749ea93bd00ba016c6e28e531b4a178c2a78966a7ab10bc88e937b8b82018402e805b1b8239149bd8d9f27a715244b353c3803a00441bf93c2a7a307ec11d53cf8642475e46386089aaf0b148eb4501817a02ac24e8d570a014f368b58e5b00c2016c8b584371cad069600e8011064e069409053cb80c2016c70e8e23086e38829e4ce49086638f2207c2bf03ee0a3c20741ad815600440d6440f90d6022c207875923ce090a9e3d21b1c894f1612a8fcea7870e0c09053b18042004437d86f908094ea629b910d0a6e4e429d3c01d00221bf437d81269ad339342408d68a723008400884050d321002887c0210022443a91ece27086a386a90dce39086a396a887c40508021a6488644a5894a) (ReplayFast.packedGroup 6 0xc82905d20b0da14f4e7fe93d2a8034e5c48053ff8266204c3ba8154a7fb1d045d053fb89ee1b229fcc21d15ed4fde34f86c8a7eb085c56453f38d3e1b329f8c047013d3b3e1e48ecea7df0d0c89453ed96921cf459a53eb8436292a9f4c6f71d292c4658b873d16214f9e2b78cde879700b400c83caa7cb02142444ff98e823fe263ccc810e7a31e29f1cb850e7a2dea9f0c9e10e7a275a7fec7411ff94f7e648873d193d4f76698873d1a2d2dce5bb873d16e5261e5d3873d17310f2e1e583bd130d4f6e0238098a7b30cec8f488aaa7af036c04c53d590221492801d0030e7a1d0466853d394761cf451453cd975a1cf45cf52478996491a9e5c21b26914f161eb9176a78711640218460a6070dec98153bd89961412329c66b0ca62b4a91dc0810a7614f41de923aa763171c66a53a981e60482667cccf0e761ce46664ccf999e1cfc66853a7a74e1cec39e8cbca74f333c3a18cc0a73b4e749cfd39f0e761ce4690539fa73a348c39f8d24a73b1cf43a187411a6d4e069bd8b9d26fb1cec5d0537b8e7a1d0c5d55379805600640935365803208da9b0c523268b204441c531787960ef430752ff8422080c30852fb87da265a971c85d25bb1eec405831b0dba148296bc0e50a094b262f592b0a573170c3c352b18e2a18e28c8c133232145ae2e285c7194134ee8b58d3aa50b172467052698dc21cc2923c4d70d99490e39e8741186d466697d919923e5486e2088f6aa42f013c25943ef87de12ca8dcc7c311550fee1fd822d0c29463e0e880c497532ea439d873f1759458661787391859345668c873b1a29451637b9164a25f0be415c51299a7e149283bc73d170941a61ac83a897532eac39c8ba8a0b315b42b7855b18a141561018236a00732fc39c8cc09ffb1ce45154ffb973e3fe639c8ba09e073ca47b985e31ee93bd6322895080030b040004ee9819645122aac7050aa91e2632287889db703740364ed781a649a21c5c1cb07153a9626793809c1b07349714dd9898e4b5a3eec6910fb9361601a8d849a730b4c7fd41c983923c0a4d1c1cd25912666263937c92ff0334942493b85aa4de2499c50b273d24c60eb85d890371a5440d486581a2219242fc0cf10bd23e625f87b490b30b2442c48d78416093a454c4b7115123260ee85d69133077469c47fd8c8a4d223d5c2e126c11e9634992fe8e67035c95c4677861644ba2d1c68d262d165e1bf89328b2b07742d1429385b244a20c7c8f900ea01e4039807712761a2c348868d11ae266410e82930f4a1f344c589310b2e063c76b8ea50cea0d9477a86771dd1063e2cb868b12761a344cc88f9119201cc03c80770d22235c10e82930f4a1f344c58931231e11ec03a8733200641540c780470b82027c2ca816f12fd1cce2cb868b12761a344cc88f900e601e403b869111ae087414987a50f9a262c49880750cea0a0c44c90771ffa0d9483486778e66268a2cbc68b12761a344cc88f9119201cc03c80770d22235c10e82930f561ff424387a5231e01d433b8dd91d42165c2e085a50b2a25fa2cbc07300ee3b6c2f085969bb319dc345893b0d1a266447c807300f201dc34888d7043a0a4c3d287cd131624c48c7872d00ea063c2e0859512fe16947fc91731133011c11c418f80f201cc464807711ae0a4c3d587fd090e1e943e6898b12621e0c8c7847b00ea165c0c78dd912fe17842ca418f80ea01cc03b8899013e063c02385e320b13766396872b02de16ac379836e931701d403b92fa930b0b7406249599bb20954706494b89b24baa4a4c98b0e7a268a49dc8f90e86165a467c21d0525165e464872b00f201cc03b86910d1a233c4c2821d05261e9c3d287ab0f7a463c3fe8489079e0f4c1eb89590b2e14ec2a0893b020a263c1a983208b2f01d403c85090a22165c4bd49478402472249dc98512760f5c2c0895891931a3446489470d2a26643a1898491932324347868b129123264a586911191252e0398077043a0a4c3d387bd22c21b6c2f4831913121cfc1a089131295458603b8073043a0a4c3d388350f7a222430186450cb226244a587150e4a0d0418c83051149252e347894a91931a3c4644901821e4e92444c21b111123e647c868b0e86240289ec6eb231944be1b983689e4f192c793510f85a60942886c64b04323fd613593491fe320cc3cc4fe98052005411b4f158402093a75dc6f10c7d3a9e2f6868d0c2138569b286829c130c2c1b9836a9bd70ecc20b4dab81b602726d0c2892485281e0fd8a069a87012c09445558a1615542af939c8aab157c2858554927f24fc75d8ff4829f053c6b846658cb6199269dce5722c2396a664cdc91b5204fc6c64c998cca319c3338a948ccb19a43328ad6951b0f5c1ea8a8c92bb33241eb8c98921707dc165824091ff035496e48db840608d245fc5110b5517de2fb802e91530ed423e8466912f0e441b8836e911f00ec21f85ff07b5175e26a85a50bad21b61bf91b890d721ac43689c304362722436c21704322762435c9ab137608744d647dd84fe0ac23c4c5e926921a849a247558582034c35f913c8c83012404b43d9887a120c01b80cd09720ecc3208f210fce1fa43f0880307b215c42754641887a120c01b80cd0ac215941ec930d09d513962b085650ad632fa234c3b30972120c01b92cf10d61d6409887e9082506b6036806b0162)) (q (ReplayFast.packedGroup 6 0x3712177cf491e523d4c7b88f7500ae0afc0e180cf00f20bbaa9ac3591145483e37c869306fa4b0c349920f2a5a16f4a3c80492a6710042f78610aa530df4a94520f8d2654b42db85bd241e0234a98c2fb2a1554be27f9422a41f011c34982310be2483aa96c37d11bd54a637c873087930f2423c520fa41e011c118802d2a521a1a1e6c6f30de20f32a33c0ad28cd548e1c09522aa5741642d7416582ca06cc0e98102aa53026c0588478aa4f17b434985a30d0e080ca8b416982d216aaa92c73d1525548e898951102260cb2a90c6932a2e168a2bfc57d0afd547e10b8268aa3b085c8f940fd81fa1bd2a8dc4391c39546630886f10655545e34386ab05095456089802eaa2717b4343920d0c215446186830f005d45ae1c083e922d5543e88d90f30e6e4462a85d50b0da1384e6f9825d1c255436170824caa1713fc26886caa2d70474a844cdb8b8e336a657d16b195d54264be832f061a00ba4c9c11d066126064c989810b8625d2884c95f0ab625d263ad1090c4242ca2bcc165036115ce2dd9121005e045429e456d8ada15cc2bc456d98ea33442b68d248ae715cc2b78c60995f328c2e48cae988715c462155078b8e171455c55058e2e1bd24a0c94100661ce44a15369a6d2099c12f8de481eb03d407b86f4a9cf1a44398544d8e02539a702d44d1c09540e2db85a8aa030c1c1828bb0a2570e0c348912aa9ff531493d85b708f153f628c85aaa89b09746f350458d2253fca7e86f904fe17b434886870d06135ca7d944d0dda02041fd897908e2534ca329045227553fe37c85b71d2953f613f85ed0d221a1c34184d701021be423c802104fe0e0c34894fb25320db40b380c505e60ad40d08730a5330e3494c544d81020e0c8b3836902ce05bc1c680c50042513423c54fb8706023417c82b4a9f333342b08cf4a9ef475c18c54f5869a2d72a79c16f0b5d0f361e69464a9e30eec21454ef8cbe198432c8a98928300cc4a0517f8b9245faa76c85d0e3d45fe287917e987f0f5c61f54eb8436291aa74c21915c9539e385870d17c953961ab83a8a88f143ca234c3f87aa30faa71c5bb0a790d461a8834d16a953868c283ae8dbf1c4c2e1850f0dbd537e1ac83a68bef0d3c56745f58bea17da91fc69507d648faa6ec5772005536e1a68a76a9b3013c201802d0469530e41a87bd06420c6408286db29861502a6bc66114a90a461728290881f4d1420754d58c8e198456554d38d2a3c22a23c713288d53465fc873b17e9533e9ca8522a88f04cca235409843a502265bccb7299b0c141a29400a9970f5ca655447a88e164aa65c3d51871512618d94490aa553261828345021e0c6aa63c1331f7d2e9632e8305021e15c45d2518186ae1c9236fc6df23015026a048af2a98b16f4a5f54c3879e181aa60c5c50b8e3362a5fc69524f552f611f910ca97703740dc54b98f761dc2314c23f0c51511ea238552a96f19249a448198a1e170c40c9204a06740cc7b854b587ae103ca59d3450c1140ce7ed813f206552c66818739287952be1e788a6a95b1cec67f54ab860a0d149cd54a985c2000aa53c60f009e08c249ac50b1269310e2bd8565188552962ba85611899528e05885d8a9431bac392549f818213faa4ec0fd0275526e0608502a933511c88f5497847e3ea2a4ac119045e0cbaa49c3572923160c394541b860a085ca0d548fa8ea01240db548d8a1e170c8c0548b92d6183aa44c3f50c2550060879400a90f080431f5485a87a520e39c94818e82340aa3fc10f10f951f62f58612a8f71a4c9cc54798d26185aa3bc7fb101d51d60d981b701ae026aa39c017005a10022bcccc10af23122a38c2e7052111b6267846d0951416626a85d8a07f444481f85e32231159ea3283688abb157482c857d09ca32aa2aec56728e215723c3c5c70f0d159e6518cbf0ace3112a38c55f0ae631322aecc5f0aba3392381c7010e0e1c0c602546fa8de2e5c2e18b90a8df171c2e28b86817b016c03080ab017a51ba5d5c73d175551be281845ca8db026c0dc546b86d60db403f9464a8d301f403f836c8aff15ac2bf8c4ca8cf02c42e9546586220c4c017546380fa01ec0db5461818602c4180545f86d219ec37a48df8df2237aa2ec1f10755516e349927aa8b3056c1b554578dd614a48c65455842e0c62a29c2150641514631f863b289f136c21252fb8d324beaa26c6f90d323c22a25d159046151263dd88169033208c40c9180a88f2064411544583d60632a21c697260d51064639348a87f170c5f353b18b8a4ec29f5c21d27d51abe357863d05a61b2aa1ecd010e7a3442a1dc02b00320482a1cc5c90b8a33921a8c34706a229e2a1bc6fb0d2a16e474a50f58886110421d90f4a86b172466f54338de20da28c4c305068a0c620c8c30502120d148c48190a8630134201542f8b661444a16c04f009615021e5c69307953fc67f88268a8571a4c3645429871e0da2a13c21715615096286850b19b5508e34b86c8a843068415b541f8dda1c92a0ec10f0a41506e1a18318a83331d439e8c5ea79b3fe49e6532587ae4c92a0bcaff02662cb2a0ac0d7012d504e085852091fb021447e54118a9e39fa69cc0df1a71503e45593950a494e5e9cb8524a81b21143f6540b8e8234628dcc3412372204a9ead3d51071502610d8a54a80f0c143888748a80b0c1418c5403918e) (q (ReplayFast.packedGroup 6 0x196c51a43cd879a0da2512c9e9137208fc512557184120b648e4556b807e049a9ddc13d027602b400a8068a773134c1e1842c908f187c78c8795108e19b2110c621044210529dbd2f3082a4ebe004800d047524963468924a4931a5c92453ad88e64bb29c8c0f1027549e61708250a457077c09e51c7821e471a902c4b709d908e60278238a23b0dcc19751098216149285bc5b724f53c8608e93289e171a3c93d4f098b7212ca77ac5f30c75383e890853a9b8f1cbc29e49a588ee16a23e8c04f1dbd164e3e885929303189430f90dc92e70ddc1b586e712e31a3c784496f841a093a447c47d111d25b6216802d049d258e2628f2092bf038402d81e32455255e03f82d90189253625f83b70825084614282110d010e5e1cb87309273073493c49258bda1a0a45fc5b3117d247648191f6920b22ac481d395268d23b610d8ef4817b22c43a080bc91a71f8c1ed466f8be64c0205ed3ad116219bc05e89028cdf23b446980ab1162018402f805d120a1c4c1828345026600cc49c80bb0b8e24dc2c0895f0a16043c3378f0b1e0220243a485e70c4618fc4ce49059162371c4588915017523b646988b1003a004409393bb0b8e25cc4828581126e00cc1a788c091a702ac469891d231a2692469c73d116122b637686eb0b561cbc1b5487386ee0daa370c4c703ee1e4a055c8b10e8202aa24ac15d240902ae45880ab120623b405ec0bb0b8e241205cc10f1e1902ae45689390dd622c405c80ab0042007400880bb2772234c39089430dc2049c43993af03e616dca81927b017a12543468406817b1a2c030805b08ba123c05e46e192861b8437588b1126e25342d58925223a4e4493b494d8dc21cbc4338e0f24ed250e45889810b8e17144b148d3922a1c5402f801d0022234c4a693b7024e15c40878f4891a7017c02e85c7128644244ce8863118122b6458806100be017485b8033127202ec38a93b9122a24dc2c088ad0b8e250c4ce88c1047e255c7d348ad8dc21bac4ba896f115a4edc2e289630b6616ac256892507e21a2c348896d12e2234c3c4494380c2017c2e3854f0a922674460823f214924de49b85c7128545f62dd917ca16f22c4ab590b6aadf0fc4453556b922a0d0c45685c7118125ce4d285c712e54eee45890b78176371a492c0b9003a3a54398837d02ed245648a85c71249263619a83331f51259e48e89399b8e22c248ec741116123de1838748916322c448e90b7131a55ac019893912ce02ec030805f00ba04cc47b925b0e464eecab789578a8e3e8a47bd0b7131a259c48e813300ba016c00e801112ae1584ab7872506ae23dc093810f1ae155beab590b7131a017c02e871527763e7c3908fa6aadb1a5c17d86caa5fb0dd497e556b869224720f6c1ed0c2955a6980827f28654c063489300aacf1a4caa2c3f1132d1e2638487889daf0b0c76b50bb8d1642eaa79c5b729e548fe2dc923e87f71a741fd531b8d324c6a3eec3750fb936160658d8482db16dc0b644098d36102299dc3732a8912b62d9933a88d30154234422184ca0882255c4ad0e5612aa3c9c6250f26014aab2c2f905e6031281bc04d22ea048a81ad03708fe40d2ab1c03f00d1558607291eea33f467c8c391f6a25f0b5c9ba408d811a44ba149c6830526190aaafc07b010212c2aaec6eb0dda040aaadd29f1a75556606a809aaaaf17bc1f4860e8003032c0005533aa66185aaaac13f1b2d554e2868522a2d70ff48b555518a2214548d0554f83a24682680c04d024d336ea1c8cdb1a0155360ea81b0aa9700bc0b5946aaa4708bca915549809608c28cacdbd232a35f2999c3e90a26150285dc6a70d05415e03e807f06dd3b7e04093329db3078c1b54ec39d8642ec76f828d20c13b0e7618289051e3b62761cec30516415aaa3c4cf0bb153f68ab863c82db05b4a7e553b85a20b5c341552f8bda1a4c9cc86a72a274dbc341549f85a20a12923c04300d54696056949e92ff17b430894952a25234634988d09283013c8d2840087971a4c30841a186fa1a4c37c92c303410efe01b897e83430df434986f90e621e941be81a10d2616f41e581f103de069c918858b077e231417d82b52a5e491c4a080c500ba1574a6d552f81860b74a97494185f6231413d9247128203121dfc3bf2a7517de2fb8b9eaa63536c71154a78de20814a5343bf879607c42de86932a620efaaa2c30b0659491e34986a9248e168aaa1c39b1c120d62a6dcd89028236921e5c7a50796536ca9dc5bd2a761e92aa0c74106aa2b42a9fc73d17ee54f61a48aceaa771a4c2f689832a4d54160ed91a0a5df00a497754db8f4a0efc1e5c22b2a690efe2f685bd0d261be41e5830b29b6168c35383bf2a09536e2f685bd0d26260a1e5c5ed0b7a16dc3d2869307964834a4ac04f0c1d4cce1de802ea45f0d54a6d520faa7236227b8caaf047e32ea1e5c5ed0d261a0c34386a9079611e2177c2fb057106861be81a10d261be496141a18342483c1be86930df20bbc917822b008e0df434986f90e620df42de809b015e02b406c889285df54b40d5869327320684907837d0f461adc2db85bd035e0cbc378830d061e235c30a858b00924ccc200952107760a1c17d855d0ba204eca9c8f711ed612fc17741a1a41e0df434986f906163a54a699495035e0684197832d1c1208ac1cc93350da154e66d29537827e) (ReplayFast.packedGroup 6 0x1a2c36486a924161b4445c890926ea37240fe81451c4d07f634586d10d921a9c9a9802106820044354920b117224249ba8e571b9206fc06884b905ca09446fa81fd030a36d20fec2cb00b201d442d8765082215342a891e7014e09240fb81fd0f2e09ba45cc68b0d921a9c9a98021117238fa49bcd3b01be01a40218937087610d421c90fa926f24dc87e8433222124de218843721fd008601088b91c91242600980272b96242420248b98d16018436840218d161b44030802090cf037c03747f5887e4402030c0df00d9008600d8d3b1c8610fc71985d10d161b44364920b0d521a9c00893751b8201846f680210a6e17646c181e10ef304fc6cf40ed88e619e40b040618d161b44364920b0d52390c00893751b820184076818583ba1762076cdb1015611cc33c867d1bfa07ec0b085370bb2360c0f180ed03061de4715416193060ffa055c5af28ae160a030c5330066390425b85d10b1a16dc2da859b07fe36c4753928d037a013c8f2936f080235941ad83b1030a11ac3fa81608067124c2cc8f7a80434e2c753824d002e00b4202401180c2016c01080110d1622c405d80330156477c49b8943117234ec433840324ed219e9508867263d00ce05d88b10e4a0d040198936a3bf02ec2e086eb262a250a82bc4450c1d3fb608e83810b76518a79cc08100fe4a22798c50b0abe1482486c69912192bee2869412927f24fc57d487780f601f48ef401b90ee006a4c8c42d08b124362dc83f72abd236603f8f110de242ec46c487f8026009411b487b9b9a21ea00dc01b1321087e34a93fa80374c9c05b8027085a02dc0139327084a4c9c05b801b010201ec0138023002601fc012807d12263aec429925b06ae054c1b7946b08964bac09386f107360e6425581b110fe243444282310c26087a588c28d05163cc210fcb11043d3c461b890569df71bb437886389d770dc443d4eada52e1a12450c8a11e213aae0c28f1c9c973aac7f681871e39242605b80b31212174a486cdcd00f6004c03f8025055e243411b4dcf8c42392a6aec1871d59243603d807f0d3624324a2cd5d128a35641448d5e928b0a2c1468dce921b0dd415a48e58dda3aea43fc01300460484059813900f601f4486894510fe23940998efa843f01ec03e81b101023ce47b285ff043e39e2588c07b26ce2c427a8ce690bfe39d2588c08100f612ac03f8f3b1ea239ec5888f66a7474e8c6e55327abb202d4059807f00fa23643788897264d236605b80b5010201fc46c55d9816a02cc03f807d264e57643768896abb34c9c05a80b300fe01f4aec86f1112d576605a8025239218faae9d5d3264d575e3918406a3b3016406691d8abab1fa420a532790f601fc03e8df986e20db26e6c07f00fa0dcc9934d5d9aba37341478df8aba702d4059807f00fa225a45bc8b706395746016802b0629573e34c860eab9b1a5c93d497d86f225f28b3c5ed005609fc1899301251a459c26b817508f1572e03f80812519572613f83750fba0adcae3c0d9013157168ae933b009656caae1d16f075d11be2378680ab8357045be53f594c22e6410c8af0a7d74fac9fa8b32a38b471455d43198db60c62ae0c21915d956fe3f287deab6f117c23095b7093f127c97455bd8afa32ea4efca0d021e277aaddd12f0d9156e627d86d0ab6f036c06a8460a367034c8d955b58be61a0aad9c27f050608d2ad8c5b91e1518a63888628ab5f49e488786caa4470744911551fa3f6547aad6c6fb07064b0a105c2df235a4724105891aab570b7c001527f802e49faad4c045013d569e022802f022a027aad2c30d0655568e34d8610ab4303740f9559f8b720fdc29d512f89ba44ba76cc1dd1db147e68fc8de0ab3b015402c8d9eab371cac39681b48acf00b4012801f002e0ddc2b355598a224eb299ac6fb0b661cc2707c72b0e5e0ad2582c5bb1c1d00f601e955895d3011c99a4a41960a2ba410d8a40ab33013429d50bb8be642eaacbc6990c2d565607980f70b55564e2dd8540ab231a9c96f558f80fe0b74ab051538312060c74f50cda19a1884844508787661884165915296230a342408b10a0bb09c40ad835d06da3072823c4cd0855098613090472b1e430412a9096a08f411c13182592109411e82e825d20910986130826704ca097c8234261ab1e095c1309086ab1f418c828825b20cd3c6e2dc854291ab23547354f13803201a257dce7d1e36061479448d59e26061478f47939cea39ac73b84c703ee0ecc2198792912b235444a8ad715c2191456e48d591aa563c56a864d15a52b9e5738b55042e2bea573c21b04322b9aac7c6470cb22b6a46ac6550cc2199c6934895912a34b43288d28912b192c32e8d32911b198c696421f912a2354146888c806b00d4147821f1b0956361bc8329075d562e194884e82a305440a381451c4505466cc81511b4956266cb81471c21561e6ee81471b2556160138402ab07083c1424f7b89aa021a7b6cf0f1ef6153c7b655818b1a05e2174c28b057a0ba2abfc3570e514aae22292aaaaf30054abc435f86120d7a9dac1e10279052e0a593b4aaab55546bd557d954a02145274239809e00bc1f48238a3670b0c8d98ed6aaf7505c0428bc90266322aabcc02b080555de016802b062a0ab2abac13f028a39c2ab9ce8906663a3a965c0e1259528d6020823704621a6c30749fb93f6))))) (q (q (q (ReplayFast.packedGroup 6 0x48c4224844d1cd23d441578e7b0512211435f86170d262942199ce8104ba088473e93d11cf644d473a83b30876188415f80dd229248c40188e691ea207dc1ee42219d020374965806d246239ec2278e69044239da01dce8101ba0ccc965806d1cf6113c01d8e76866739ac73e8e81074a1ca41ce8e711ce60ccc12f871d14f90906120914a844308849e893928edf1aec9ab424185be3fca033c4db01ba016c03f8d8f05ba39cc06292370596075c0e88e631cfe0ce49ad80670ede46ec41581f7048209647404067934639f422780670032513a415d2311cd1002e30c82d91cda0b4c73782e11d06015415d93851056002c35286bb1d01002e06180bf0e6e5552003c1cb00aa0ce400287650ed6479c0058248800b001400390b881df09243b680ee81fb04e407d80fcaaab176473f546381be3542a1cce7128270e6473954118272398a434c4bb10d150360f185d8a7f70e6473853a39cce113c9bac1471cf94da60308e6ea61b016c06f80c4a4ef1ce4a1c42c780ee0b1c3b24a4d89a217623c7c2ad0f1d257e2188e75008649da447c6211d0101961008e690fc20192422ce6d1cd239bc1578289111d1f8600b802d0fc2082410a80dd01c2037c73782af1089223e1318a4c908b082473682891cfa39ec73385e51d02098c52547e1889e109405880688cdb13144af8e7e84430ecc9d184b900364fec01d85ff1cde034c35f82210c4239ac170866d08261f8426b8e791bca4c3444747e181ba016c91b80c51cc6075ca08466d8bfe0ecc3f387e1111e39e43f68845274635449fd803b09ae39bc35f866d0c3a3a0c3108e6b05c2017c3f4801b0972016406993751aa2037406281bb03aa1d941608e7284434da420a403ba7a239f48a38e7507664e8c25c916f1cd23d4401d83a51ce2088469c8e6aa7f74f4473e91471cea0ecc74187f10d7239bc8b78e6926ae09941d28e70a7a3037420584df0ab24f4422c806ca7a3010c8a553b381a61afc27853a3886e10c46a893939cfa451c73a537580f239e403b8e6d0fe219f474153578c3a39d47a8843526ae4da6a06866ca64f0edc1da8e771cea1124037529780ee4f4290ec0e1243a10bc91a521da43a033c9188e66a43b3a0435d82cd262a4a5c90e531584ba3a0294bc625098e1fa48f38415001a014a93bc42f00d51a8e06781c30d45482e00d8e8092bf12fc25c8e791cf602044af4ed7a4ee13640f1805b26be037473381bf1dad1a8e35d861f04ba0afc35180072416090a351c2bf00ae1d9c41586a2a4ef39b46ab920b8f2a1f6c351520583ae13642ec4ed781f2398a6ecce810fe30b0c06984b900b210e43f88ed704ba098c6a88e6b1cd248c48d68e671ce60704902935700121da43ed8dd8a40b0b0c3f6882b1bb11fc616187ad0fe23762425c4c70cf23a0a2e6ce8109d309648b78e68839f0b3c25e8737039e1774352884b0fe220a43ff85cd09d2163423d84791d4547e600d86b90d7639ec73782d5109926a634a89a8a3bf38e42188e52a20317942ee9016a063012c0914fdda0063e3e9e6811127a53e269d98dc49ef72d2459b856f16493dbe9f687391ecf1d0459b4aed815a45224e2c9c5051a0a2474649c59d0e0a2c7c749c395da271408789c295db04240858aec82d316dc0b44ef5a6ce3d9a751cea31ede120473d4ea3890611f473c495d92ba34a2720c4b90bca10dc2784e3f8032109a702c04f080d37f623e8de510ab21544004129809a04a26f2c47d2409372e03d887f056d36c68fe84ec9acb170c5f74d5f8e2a1a9c77a4c399c4e379c12c8dd0981f443cab890ba981b372c1328df4931b0d044c6892a9777282408789da977335bc6af825d1ab527fe9b48e051c4d27e628389431992555412e813f1b29250e9c98dc8926f043c08589e09213529c11948b9a5960612433cb5315f208745f84551804236da2a6cf8920624082010c2591b710046010918d0022160a283cd7b1b1a09746bc4185a3f206149d141fd81c2558a008c011099e17642e891a503ba5562010c021002106168fc826304b23792055c68b2a761aac36540218dd6133c2e885d9234a07749d640118d161b44055872900220e7c99a85d08023004434586c90d52482c36880ab231a24bc9ba86ed0e5200842e086f7030a1cc48c282fb07320bfc1ab81e103ba3b6403685d1216e16d4092809d03fa141c4fc8c43241d141e49f8ea30a0e0e1c5dd85611771141e6078561181907f66248c53178624cc4ff41858d161b44055839f0e5102ae34580ab00421b2435489310bb2174405681e103c6141c2c1933503fa1cf46268c3926060df45de8b0900da02740c289f883fb314c620930306fa2f0c585806d013a27fc0c2c133010a354a055c68b0d921aa40c280aa81db4c7c1be8124815717440fe80110d161b24354920b0da224249ba854d015603b429b85d903c215440a5d195029635d40a08d908aa31a2c37b92a48a9b14cc2c141fd8d16219c36840218d161b4445c886700221a2c36486a924161b443539353004224dc45c890926ea15340fe84391b86154429b8fdc8aa31a2c36486a726a600843688583126d15362a6868b0d921a9c9a980210aa210e46d145519b52153634586c90d5207842ec41fd80221a2c36486d1117224240fe8e3105fe45420fec68b0d921a9c90581fd067209446fa41fd8022) (ReplayFast.packedGroup 6 0x546a8915100d5468e4348e63003a008c003922d01ce39cc91083391cd5457e014824ea2a308849d1476d8eda281a3ecc2d30ef91dee3bd87d9258104be4ab8625025e39a46ec921d1cf544ee6f58e80a173124c39847b5896a136c26e84d71cee39fc73c858f0f6937ae003825d0eaa39ba528cd4108d5266600e8023000e031c4d180c509a239ea31bc7670fb24972317c62f0c6e1bd2434c0070279029615d80292392029242ace7b01c235423bec029239107260e48e78826b04d48af894c859b257c6a840a59cd60afc737800700460aec3aa8e6b059639cc15d800707220b3474184d71cf2136c73b83b709ba39fc1628e6d059639cc05280e906b60d94732858f03921df43fb846a876b0e6473741cf897a137c73c8ea3039e0ed442a47eb838621a23aad30d1aa1173e19b8339287103be166854f0c4a03ba120ce770482187474042419cee0ecc25c842f082a1fa4401824110c909d673a8e77076612e402c8081085e268c00384d504ea3a0c3f58e670b9e016c06f930d2442489c16a8e6b1cda39cc31281c12baa0b1a2e7c4df08b909d626a84df000e0b5c986845c83d34ecc74041cf9346137c73c8ea3096e13aa0ddc4db000e0b5c905930c834b0b5c8f740cf859209d2050c0e100d900ee00382bb05864c3473740079aa2001c2178a50800f35440678e7b000e12dc73c81e91cee00ec73e844f22ad00ee0678e7b000e12ec73f81e11cc6075c0a38e66800f033c73d89a3133200ec7338d51014239cc0ef8e63000e033c73d89a303d239dc3aa8e6b037602b40a38e7d089e48d40308e69025e39ba050cd510076399c0f48e77018202b40508e63034a39f40f081cf1cfd02860f48e770b9e4dd2003c0cf1cf6268c0f48e770eaa39ac060807900ea028473c8e65078607640ed81dd1cc639cc73f80070a9210942278e7c9347034441449998c3207a473b80cf1cf635441108e67133211242278e751cfa17940f48e772772033c73d8e791d460ed442a84ea933307a473b80c1015a3c4c213441780ee01e44d18e6c83d335440f48a50848f10c494a41e9819e39ec25c82471cc60764732807503761d54735805703a6399c06881df1ce60b2c3b287e903c239fc06080bf085e21a435b84e91cfa151c20c89990c321ad474141cf83d2073c7414247819e39ec25c87551cd6015c0dd82471cfa00ec73380d1082e153c73f81e303ba39cc73282cb00ea1d943f48d5114a213a621784551d02499c73a4417819e39ec01d8e6701a212e43aa8e6b00ae06ec0568d51082e39cc0ed8e6500ea13a46f587650fd21064217806c9bd713a40678e7b0076399c20b8e7303c639fc2f184b901a235441238e7d0eaa39ac16682c5057e3a0c7368e6f1bd610bc22a84191cea1fa440184eb0cfa3a8a6f5c0611aa113a63aa888f1cd5105e0678e7b0076399c25c80d10eaa39ac165888f000d00ee3aa803a848f1d540a38e67007700ec6a840cf8eaa39ac6a88e81019e39bc2748d510442399c20b8e7d048e051c7314247819e39bc6a882471d021d5473580ad03be45bc7398e6922920b2c0fb801922a2090a20bc0cf1cde354422b8060848f1e543f7913b1d0235443aa8e6b085e115c22684531cfa39dc73a86211bd6151c2a590b91cfd033e7408d510442399c3aa8e6b0376097415f80cf227610bc22b844d08a639f473b8e750c420ecc9db8247098a1e5473f87ef03c2105c2a58e62a2a3186431091371ced44ee5288d50a17307847314a51815a01b2123c0a50eaa39ac31084c5048e39fc0f081e31cc60ce473949a38cfa39e24b1c44b208d255e06788299cce1fae1108d508eab02fc8e480ad002e1c722e7c0c1015a069622781a500d107a605680bf1aa2452400b81e9239239aa0f4ce7d1aa2088473381471cc607647328075036202b48a480411cd2010c0dd82cb03ee3a047a882590b9e08ec0f489bb28fa26f22e7cd51015a39f41108e67028e398c0ec8e6505963a0402b807500da10bc2ef81bb018218643108e77089a39ec068875510d239bc35b913a839f02b40f08e7f03a6399c0ef8e731d021cdc2648d510bbe06ec06080bf00da452421780170032010c73a85cf1cee113473d86b9039e186430f824d1cd5173e2a389630b9e20a43f548478a9e1062415c29706011c768a48d50803f0824736802d004a007c1648e830e3a454473f854f1cee18d43b7c4db08591c7615e94631cdd0f7626a8e7e84cb4724014813a84831ae4740422184ca090473b803b1d02088473e93d11cf644d473a83b32462452c7a88017002a48e4731854b07ba0934a8682d31d061dbc73743dda8fa2af2132ce8107ba39c4132882a87bb1c7474042419d0209041ee871da46239a413183a51cdd0f76120803b1d0239c413282671cd246ac7374241a3463a0401d805b01ba090473f81d70036136406282e11d06488473786bb12ae39b4918806d1cd20abc22682890d9e2942120c3dd048110ee2268f13226d0f7601d80650f550906741803b048239cc39b8e63044239f42a48ac080cf0ce491487950fde152c6f5403b9cd63a0406e803b1d06019c737916f00da4524734842f008609647a88221108e39f435c87930667113473d4067866639dc74086bb04ba03740369231085e11247348f51108d00ee7358e8101ba00ec737825d066639dc0338e6d00da)) (q (ReplayFast.packedGroup 6 0x28c73981bd1cde255c35d823b10bd06f60298e7f014639cc39b82211cce070c2648e81003600ec02d800701be489c7368d57252e1e544d187db1cf61a9422686b70a09028e2648e810036088473380070d4639bc16a930c80a73a0400d803b0442399c0038053014607040de8e731cca47e476b40539d02006c01d80531cde255c35d82090477015c740801b00b600143d887ad23ce4bc41218f191cf207d473483c3008200ba029ce81003600ec02d800701be489c9868e6d05aa39cc11d833900a508ee6ab87910fae1e343f980df000a001c8db83891cca0d6c8d0858d0b4a39e4261932708d508264ab82f083d30afc25c84390c424ecc40187e923ce4a3a0e4c4d705ae4c320e2ce67000e070c0de8e7f0bae39920d2c2211cce00142f192151cfd058e020806a825f12e42189264814f088473384b909ba39fc4af85e303d1029673b8e6b057e268c25a8dd91d06137473f82cd014a223c9db40a5839a014e4348e62804739bc35f8957049a08041048e691cda098c3cf401d8d220ae2005c0e7034900168a88e7700a6399400284c5097e39fc4648e78800b058c73580051cfe454473b8007003a268c4ab800b1cf639bc06191a305ae0b442e98e831cda18945038fd5025d00764348e63003a06fc414401d82c639ac8a88e77014e39cc00e82d505b60b8c7378e6d1d0601dc0fd8625262a3f3a00ec01d10d2398c0b18e6b00460cdc73880a71ce6454473b888f014a4c541da40a582c639ac0298e6510d2398c02a80a500524a5c11d8e6d03ee0d949a88e6926de0a1c8da8e6e8047454473b81631cd600140118e7e814f454473b88691cc6058c73580051cfe0ce4011c1c503923a0c20b84dd111e02940b18e6b004644ec05341c9838a058c73591511cee21a47318055014a189400e8765014e479c98a82491cde07dc734916f1aa100760028e7f00a6399400e8023000e01e473c84d50b4a519c06241c5815e005438e4163800a39fc3be82d91cda01dc05282d31cde255c4348e6300aa0b7c73981cb0ed21fdc09780c3000e176a097c0531cca454473b858d0b4a23e473c40ef89ba1762074c4dd1261002e00e8023000e031c4d180c5099e39ea002c029000a39ac8e58e73000a39ac3ec8e6f12ae21a473181cd0052093c00591c8800b21a4731800506720714739400581de39bc8a88e77025e3a0c312816310d2398c0e6854f014a03a470680050ed507160778e6f10d2398c19b93fa82c7454473b88691cc603a416882d51cda39cc19c876d127104be0778e6f10d2398c0e691511cee153c05280e905ae266420b876b025e0ce4733839d1ce504be0778e6f05ae26644348e63039a454473b854f014a03a43b591ef2ae903be4348e63039a454473b8055014a00544ab8d510442399c0778e83082e1da40a387ef1cfa13a403540ef92ae21a473181cd22a239dc2a780a50c4a4c5497993af0835014e8a88e7710d2398c02a80a500ea07140298e6f0392255c30c80ef1cfe153c26287690fde211c20d842f076639d49238d5081df014c0e4863910d2056caae91511cee03bc25f8e79109618fa077c12f1ce6008c0298e6f01de00740038957082603144348e63038a01d402a80a501d21d8c3bb839106b6058c2c69466825f014c73786391cd621a47318339025d014e0298e830046001c16b89990eaa104e0298e8310d2398c0e2807522a239dc02a80a5096a135c26e84d10ed239e473f8e7b0fde104a0e4c0531d0621a473181c500ea454473b8055014a39bc4ab866d0ed21fbc0e484d709ba134473c8e7f1cf6104e1db854f059a104a0e4ce6f10d2398c31c8e6b0b9e0ce473980ef02b600ac00a801d0046001c31b88691cc6014c7418e6f01de173c31c8e6b067239cca068e7f12ae0714052807500aa19b43b1877701d2001c1c8867d06b60722336c8691cc618e473585cf067239cc73780ef00a63a0c0ad91511cee00ac00a801d0046001c25f8e790cfa18de1c89465112d173e73780ef22a239dc0978e730b9e19b46a845cf9cde04bc739895700a63a0c4348e63038a01d48a88e77014a03a4003876b0a9e39fc93a8a4d249904be077895700a63a0c31c8e6b10d2398c0e2807522a239dc02a80a5000e04bc3b1885b0c6e1fcc2a78e6d1cfe1ed433e8e79076e2942097d1511cee0074011800710a903be4ab80531d0618e473588691cc607148a88e7701d2001c17182dd1ce639b419c835d0ef618dc0b184c50b1a47b473f40538c7239ac4348e63038a01d48a88e77098e014c737812f1aa1014e02980c322a239dc31c8e6b10d2398c0e280e9000e0b4416a8e6d1ce607ec1ae833901de216473f878d0eee35040b14053a2a239dc31c8e6b0c4a21a4731805312ae38342e78e6e80a7454473b84c70c7239ac31288691cc6071403a8055014a1d9c3b491bb0fde457c9058e6f262a014c00681330835482e4348e630c7239ac2e7915ea3df0ce4a09515fa2a239dc26388691cc60714052807500aa1da43f78767237618e47358625014e092498a800d03ee39bc20a8e69085e495c6a84e0da2a239dc4348e6301d200740118007018e268c0628e7b099e132c73f8e0d1cf118e631c915e8c6f21a47318075038a029402a863690ab12d425c8855018918e6434915102b618e4170877c8c73557477d86390dde040a8a8c8691cc6) (q (ReplayFast.packedGroup 6 0xb8c9bb4067824a4652032c37d0755016e02d90bd051a418a02dc28f0516416a029c1db2a9900ee35a84d70d0d008e34792de800b00146a8401f86164472004c3bb0849001e168882a800b014c30c8009000a019473740058012014c30c803b1cee008c7418e810036016c0028007003e39ec2689135018a39d417082dd05c610d47358e6d1ce64b2c12e8066803f00240298619007639dc0118e831d02006c02d8007097210e435f80a305c2031426b80a71cf2200c1db95d480133a0405780df1cde01a4735800904c6251c734400980a6008c74180691cd618cc31680071a8a002407e8e62801301a47358e8101be39bc0708e7b0d7e00ec73b84390972031c029861900b20884733805b000a06fc05293b3100620143ff87e90e961054097841910be00241db8e751ce61d8473c8043003e3b7a052c0e11cf602c41108e67000e178caaa4069807639dc74080e11cf610e425c80df1cde031c05880af00a6186400d82211cce37ac15f80a503d1014e01d8e771d02006c1108e6700a639ac3108069015e02c406380df01c237ac7378e7b03d20afc25c8439014b06946d393b680d300ec73b8e8100a639ac31080231d06006c1108e6700b6001c03480a31cde002c16b81c91cf6031473c84b9087213741db8e7f082a44fc43240a39cd600ec0118e831d02006c02d800704ba028c06284d1014a39ea051ce8104ba00ec73b862100463a0c1108e6705ba0b8c7368e731aae1e2c42f4069807639dc74080531cd618840118e830036016c002800700ca39bc35f825d1cf6134489a80c51cea0b7417184351cda39cc96580679cfa019ca084065807639dc0118e831d02006c1108e6700b6001c00582d7039239ec0628e79134612e421c84dd076e39fc20a85e30fd2200c275936700af010c8a44053804649e4741403b80463a0c01d805300ca39a402b8e6b0fc2543202bce8100463a0c0dd8e6f0076038473d86bf00ad01960298e8100463a0c0dd8e6f0076038473d86bf015e4e0c7358057857e097402b88050e96082202bc0531d02008c74181bb1cde00ec0708e7b0d7e255c02b876e80a73a040118e83037639bc01d80e11cf61afc4ab801b00b6001430c86351cd60afc12e80530f621edc8f38807048607d40fb8e69008200bc02bc3bb078639d473c843f1bc9014e0118e83037639bc74086351cd6097415f803b01c239ec35f82088077008c74181bb1cde136c740801b0442399c02d8007018a0aec17082dd05c639ac7368e7304ba07ec01d86190486479c3d88da110be39a435f8333246900ee1108e6700463a0c1718e7303820b747368077037639bc74082e11cd6097402b82bb12ae00ec73d86bf10be1eb43b084b71cf20f0c3b740239d02006c02d80050046186430f861d1cd639dc01d8e7b134612f435c80651cd201041009383005e02bc1d883bb0786014c73a8e79085e37f2032ce810046187473b861f1cd6186403280af0fc20932032ce810046186430e8e77007639ec35c84bd1346187c73582531cda0b2400d82211cce001c029842f0892113c73a8e7d0bca13c40e7880509a61d2c9108e6f04c60a24176405380d24d5471f403b81c210ea011ce81004600ec73d9135259639f40328e6b00a639a412c879280a700ec73d80231cee131c74091351cea10d41d984150fda46ec02980651cd6038402d8007243a39bc0518e6d0b9a355a051d22705a20a5c27a830080cb01941298e6d1d02443c78a8e6f055e39a41318289149d01960118e77098e3a0401d8e7b226a39d421a83b3082a1fa402c869f0442399c00280070c7a019409c8e63235655c48d681bf1cde39b47398957058d019634f80230c7a00ec73d913528fa55c4740803b1cf644d47a88e6900a6008c73b84c71cea10d41d984150fce478c070801b000e39b442281f924420b4c27a8301050e033a029c03b014239ea01dc0231cee3a043f88e6f00c200ec73e80231cee3a043f88e6f08721ae44d182211cce115473a812f04821fa473f880304ea019201dc0531312008c73b8e8108721ae44d184c700b2006c1108e671c82200c40387e9082a10641db85471cf239fc0e284d500761da2029c0231cee3a043f88e6f01be10e435c89a3098e1a7c00d82211cce001c31e922100a6028c73a84551cfa390440187e9082a10641db854707ba39e2051c0231cee1a7c31e80531d02006c00387f11cde037c91084390d72268c1108e67025e09043f48e7f10061354032cde51cf1014e74087f126d1008e7408053016213342698e7b1cf2008c73780650842495c0378e7509564d9ca3e8f51087e30ea032c0531d02133473d86b90442399c26c8e7f0bc6346c02984cd0d164fda011c05309a639e403c82211cce136473f81c3099a39ec2f18e810d72268c25a80b10d3e0b9416186cf00462b6c45d842109de01bc9b3402385ca133473d80b101863a0412e82631cd639a401184212469014e740801b00b600146a2805300ca39bc12e826304ce39ac7348e710082080401783bb078a0f1c51a83230c5e25b2032c0531d02006c00380df2442173473540539d02006c00380531cd6019473780df244101960298e6b00ca088473391cb1ce607040de8e7b097a028a0dec0e1089a01b2051ce810d760b9434f8e7b0d9e22f445d91b280a73a0400d803b0442399c0298e7f0386) (ReplayFast.packedGroup 6 0x152c2a490c29f133e242a7854921d93e26877854b21e13a4e37a88e18a32145c01746a391c21a8c74984831fb113c625e86bd09e13d461bd83ae9e33033c26b93008fb72e7c3ed8c2c8ac7158ca7c4ee18d2217ec13e8682828338640a08d7e9dbf0dd476cc27f24c105d60ba8ed78a32040a76ac24725ca4b3a762c075243d3a2e5de8bf308222f72741c0ad01821412740cba10b922e2268cd4351a3139fe2e285c318a539f637d92709cf70dc41b445dd9cf640e42ee903e9cf7177c81f4e79989629ac10c821b15e539de37586e90b561cac3414b119622001273ad1130d764312739ccd10ae234920efc1df03a60ea2737ce6f036139c60d881b90b6e5412737cfb102fd39b607385049cd715fc2b28c5e9cd301dc0398ed496cf47ec13744098d362d9c204896a9ccf09fc4924e6587ae4f541644e638afe31442bd8ce49c83151c2a48fc48c771bb4378863a895312bc32084a89c7f14540904e0dab3e1bbc98d4dfd8af605626f5c3ed1a8535c60099584975f135c23c4b85828e35c25b3cb670c1d24de49b8a0f02122e125b3d30b045a185a2c9c40929150d7e2c9835e96972d2c4f18111175d27d65b389f50222307a000c18700012d7e084810b16bd2e0e931919693bf277c085810917051936615864d185137966f290270d7640ea6f2c6bf0d7240b26edc2af04a60612259d2cb09653766572873d159d36ee129824d05c224926d3c525272a1f6a38ec71d0b5d1c06383870117cd368639e8cf89aaf51343898c0a9aa3336c68848bb81ca22ea174c0cb05d1071e1be945c811b0df40464001838e000261cc44b1871132637184c8848f12e41234d4585f64922177c69705dd157e2d9930888af068c2af41fd88ae07f26a1c68d2541346e345959082ff07640bf449f81b6127a234c43108d133f61bb954a99af1a2ca8b4c558d1653fa385c70b22fd312e18b94089887050ca9b42ef86f60bba236c5b508d9194e32f865298770eec1e28540987313348b64c0d9896315c2e38c54930b1a0434384db13092eee1b8946a961708cc11b82031c1d2c2606b92e8951b012c8cd4a518242049402684ac949b076c9af4a35872a1cc20e4c1c923be10dc2198e3683930724719843d1c85132637486f10991282e08d81150be9271616f82508f1b17a43c68645268a0b224d4c6972b59268e36b86eb0e45266e17f89998d2656e24afc69705f61df417749578e2a4b24800939912a30b844a3493988c649cc23041f983ae07e247cc3832b99238e1849192917b1a7498346298bd218a245dc4d100d1223e34b916490d31dd440e48658cae08fc854485f8a2250bc93e41cf86f6073a42dc603118e1f6a42ccd0f02ba28e242ac0fb0629212e2f681a1108f0fb445348458aee32b2415c6870d0220a616e86b4903356ec368480598865294622856919451fde2dc853a8107020c4e28e8a8fe34bbc6a147efaba24af23f6cb090e7a2c2a3f3c133067d13a609984e88fc30a0c10947db860e0c7a3ecd4030ff91ede10d87b58c961eb6a2083208f3f0d5ca0f891a8e4f0de41ab832b0dda1c9a3ccc68d0c2d1e563cc826a8f270c2442b4319843a20cc3dd83190c051e460878b1c8f1b156c9e2478ba30a01923bec233046e1a5c909425fa4a64a2212bc25f04ad1dee39c8ae28eef1cec572476d8e324e723b2c1e301dd1d8e36187308eab0c1ca7b474f86f253923a5c3ed2b2d1cde32389508e3b05dc0be81dd0b511a9671b847f1c691a8e4708fcc8c6b18d431c8aa28107020c4e28f8d051e3eba337d2bd084919b600b8029024518e69c3863507a22a5231bc329240118d654693868c5f2eec085810916fd18b606b809c8c0b044489446018d264bfa2edd13908b6175e2658478898313049b145d38096011c0db45cf8d2245122e6c37b0d2e4cd22bec04527ad157e06b84ef808a0262274c109068a0554a5c88aa899f458c8b644c9a57a10a2263c7411925070e395872f03864cac19744c58a32145c89844c38dfa544437a415f8d0e0adc26b815e897f336c692446b97863184629881918ad10ee21d86450c9e2a5212fcc3904be303221dca970cb62b4a12bcc39181a095c6f044218d1e266a144c21b05120c8220dcdb71b7609546dc44198d2e26a220bc029002a08d220ad30b0c25104e348827f06ea0ada1eec5b9297d0ed634587a5009e4a82010c3b5004236dc6ef85e31bb5008601082591be6178c6f743b59cae0ec66e485e31cbd0d2e353866e86671a5c17d86d085e31aac94942eda6821e6216cc7130cc2157c798834b0e9d0b361bf9511065d0b261eb8600858f0fe428f428d8bd65222145c6a7043d0a26463860484eb09d4085810f13b909d650581091701090627282410aee15f465142678aee56f2124c08109aa4dca02dc05b1dc23b141448edc8483139467284e50ae232aa11dc5c319ed088666b85c719f9082667f94c11a1d07ee0e895a0814754c40518d99028635f20fcd1630bb107a637c88e2839f0bec1d341c9a3be39120e2c37d06e205da0a8c1511f11070e1f483fd0a7254220dfc37f061e044c99041bd87d63c6a0ddc6e90dd64c420d2c381260905261bb8148829f162429e4149a62653cc76c9058827344d48b786d081fb07bc0cc813d2ab9033e348827f0d0d029e23992a2814b0ddc37d92c28147536c0a4814e80d3)))) (q (q (ReplayFast.packedGroup 6 0x1be430593a2a8670e0c0f4541981e6566a1f3c3e72b9d504e8a480e101622642257c0f50245023e04784aea00317ac80083bb28a150461fb95cea81717bc2899178a8130d4c08785772251500e4b586129a7f043c69f8900a7ab00b49ea53018c26185c37793008b271a6c2c953fb817e4fde0568300a7ab00ac00c91a70d364f529fac0af0186140a9f3d3b926354f5e0588938a60f03e498353d5803625ac931860ea75f4ebc98d53d18d52021a9dbc6a72ad94ebe3b786c8a74714a437a5393a7b60ad29c2c6f127094e1e0b192470c2d4e16a538610a6ef170c68f5375aada0ccc45d81ce89f313cc368446d88da1762279c4f909e603129b9c33306f6126c46f456b8ad64f9c652536992aa00f4231536787c215ca9b1c02d003208d29adc4d10d8a13ec44683aa952b2a549ad535f8e82347a54bca970e724d6a68ccd1919f54d6e56c86551a552a5e39c8a958c8e198456f46538ca62a5c3298a94a6af0844342535589fe45b407383ac8e3b14442d9871d01e616ba7d8c37d1f614d0605694a292bf0dec4af533f8d161a9c364532b83e206ca993c6fb0a221bd2992c4f509f60312991d4d7167d4c8607c8e08a637118498ad3c32291487e988921ea613047c98453138bb207742d752e585624b9415a5311ab3214f2985c72b0d9521162b588448ef7198432c877aa613045c017530781e224fa982c3752ad14c06395853aa5e703cc0915207a40e5062978c50d299e47da44fc695113d481e39c9206a5bf30342e285c91899440e34a910298b31cf462c46b3aae253f2269c6b10d660312139c6b104e6134c96f46438c864b7a972c047046d4b0e0ed88bea2fb458c8b683328e6f0c1439b4c638df645f254aca9518c54b0637d85bb06ee4ce2274c1eb0aca13a2549c34915254a663478e7ca52f5654528478f86461e3a94ac37f0a82432c28a85130452088c017529383a604f2924c167249135a62dd93290a7a14548ca4d67ab0e36da02fc713068a017a352c6a51ad211f42418d66a32b46540db528faaee100a93ad589205149c6ae8866e826b07340758134a4cf08fc7a552658cda0cba7d7c0d90139017602e8fae911b01744464e9380ba3a4a470c05d11c12a3602e8a8c881301742044bbb80ba2eea4c2c05d1309164e02e85929417017450548bb80ba22ea526c05d1499206602e881884bf017412f441580ba1052166c05d0599131602e84c48493017412445f580ba17d20e1c05d0385130e02e84c28f1701743c542f180ba0bc28e6c05d23991e3e02e878e8fa301743e8400b80ba002a034c05d00d1498e02e930aa4bb0174ad3423980ba08e2582c05d1609494e02e958e879b01741e6524980ba559291dc05d2ac144be02e912e99fb017467e523980ba548a91ac05d253115ce02e8572a45b0174a88516b80ba45aa914c05d2a11489e02e94e0a44b0174a32522180ba51aa90fc05d247525ae02e896a9b1f01746c7521d80ba4d7a49dc05d1275485602e9224a30b01748c2513180ba44c2062c05d018900be02e802ea2430174890512380ba448a321d1570c85484e37e83812671482e99294eca3fb1a748a251fb86fa53128fcc8c71e4d47be17f86d095f72bec085933e852717cc14951ed86fa16f47854a978cc2191c54b4a958caa2a528efc27f2866033a8dec09f12aa01142a04c67813e25540238798987f311c61f8c66934b017447089a5005d46de37a91b380ba494a735c5b524a1398e7358e62a347197463140ed8e5a03b28cdc68b0d994656aa781b8a31f0f943fb417b86ca05ea6b1c05d02325452352c6a51ac545fe0a28dc88dc30ecc370516584561a6ca8c515f8d2a39f28a8c3050639432e865832ea27f04740d286f32b2544ee08e81a50de614f24cec6910d0525d634a931e92cf15dc0858e64922b048c19748c19b4a0ce471748b18652483a05dc10b1e0101764b3805d017622c439e89150692230205ec2e5010a0a5202ec05d12cd017e09983052891017605e805f00ba244c05d88b10e7a24544ce88c112ea243e099890ea24b1a2c98f40bd86ae02f288ec10b03d608fc78f51158c9646f2889c5b3264543c66ca82551b2543be20d9589028e561c12a8d948aa315446e44bb9928606245dc50ed8b1a11e2865c6f30a81431604d81b09f97153c7d34fc982663e1a7e2cfc50c423f2a7c4cf891f91430e1c180950d3a0ae285ec11d0702564c854c6f30659416e7f2854f221541667c48fc69a530a0c1b74c6d8a22449254dca9b20b234a43318c6ca0b3195c3258c6695372a6c56b864915b93bee39f877a8c7f1bc437686f30c7e52a477d50418d021a1c16e9582a0770c241838b52864f1a641fb85b9064d0fb61f695cea05b56bc7ecc23f1be93f568c68fcf8dd2184a798c5bb0a853a7637486eb0b024c42740c10b1e61326664c824e9c9747a419f4c998be208043084c718e72502a450d3eb27e9060e0c188a098cb287c50985c914552e4e35c86bf2195223603e918e8307392c0c481831d3919aea378e811725199633294ef193231943358ad48ccb1994638888d15c119963328c990cba2a6a2f2d0410bca44523fac4350fe93f366a195b28e0343fc885843122211686241803708620ecc09795bf07b50f262d084d5079104d62a78134896f1c14380408b896e11fc27591fd01153ebe89085409f1b) (ReplayFast.packedGroup 6 0x4d6932824b0aba161c0ad402386f21bf408093390d1605e40118357074a161c2ae930b0da21aa4353904722da126cac7402382f20de4080868b00461b44ac483a6804705e4011810126ea0de4345936f292242ec09a858726e21b14ac8417986f205e4ab1958d0756161c2ae957482f30de437e810105f60bdcab483570646161c0bc86c5264256420bcc55d0b0e251c194868b0d9255942ae858726da24940adc63b240d04d649286830de240c2080c101026a161c2ae8ea72b4d04d63cf81018dfa42e46e6830b2b66524c2c3855d0046550cad38d43026a455ca7885a3020218aa09ad0b90dfa56cc01194932656161c2ae832922f60e6c1d295a70d1a3a54aa181d124be350c117815b068234ec72d813502ea27f439c846a826b15742c3817918c2166c6c48a8f1c9e384c6d28df11c8a230409a4023a926161c995830b06f21bf499d804b024603cc07b8e0906de0e3c1ce95c51f9a1a343059037072e497c38b8493004618ac69d8e22ab6742e4a4985870aba55a41949565a2f6483a990d56526e100ee01d8682a2f748ac9904e23900a388a85cd17b2b66089c11590b925be0a12ad9d4932b65527e16e8284a2f7524c1bc95b3044e08ac85c949f22f60eaa85ccd430d1a17b41bc86fd217156ce2ae85872b4f199472d50b9a51a42e40b0559f8d061a1404091b2951f26c40858a8eaac70de41ab83ae922b4b7c8e4463b8dfa1b1494f9563278e1334215863b1229472e12591cb07554f066f893c11bb912be02684aeab33295439e8a4aab2b513cac8cd3b240d563e9e39206922b4a0c266842b1ae62452ac4c1d524bd56163769030aaeb48ac9075569aa1a160c0a85375918a4dd2ab2d44f0c6318c495e4dcf8c3e373a56fcacb0e7a2b7aab1c49b07fd316662c8c689c47517412dce231be2096c708492b931a24ac7df8339212945fe8bf8da8aac346ac8d683a6aabf0eec69d5559805600640914b478e7e1ce45a352df815e02fc0f947778eee2b8273fd2bd22b619ba630c7d1077a089c2024bbf8e762efa606d2df181a39fc6305555989e1cec3a18c60987b30f439d8c40aa9f051419b8db8aa8b1cf469554879b9a054a1f2c6ef0dd6521a163c53707ca0b1aa45c57b0ad23392914c3792452007c0a9511b9ba6058c198511187ee13f273ec6991cf931ce6e98163248e0cbc635c6f30a7d2e4e5c9911b21921af488848eb818623aa62ec54f21bd313e6398c5c91d702c48b188ea953331ac5df8c4f121e2a62759c74319cd32ae1bc91ab0496246c75983308477522c71342098476082262fcce30e7a33da628d3090659311e0998abe97af04cc5ff4bc1995604cc5eb49fd900a31444fe8c4718be2f040f5892902164ffa50dcce503d6286aa60c13317ed08266718d230b92082211dd4c104760822639c73d18e51ebe06187aeaa4b0fc4a77954528fa1cac1949524a1d7437c84c862121d54fde8b192d6a69b0ebc1d4934d05aa4fdaaa6c3571225552e08595378c8a54c62f48e64aa4b089c02e46d98db2148a6e5c69700fe372aa91c69b0df24cc2999c5430e5e0cba0f6c72f0e5a07b2436d33321960ff491445978456165c1bf886d06560f8c1fa922c859b088c16642c7858e0cb2a8dc21b2809546685e8fed07d20462a5dc06d0f46374ca5d551787d248b2a8ac24f002e01aaa88c11b022a498a995d1ad2ae219da862c1090641355e085810f13a12a6e09e80f9272202b40e990c482cb04ec09e80fb02c90b1e37982c68ca70df499544f18ca62a6a069c0d309e11c163828d56a7bb31c49ee516ba2d64d3e7f6934ea9c33fb4a7045159fda1452457c345115d05ee0ed817aa3bf0dd48ef513b8b7644ea1f3c5ef07cd057e0af868281fb069c07e51d980e6476282ec38520b90f36a3483cc88d30334234485f8df6217a950c699254118e623d8638a4bb1a44ae4523980f649724bfc68d12fd046691c8118aa1b4e4409d830f263945ae7f6916aaa130ab4a82c04d080d53fe7f694fda27e536c0d249938702264a163c30d26120b1c91648e3870e238aa52d2312b8539d6a468ca897272e4c73a534f823a44fcac9822f2949448e151934e82030404898802d078a448aa7bc1df027953ce6618661156553be117828ca9530c14a545479860a2eca9c9c3f128f14a1637986ed000618ea8f7c4f7066545969d88d18a2a70dec34b93931a893fbe1bf91648c7f1b9c31f4d5d89f647ba46ac8d522a635747f742218442171494254ed8de20c3418794e592d6229a305c3790df24c74a8c81230c1603d2189cccb0ade347a0bac31302e92456016802b003208d448a54e1823a0e0485e832d29b70fcc1f0922ca9af0d4c1a68a56a5772fe42b78bd882330e0495d8331023248b2a67cd63065d53161c08d63245a0cb22bcc2272262358c2bc54b9815e02b405881f107221e2a818c32b065a105c8185265861a4992a32c45d12c25192a43d4872245490698592410da222ec1d75477824a3cca9b4cdab26d11226a3b848885634e4c15854a982224e5aa53c0d70569529611391208a2b16ec08e9333227614f428a9130a9471c749944c358d3a39f242cc8591869522ea8d8e20a913036c9ed546b9a12170c6775467a34a0e42a32c04d0245518e0928004a8bb549454e54498e721d045fc54418e7250e63a08ad0a86b29ac39e8a60a747)) (q (ReplayFast.packedGroup 6 0x267c9368680826b132409a424d8186093200ec37f0039125e67c8133181510de4cf8497005a10da5e0c3fd2a2d12c69de84b0951f2a3c8ca41418282366a547c09b015a46824d8c16f0b6e145c23b85ae8c4f17a431393430c051fd607085028e0302bc05886b4886f17e45e04433951e26c21eac43321ea0f5487e843721f110ce38087f521f610e487b43d5887a10cc88243d1983a33141e883d5192d30761e983d518fd20ae395882a980f301c0998cf4892f109c24b899f01864d5a5e0c68b19ae1a02506ca0d183a2c8c63f8cb5178202140ae8e849a6710b422d4d198de211c49164cdba4063422521ca43041111c623892a299574f7c639c739098d318639e8d1c988f54ac2d545d78bae44e422c4c3d9986465c6824bbf993a34b4699953119992ee61eb8ccc9533059c5484a93a2fe389a548c38f1c11290e5218a8f0c8a4ec4a354a8f8442342c2e18cf2948726c43228d189363088468f44bf99b612fc6a885c319f1264e8d783aa91fb02bc4494405880a0b1a460d4cb188922ee238928c913351046ec4405aabe1012436d4611cd90b4e1698002909b4a7c27e45878b1e3942220cd3b25020b1e2c382c70882110c71b4727a78e39749e44001a192402c85f90f31eee000477b46439772141a318c087105518ae7518ef51ec917c66bb82551af1161e1638e3d087a395a0e1c1c310d913c68ae839082b7056c011837902c6374c035806d0f46007c00a81f101be10ee73883aa82b7008c0ad835709e2160c21d90bc89e355fc0adc15b27390b1e71c8e53087e396a0adc02309e216241ab815b2a3252420adc15b004613c42c485830afe0d5c1bc8fed13260b1c47c94d889e355fc278457f8b7616f41ff44f182b6008c1bc84f1034215fc08e913b0be214f22bfc0230342056c4ba83fe89e3056c01185bb0b7a0f960d083fe846b4c2c1d788bb074d056e1bc862b004616ec2c1802302b655fc0d0415b82b618ecabf8235004616ec402872b26c6393a0add57f046a008c2dd88050b7a1cac37e94870646056c90393c7136218c442642358e4e008c2dd88050b6e056c32193c722ae346a011c379004608d41ab83e50b1231ca1f2c23506ae16241f28587009e08d419488c100460de4278853d0a26457c46f840289e308d42c3832900464ca41f288c106ae1cac2dc88fd07d226c42788d3b0afe2262278c023046a161c1ab83290b7215fc8d2813d09e123f62bf957929b204ecab6833309a245b49074587804608d41f288c1290e0d5c1bc85890afe23f42d185870a7a237c98f930907762454ac886c10c7a056a48ac9152395161e1bc8023046a23041f283570b12457c4be813b0e5614e490385871a760eec4d845878afe16248d284f1a4be483a1f2c2350b0e0ca44608357004616243ad853f0a861bbc39588a713620f942784587846a0d5c2bf858693fb0ccc2be82ee8b0f0de42c388c10c571bf499c458786f2008c11a94871182161c1ab86fd0e5616e42d9858909e2190c9e389b1109a144c3ad83250c552136395930b0d920bdc8d2884c8c8717442c4864293634a0ca2786c88d671a9c68d86b3217517c6289804f22be100a2c3c5f10b0d23f61bc915f002e00b493f92290a72237a149c6a7052523ae6238a7c8be31a4c2f886148b0f1a4c30a86f10bde161a460c23506ae4e7244cc5d10c87303472c460b9b520ce46fa45a38de6144c2c3d309065d08d61bc911b046904d68ab8134846b008c1bc86fd046a246c19886f30dda1bc42c39339195614d429c879909e21a2c35386428b0f08d43cf8ea7240e19943058c61046b008c1bc86fd046a1a2c99c85870a5a14e499d832d0dda1bc4187830d0fa218ec8204587846a008c1bc86fd2672350c2c385891182168c35390bb023e55b446d458786f21c944fe8728846b008c1bc8235009e161c43d8e2308760de46fb8f848b0f008c11a843b0d2208ac5478f8488770de439287290dda14dc19642359a8608d433285891cc508d66a180232a1a0de43928729122656c4ab084fd0dda1ba4196811f022e14d42e7927b046a236c9b188eb013e161c91e8c3d177e1a9433984791cee45cc44c843b06922a4452188fd136110ee1cb8a9908d6468c21d4a9186922a4c54885c7153939de9a692d303f239da549ca9317793e163328e638afe396a460c589118132ae1bc86fd195656ac1d34e4f9c9e56543644e4fa506563a460c3790b4613c408f8227281621ec4604bbf977e2f0a2bfc57f1cc51fde3fb890d2241388e11383e9118137de027853725a1373e550873d155531863cf858898a34b7c1d644f1aafe13c4256860b1cc630342e89118951f0de42c48725228a27f63768535065923069168c508c774dd4451460b9cb615fe2bf948a8b4742a429f459b8e7632a22c3d157289e1a22235c46b0c3e188486f446ba11a187484c4397a1c2435c2418ee48497373c6f6861d1bed05e67c286211f0504d69b8868880470de4011813502c6374c036801f015e02b417f80dd112504d601187a306f2058c88d8dd3248e06b4036926506ae0cbc3cc80af015a037406f80e10b0e1574903866523924b5483f81011dee432449f91d28203429485084312155008e1bc86fd02024ce4011879f1d4e161c2ae813526161a9c0ad41358202008c3cf855d0b0e0de475382fb026a4cfc0adc4f11cb5) (q (ReplayFast.packedGroup 6 0x1cda16cc9e1010a2dda026cea7152e1c0c7538739009a30f456c8ab7155615bc905404d8e32537439c8ea70e061c649ee871f10ba20cc02682d919352c5e1be94de960f27140324abfaba23b3a527c371230a48d41d34a3780323a4203ec07d010216b2519cfaf1b564932500cea718e127ce10e8a4e8117033404549678bda1a3434393d11249245637795112b25243e39783aa91fb0df499848598e321cfc5d48ccf04ea19921fac3f507c633f23c6c3832a451dde042823f1d791b4e08886658daa4b8c38f456386f60bec0a782ef1a8a09ec9748b09015a224a2aac0df057114be1ac83ae8a370d54a6b434797420d1c5fc430f86a653d20afc37504fe057a146c72f0571053e92e8049082502ee4b385770da6482a026d20b0e3e449c0a74023809a0a3405d8023061e0c341bc813b0e7a4f7c9e993dd27da24545dc8acf010a08647438faf23ba0612146c0bb00460c3c572828d0a5e04ec28d95a9199a25548898d04851b02ec572828d0a5f33e46688c0b1476125c1a4810b1252158420fc8130eea055a146cabf004503c635986648177008c02680f101762884187813b0e724f7425b8845051a198420f8a372b5214ba20fc71f10ba202c20f452f946e18b48ee8cc8851b0de42aa8efa81772884186824f061e04ec05d8325051902ee25b80bb0e722a54422871f10ba20cc405814f083f482c500892919150b667938b1681771ce46638d2b15b233bc51980bb18010a4e39e8ac881e303c4011815b06f20c34a6d86ed05264c2420f863e8527432c889872b05264e72078c023009a056c18694db061e04ec12780f1064a2884146c7410e72512468f8ad1121e339a078c13b222605f439c874127ba51249e99441185e340c59b8ce702ba1e32026c0230de20c3c186940302b5008e011804d05b2005404f802b0e9a03c40ad83791d4e258428d828d0ac61554297456b9bbe09646f942d9809a008c00a809f0e9a0414078815b06f2246c1a08ea712c20b642b1d1d1229647848fa88fc829f332c6638563156d01364be8023829e1d342b588592b5204ec091804d0046146c1bc8555051b1cec3bb8d2d168a301c59e82191f25008e146802290b315ac3a6814f2b52041409d8123007e01340ad891b29de0d0416cccd708161ce416c45558be642ec0558afa85b312dc42289f3146e0b645e4885918010b662aa866105b2482c64545558aaa33ba51bca0f190232b45ec8cc7164a021409986611d3527ce55b8a7f15821556099855490b31984905456b8ad616cc892939c8a3728ec64f8b49092e146c683456b8e9a04ecad4814f02fa15ac42c8d0513e61cec55487771a1a34b451b8b45180e057410c8f7c93e72ed44f98c33184a2c1c60b8a8902660864683c0851d0d341661b8a3b1a22125c28d815d1ef921660a7813b02fa15ac42c8aa98d4e42ec68d9571227218f242ccefb168e1ce439f8d2f10b233dc604878d843204cc7be456b829e056ca92891a8a3734c4a748b48895f198432c8ae285270a4c89c8d1a829f1bf43a68717029e146c257950902b6048caac803f0a5f161474844af8e2e053c3a6851b0dfa12ba28dc11f23664c9a0a7c17d0e9a0414ad4856b0a5e16fc0ad891b0276048caac8341007e013428d9125029d14be3a687170dfa047c1bc939d267214bc8db456b8e9a15ac0ad837924ca1614091955912d62aa22b5c15b07e21e622b1cf271649053e38b86fd112a3a442ac86f50bce1e3444a84b70ac61c7c2b5885d1066202c0a7860290bf02b4a4d4515834a145442f4a8f882e30c48ca8047151d12ce3ae84b299db0b9c83044af8bda12bc3cc4cd98cba28da259c72f0e5a46fc2594ccd813e027400a8df6998b46fc8b782b48c17182c7184aa9807e3a42529c9bf155202145294cbf9bda09547054c958b6a4912618c5d328e90b367f6811d252a0fcc1f082cd005d2ad688780648ca72ad4662865d199901761c0811d0b7601745e09195186202b48d086529863026c9c48c30987f011c8914c3d955e15dc65f4c31808e44fa5e0c41712f9017608e916b0b76017259dc64b296914568b595190a2a4d3c19193a296475414702832e962b1a5c05782f505b60ac415a84a10d992b5656a8a030a1e281212dc25b06464f0257dc28526da4992570ca210e3d2b761278f152b492b5e915813d03a64c0a56ac50d0a162842559c8090f8a0cfa553d325284515ae2b5873f192a330c6828b3b145e30c40428afa8ac71cfc55385631566482c56a4abfab962f043cc4a218e8248ba506c2271939267e3468c9892bb458c8a748f5807e504a3c6c78d11ea267a16fd10f04a20b7c61f48f5962a2834a128521101e20dc51088f51e4e25720a7c73f187a053c10c9197164128865188d0718662c8c510478d956a2b845548acf15ba2b5c3c68abe997f2b245508aaf29aa482a659c0e709fd327693194e48feb116422f84cb0fe930fe96f83aa944305747c040bb847e04cc05d414f99b232cc7408a2080bb089c117805d22420fc40a74bd7997e0f5c6484afb82ba2bea5dcd4c119c92d060b88ed687a30f4461f4b3d97723272591cbd719d92c5658a8b41164654dc59e4df7815a05da699c4ef0afa02c46994d5187d24c2267acb111e5d335e2c2845e996b0bc43414c7f8d2a13dc60ec3eb1e112efe1eb93610591267ea7c8bbe86ff) (ReplayFast.packedGroup 6 0x2884133808f0bfa017405d92130b6e16f45548a9681771dec02ec76d04ce056c37e808f06fa1c6405d855908423fb42dd811d258253fc79082db1ad20aac02e442181761ce442242db8d2a0fac6c340bb8eda099c18b808f220602ec10a92130b6e2aa439c870315c22174419934926bd01f62db816d00f90546458815084cf0b6c38d82db0bfa099c257804c84cf023c2de82db0c8e0df438c842122be4ce41ac85851a9a1574145826688431dec16dc51b05b5105e8e083a8868f44848db43138956068c28f42db811e0c4c2de837d05b60d1c20b839d12f2430c89592f50406174c970441785b61c641ac81cf27390d1e047831305b61c649ce80950b7a475417d930325ea25e216dc719273a0c4c347808f0e3244b479c82db068e07bc0f8835905e211bc52743478d1e44b479c837d068e0e3c20b80b1098d105e1c78f390d1e48d4178846e868f16f41be93390dce2c5c43982ff02ce108216dc08f06261a3c8968f390e3252e41a382db162e0bdc20b8249225e1a0220bc08f06261c64347912d068e0b6c25b4347811e0c4c347912d1e7252e42fe82330b7a0df499c8417068e20fc1c881ef24120ebc6a78d471a9210ec45085e31a9512de1be906888771a3c36284910d011086347912d1e720bc4237878a882f023c189868f225a3ce4a5c85bd068e20fc1c881ef03b647521a3c313011e1a3c8968f3929721c6458b834703de0bc42379184868f023c1be871920d10b6e0f1839105b60b8c9ae431386261db218cc02d26c90c4e04787190bfa0c6437d85bb009a0c4c43f82fb28862c5c27787af2ada01a4a9a43198bfa023c1be83191b961a5c17d8719009a2c5c1a3950b082e1aa439c9235096e4ff220bcfe906fa372c34b82fb28463b8427a823725ca48d4048804b1b1e10ea1a3c697297209fca7d43198bfa0c4e119804c811f1ce4aa0808e85db11cca5142699da21894777408f811e198432f8659082e17f439c8269153a0a2c54a42698e82348a047c41704d2023c0ad871923de4e72134c08f02b61ce420b87190e824e74a24828b166e2b4468f868f09ee08642f48f27047e0bb44188269107a0b949f98628811f023c18c841706f64a62047c319011e3fe2088c1110aee1992047c08f0e32333c2bb8858811f1ce420b837b118a023c21087190e82400c1a394b10ada14341458ad1222a0c4a210c9eb25761b4c5ec408f8d3a16d42398e6b0dca1b8c2d492ed0842077435582f109e6023a18cc76d06323fe420b94370e72105c2b787410be61a9c85d8c2f28721084138856286331db47fc8739082e51247b387070632217438f87190ade0a2c2b649fd84fe4bf478c9359246911b6239868f0a220fac2af93ad03ba11b220bc5fd082d27d643d8b3d02b5105e20b8c72934b1cf45664417882e1984a20441794421c649ce8417004608549db87390e8251245688d1f047e3fd220bc02327e2105c39c813b0e321d04a2493d3166e021474d813319cd12be257823290c30c1ca3c45fb862217ea291c3d70a45035e3508628804701341a0802301ae1db241fc68b017e0b6c65a43478e321d049e99003068e1b4a06bcd4501ae0bba3f0c0851d2d008e02683410a361c6443d915d004518a632586288bf717ec3f047f787ee1fda3f5c3432a3503b639780ec88e317e423847dd8a26463a391ce9d0e4515e6059857881a303443f547778972476234fc2fb22a501f603e89a48bbb17042ee45a38b664a5c99444ef86fa13ba297c5851a9913be0f8852e898f0d649134291860a0c1c536404d9d4e013414884af8e7212ba209d2c127390a4639c80bb009a1a445008413052256b425bc4c7287212dc27744138e324e7439c8a010176013417d8d450fba09c420985cd09de50e42b1c719043646643a08ffd02ba52c2277c741185d104e2638413287212de38c821b0eaa0f5c8014413862e2a2c4fa8c1f04360f5c9e742918d221f74209808d00f6024414892351e321bc48d9816b2631035e45181cf22c6035c6c740bb809a3a9c39c80bb095f2a549db84ae81771c649ce8ff902b602eca7f8739009a3a9c17d8d4505de55c48df8c71096e15dc3bb8185155512de3a08cc081771c649ce804d01763fe44fe84b7140223141778d4505f61a5c39c837b0ac609ec13e85a30d961a7c35384ef0a7e1564570935f10c220fca248629288113be22b84ef24de4c0a4fec9fd003d02ee500871918e6400c05d8ffc92fb4bd4acd44af895e2d22148c27f23be37e498284d7249103c62dd9338809b3a9c38c804d12fa006c0788291167a1dec026897d00361c6475380f105222cf439c8b499a5e199c56c4b3d86f21bf42f98d1b21761a2c99f8aa901564ce499a932511fa2bec2cf8a9085231ce4148866128710a469918ba715b2300410b8667283634bc3df86a721761a2c3d4827105221b2a4becb3d169225f409d8a010e723d9c3a08bf915a2339c09982191f352d26a208ea7009a2cf463887391ece1d0438c8ba119262fe4a0d939d0f7e1ea485d868b04e2318c467808514552d16345933515512cf638c87391402400c2bb84c70eef1d04905870717f11cde1eb83d318910b7e1eb8608809b51040268ea70e321ce439b837902b621eca7e8023003e56a46388f6726be08643a094491ffa0b7c3bb8c928e6f31c42b7c7190e8251249e68d1f1896)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6760ce838716be03d20cec73d021e2f3a0bac73d1789028e3f8936f187e08548b7835903be05d40ce873913be028c002855914a60d3c8948f1720ba3d3a0cec73916ca0e1c5ad4175926e06740ba8af328122c920cec937000a0b640ba830f108a44a480141759ce62b6a07ac73d13e1021e34980010d9100ce1e485991d4e000404086930df21b2440c88df0cf20a84453867d21760de401981e111fa4a9448486f50e2e0044394956f0eba01f6092814a8067135404091848003020426585ed1d4e350c04383bd009e000407a80331a863a9c02785ed00f905a6a4e85aa81eb1314261407d81ea489403e40f58df2527437a407d840a2152019c19d0d26350c2288001231a3a9c01984cb010e13ec03e85ed2ade114c02783bd01021be407a81690fa223847498175098616942d581f50d263a9c39789250d8a0ad448441f58cfa07669b786ca82d3350c75380f5044e0d6405140f5877a17b404086f901ea44c4900407d809e4e249ed822500f900060ce84fb0d2617b4ab78d4308a2114c2228ea7009e132c043803301021adc2fe86eb1a0e34f414e802903ea080c1138225124a32d404d86ab0d8a05a4094800103a207645c240018dd602042d588ad0e5e210c38b8c610e3210bc62080011996243c53983871505000662080011c22380433882c1108220bc8f187b104ee0ba41ae8d54921f2b0455b855b15a1210e91b83aa853b111469e86eb09f6114402784cb010e02043e8807d053a16ac45680ab108648dc48786c52a25210eaae871710861ca214ec1710539341e8d5820111a236ea0cecea7180e251c3498d43077a132c37c85ed1d4e021c0b08511006622fc2d284251a7a13fc07085b322da03e438b945b033a14dc390814a833b487c11388bf265206742d14cef9c16392412e8dec99a342942a48fa295d3056c1ac45a58dea456407f87d0806700ccaa3429d81564c92019c4cb1a86021c2d28ea7006617b405f81d703c246942298451053a2ba2621ce311c0e09746f44ae9aade1a4c9818065263e1fc45c24adb975a30dc6d38cd0853b350c753804f0bda1a4c37c86c5253e1a0c14e917125fe38241184a0ba6060dec54e46bb8d76187c12e8ada940306e40da80f32ad51b8612c86e091b72c74a138b7c87cb282cac943e39c3e38942c78dac81270f941f1869509ee024c46d89798bda211a2bccc4322ca33ba1f1c20307ca0f8c46d804b008e0a14140868b00fe15e40d8935102ce1e2c99286a90d9115e60f781f114010fd627a80ba87c70f94101807f1a86013c1f1897915d213ec27a828505020fd49928d8f0af208c24bcc3e51a86080c03f8d0707ea4dbc4bc86ce9a0f0f94349807f0406350c1f1804f26a21b2435486d1187e24ec0d88d630461341616392b70e4d33f62e988da87cb0f9468285bd0342484c11943e59a0a0a1496083e51a8633f2682c6f719fa1a4c14294d3014a350c1da840102b6469a67ec15b04650a16101828526de1aac66dc68b0d9533666df84351b81124634b82fb06f60ad46a294230d0a1244a444a7d843229f266bc21d2539333e9388424997f08cc75f412f89064504097436386c60c52621d16519b52bb609d813d002a2bb25d0cba1218d2c8e37e82ad16452e867c68fbb0a8e3ed22a5cba11886095465f854b1b29310e6eb854b1b252e169078b85188605346c84b85970a35d264fcc9f1f6a3edc74683d91f65333683e90c704aa42ca64fc147193d332e2b08565155d2e865d0854b1b2d331e7208f88993f409c758902307b24092639d0ef278131c6ae38184880704eca4e80150056100a635d571030931a616394f11a750bf634b91bf00da0bf415c4c41988238ba2b5c56b1cbd31066bf81431b351cde6348737188131862838c4b18c2050c6cb825d1b2931866f8825d1c21312e72d81431b513126ab8910f055d30f653b8133157530ce89e853e8aab46fc2aa806c985f31ac9994c178d324cba603c0af25352ea6890853e974332fc82f478f8dfa1e3a5bbc42b085202c47894b4989a21ad259ec3f72b2d2c5e34689a495d716dc623485190a24e3a26ec4dd24652b8e13a89370d4218ba570cde52072410c35e902a954f195c885483f8822021477645f787e2245430743558df220fa1a9c35506a617da54ed4a705610d5639e874106a92a5e2da91fc952b1d0c66f4a4f8d261be41d14a01a64a02ea4dfc5f70e7a0d56572834f17590d4e1a98354934b17b401d49798cf619f4a9048b1a316465a43fc4c929e2183a42cc5c102da19aa41fc5bd24890a4e1498ad88ef7345439e87431a5d02ee34580ba8e3733644df47078dce1cf4567864b1a391b9e572864b1a691b968c381928dc7378403090628da7086c10c8aea8d1f1cf455b46298c521082258c4b109f905160a28db68ccb04540dc4661800a2c441478f4c8cbf17145604145828a364a32cc73d14d5191ea1d8c3a8c531d0c39d8ad08aef4f3408790028adf1cf449b456d8e763aca2b1cc2b0e7630ba28fc72d075d146e08d83f32b251436aa384aa89df20cca5b44039de6100c29f44c7993e0f5c66844b798c234d2257d10120f10d561aa8a6088df1a2c65a443bab3e1a1c26b806880f701fc03d82b48843269457143ef85e22a9a16dd36716090aae3e58e3f037902ee17886c8812716f40499216811f16f404983ee80bb) (ReplayFast.packedGroup 6 0x98c6f143518bba179481f430f89b6134422c4247848e0032161d0af222e189488242bda16218848834247930243aa11ad0cd21a107ee98985d0839b0874a7541998706539a0c3c66729e500d625c8483086200d20bfc58d226504de99b9257079503de09281230096457206ac5970601034e20c927a80b312ac3d091dc801b379c0069091259605fc80e805923fe3d0a044c125024203dc29d4059a12600348489135211605fc80e8059020a050c28e8f9f03a645349d58f3101a616f42db81991ffe02248478081239a132c9fa9185046902260448ec9090231dc2c785d12129034e082817f203a424c0a18f9f229a01640e993ab011203e40db400d801a02268df8de6801b0164006908b00ae379a01ac0cd1b620222006c059001a10bc0368de6801b379c7648483006e03540098015008200fc8248f43212e17fc0698137210a09846c280350eb200344694137890600dc09b8187211a1f8c22783df0a3a424a0c3c17f203a1d641df8181030e07ec7ff4137890600dc0bf901d08160ecc2d083db08d61f7c89787e5212a091c2a781371f3d05663b8815882ff01646f387a71f3e04fc8f08f4281ab01648a440d380b201b2063c4bd061d01669a083512122425402c85e30fa1016684a84eb211a035476487d100e601641a890910886031c0688de701be172c84240c7818e0d4484884bb0886379c06f908505820af484490830ed2200c40087e90fe619f484783b708fe253426084670a9e3ffc2c68f9f06ca05fa063d099103201cc02c8351212212ec22180c70586034c3ff87611d8a07347ff80f91f3d172e35f909689d742542e584eb211e379c06f908505860af43c5909889d70d4484884bb09d620043f987570f62206684280df1bcd1ec61a8909105820af4844908301aa3b2440c908b0f62379a40cc8a9077e16342c7818102f63ffa3d8c0b10776112421244eb88860d4484880c709d611fc76480d90f6242122e5c5cb1d92035606a8de68ed3110c1a887b12121172e1a89091212a12ec22180c7016201cc3d38f9f00aa07343b087690ffe20b4275847b090611fc845908f227216342e5854925d6424a3e8d01d01ba379a3d8d3b3212d1e9e5768de688870d4484887a72126110c84b47a786a2424405887a7212e10fc975908a8f4f10bc1a890911bce4234218924721151e2e33e908286a303846f3426784ce0d42372c2e704320d2411f8ff11e4d1b661ab92690e491ae64d9810914b519c6a9d82b08cc3212c4b38d4281b70bec1bd83332ada134491a80db1db109e613c82b48bc34c9419945a5821222bc0f586e48b3f181c40886d88b3b29ac1a28a7e8b332f9c1a48ac08a9743a462e8fc28a4b220402e89de89db500452344c5898a27440858b68898b355c08489f68987152c9e04489998e4162242c8b9065227e2229c6ef0de2040a1fdc5371a010ef609983bc879310bc5bb8429005604ec6d243bd885e0ef45bb8429005604ec6d443bd9fae4eec72443a38cc233d21aec017254d0cd66e48dc10872370a187c6b909d90ba62c5855d1eb50b863c581f101890a7604983ca848b0c1c1848a56840b078c90e415f8bda0fec13f88bb244a27f20a7c69b0bda411413f879902be029c0a741e5860a08fc725941a83bf17ac38a9451128e030c17084252591067632882e7047e547ca0d41718df20df434993310f4a47b46a1809312cd03d6345837104fe0bec6a28edf25ca3fa418c8047040e0c448b9825f1e3227f41224087810e314a051c21b28e21e9c3de883528aa1b6c44440878e7a3132019c5b5297d0006040869300024c5c01984790162030405d403380024cdc04380330b3e000434986f901460ccc47e931f1d2a4a941d187f125b645bc0a540a38066167c34986f91d2a021ca1780330b3e000404086930df2028c96284d70cf255bc92b815b11fa4a941d1918525b605c4090814a814700cc2cf88de810f1a4c00083cb0cf21b22019c6930bda18442f686930002020437c80870e5e4b1401984d70b5614643979185074604ec0f240878d26000404086f9114e021c26b876300664cc499a859d267e260c8c280a300021a4c98b804f079e11948b78333187e266c9c586930df24ebc2c280f503be1c94376829d033a0ba40ba82051ac10ba670c8d9b066e37a214ec7f1028103d639083572895028e0408693262e1be400088a7079e013c043803326624cd426b87630b3a4cfc4c1899b230a028ca7684c306664e2c16b9221187e11948b782e9061e1c5c3a78357246e0cb408280f502ea081414e84890a490a7639e8bce81eb0e1c14e80f5066a021439e8c12866b1cf4581430f8ab224e2174d16f27164cd461f819c85b3211473942a1a892302a14ed573066a0ce4764419d86664ebc38b85590e421d3c19681df03ce04140ce82a103261e044068525195a0a745ec42a1943a27ac14ec1331aa5067613b81e1033a295457f8b43282e248a0f0cc8b19362f2449e8aaa833b149440787fb090a021451589eb0bc224aa051c3332716488461f821504624bbc3f8915901464ebc09d85590e42067449b800503c209dc8948da7069e2a2a13bca0f164a021464041e185b22bca0cec19d03c20e1c39e8b6283c31cf45a9419d833a00140f08175040b1cf40fac9e9010a2be20f0c92b060a0e1c18f87c11022149460d85c71831)) (q (ReplayFast.packedGroup 6 0x29847fc8b9f0c062e74173827317322284119865d1f36418c9fd813c84e71c54346827309551f9638a90010c2517de2178657270e37d217ac6930bee068213cc37505ea09e23edc68b0df217b414e88fd0cc1053e3a18562819f033c0a7459985ce085c5b394548ac716642b146a78cba086c30488c7063916668b08603150a30a48b08599184208642858bb10f322d8c8b091150d4e309a3ccd16106f22a14aa6835718522ec456e847f847e11fa38ec4e31cad1b2e1e986630436475c3f546a797620d0c11f87110c3254046108133067e1f1c8e382190e461a9c608464d8b3219346158bb118522a141a4823f0dca2c0c1bd86cb16c6540447646cb86ae119a353c5990c9a30a45d88799184116665d88c290d4e309c6108133150a08fc32586cb0b0255fc2cc956d15ae49e47d546cb984230a45d8879918211a9e6148bb10d261c8c608887f1842104454295af10c919366148c2b0c9a19143278c2d184e1c8c60846038d161a9c6af8c0f0d95077e92c86931ae6255c22383bb03be4e62277c21b09dd16665b18b0309bf47e43f54495892a27ec51644958c92193c517426984d23be2243cc2502662ed2236c581092a50f430185b3224a16049e685cd27da16cc28886fb0d161f7c99c846d18c63a549ee91bd27be4f4c10e80850212001438e84650fca137c24387f90f7a530c45785990fb51f962c093ed279a1f7c9ee821d0d161f9435384b7279a08741a98dd923f20c823f2c6cd073e0d4c65f45e58bca2bf2383c37b29cd180e2c0939c892b16049ce8581092a16e4301870712ea2e7a383c581092a180c672850f0b1a2fdc2c086950ab21c1a301d23f08ca160439e860319f21f8ea4c948c8c071cf42c08c0a892b1604301873d18161f8c2c0873d0b1a1bec9e68cf9097e174424b948d06f22aa43458ae5102e4ce425b871718c608fc410852712de4f4c24a8fa922f630da3f1c73d0b0233e4274868b18c64f4a3a6c0850b49180e2c685810ab23394287868b17ee180c5cf870799ca12fc02f8c63021228a2301c58119ca2fdc38987df1a2e1a2c287858d0ab22aa46928d1d0e0e1c2c98f85e9102e14d441988570c060c0c10a874c822f045c08f8a0d27251f7e2f6956e8fa34a4c91583aa8f632d2c19047a782b60d4a3d0c7791b811e6620883bc8f175254308461584b2356a2f7c5ef0c291da61c7938c8ec34bbc1e541d98d1607644924759aa5e234200fc045008e007a3abc46b14fd1d265738a57147e087453c47359cf22b6459f8217174d1c6e91a8e7a8ccf256482645e594fa2ffa2cec34902250d36a9f866706922b920b2d391293a059214ac37d18a102f608980bd069a54f205ec0bd068a044a05ec0bd03eb044c1a48a60817b0d04089834915a2244c392872902b60de43cf870d15961bac37686e90ab2160410a8abb065a0864082850b274a203c40487a9102a1c2c56180bd159217a439d8749159a0c2431d8a85029240c205ec37902b622d47f783ed14962a8431488df0d2616dc92080bd1371044e2cc922f17ee166453b859906822fe439d8bf50c762be43928bdd0dda244c5f9872912420d3c5a9815b06f21e7c98e8add0b020854a528105009608644ff93a505ca203c41b87a91e4e0a545f88a0d0976044c0fa8bc48b331cf42ce85e50682199c6008a7f02b6244c39287290f3e30143768581042a166498e8bd9020a4d1c40788370ffa3c9c604863b15fd17962f2873d0ccf550460545e58cce0d047f7887b02b61c94391879f0dda1ba41178227263a04141f685e5193a229c08983cf0e7a2f242cc8aff17b227ac35fc50b03d6207a333c73d0b3b2d741a7859c8bcb1cf43a18c088bbb24d448045cba8220fdc48689148b2f277ca3145558e762f9a2a9c10b02122d3a112c73b171d00f601e8a00819f17b40678225045a459c23b802e89771c9439486e9108e50442c144ab8bd6183c9758956826f44d409b446b8e7a29da10ccaaf04322c6c5e7837b095632ec7b884bb1972192c2a98b7b0436155417d869708d6155ead790508aab2abc5e7855316f60d0c18284ab197612ec65c88ed1979154e5e78aaf09563dc410c8b1b06f6400c1ab8add08fd12ee10c8b1b200612ec5bd822b0f3d14760b1855489772abc5e78343060a12ac65d87111ee2086458d895b0bda12ec2c98deb1d4e328c8b382150266306c19f91e923e512ee5578bcf09563dc44cf8cbb188a195c6fa924702c61e62255d3a704324edc58d446b9976400c235956307560ebc5bd838506822f3c3888f71060a47aa235cbcf1ee23c549188ca3252604cc6ca446795ba003210cc219274d102e0ea95a08433400c2338b7b0dee2abc2358cb9043233046518bcf0e260d240999189060a07943dc8cbb0f8a205438a9259067a0cfc2ac8385070e1cd411e85571836154c20583710a1218f4472945e88cf0d5c392846709762f3a235caaf0d26400c5e7846b16f655347b895af09551306000897e88d70c5c801828709822abc5e7846b1975130638a947b0982469c0ef44eba64a485499b44c1a31a12f63498d73088e255a25dcaaf0e2a32ec7b8846b16f612ae1ab847f86920032235cca30e260d0c09981e488cf1c54221c68b2b5d05a607c93b502d104be25c812e87bf297410c8aee87b71c6c518431b85220c6a1dfcca50ae2337a1dbce171cc2) (ReplayFast.packedGroup 6 0x10648d0801501e651b21e0c6190eb20f043ac801900d618640168027010e47eca789047160a11021e0c729003201ac016824f23f6021c1be83570dee0f04a9683192ab606121e0c729003201ac1ab85bb0e4e0ffc1e086ad234e0f2a3acc8d30e521864043842911a216ec402837d00c2491c3d182fd0eb201b46e9806b02c603841cd89c5002e04040d8823f26a23b0c57b48d38c3247ec04388d10b761cac469932f25223412469c619010e10a4468857f0e4d23461be86f72671232e6b38df1047e2b9a300cfe90c6d110e15c8041161505ae30c872906ae232c5c784430e520d5c4658b8f231a2d4411f837d02d60e6c1cc922b0c0242d47d5814720411806374864b1716229ca2d83cb0d2604a409c85b728de1744709416b8e520d5c5c8918d16a208fc0b58b61070e427c84d86570c96021c5c581bb025215c45bc416b8e520d5c4658b8f231a1ba43768b51047e23c473d887301f205ac2a686570c96021c5c588a70c0225aa2a6d0b51f56050c0a38f4b1bea47fc2a648cb8e520d5c39d8b90917704cc208856907923f4c9c88f6a852b21144e28251221e0a5245cc73d14fd22d611f8343001922b639e87349153127427e424d885210ac016824c90ff3014433c73d17e5216e42d8cf290cb0d0c8a8485b8e7633c242bc3d72966148a2b6c56d18bd215639d873d19c508961128b9090970e1c5804845938a443c1d348438e7a04a2420d1bf0082257a41ad25905f60bbc32191bf2781191e32384249067085c5934819a3ee158a407c5c3144517d62f893bf028643c22f8c5f11af5137605b85f509b91eb6ae2936e81ef03cc969819501ed1d560f38f49027e3e9c6f880f9257d1c7664f90291f7204fc7a947098e121c7480d826320411c7612c825520551c26807900d04ba40621adceb51d7211f475b434f809e49f20ccc317178a0d6c5f88199177a1eb41a7435b8e462ef48c68a770dd61ba438a8bdd1d1645e45f9856929e22a9a1a7c3d3069e29dc32e864b17ea180c5f9434f8c1220ec3e182df13d20d3c86242df85be1ca48f682df06b60864384925917e51c265e283d70c1220ec3e183410bd2043c18e86dd177d0d6e1a0835b0ac64b04a68435ba3da2f141ad87550e120f4c5f9925b17791c262b182df0bd24d2442d8831020a2fe438488f70a12538c5ee850b04310b7e16f86f7062e17f42c1837d0b7652ec5de881918c608cc34b912b17ea13f438e8bc485bf0d3c37b8317033208645ee810f265a4e942b1880f12e220dc16f8bc4869f0d3c53b47ad843629da0ccc833045a01745fb8a7724b60d3c10d8bf30c9606644f481090f59066637d85bb033120ce11685fd15f2219c02e8bf70b0229dc92d834f17e63c9c41d87c30642041408489e929c620bea2b8f308ce317b44ce89a50e0219c21c1c3830e565082416c30527b100968d7914880270094009823090431cb4ad7481f8bd21fac10d864b1195022604485428d5b1ab41a547e58bd61f9240ccde100d601b4923801901620384838907b0862109483a48038e86086235cc6b90216043c4d648018c7656123ffc6e907d91ff65318a650c9210441de8a568d1f1a3c10c46bf83c218a225eccd91b91078634987ff0e4625e425e95af0ffa1e7c1ab887b0ec208ac113822f2a1a1c94a76802b298a1ba498e88a7020a0f3c39e81e114aa2adc35f89c08ffb1cf4535873d14fe1ffc39e87fd0d261bdc40088fd09d22702400d2b9158d1ff63918ab684774a9411d44bb8ffa12ea3ffc73d0d2629fc0ad8a6b0b0613a463189c08ffb2cf419386ad25de455238dc72328b9033eae580ce86c73c4438d419d8686067207fc0ff06c51fe678a8c48859b16ec166446f9e7211ba3f9d3d5063103ee07d813a8fd30b8c58a4405885e1012220c42f08811d861178a0c886f1a2c21b4037815252e201ac0370069103e0849444859315c416483d7081d1d6603081c700d91b960ec8ea681b755b419984d10c760bec462837b0d5a0d2c4cc84091a8611441f880db26061aac178935b246e07bc1ac81252aba463206dc69b0d5a0d2c17d8999118a10246a183f104320ccc22883cf2ada18ec1a0837b045a0e1406d82e324aa158ca80839103b60d643d2918d042a55748f98105024a1ee497890b70f8a2fa48c98cd28d5b4dcc6a1434baada0ccc26888c5180e46948b6930301b60e42116cffb025308b4094937d173a0dec1a582fd82c60bf2321cf1504a6351221dc39b138a36e46f8814d028e35e49088d94869708b45b5812926fa2e74530834b1736195c34b902d16a50d2e1168b6b02524df45ce8a6124b20ccc965956d0d5a2d4c34b8b8915ae12ac0998b990cc636a2116c12926fa2e745a98ad717120ccc09984fb045a4edc5cd422d96a62984094937d173a0bec34b8619047e56bc7d58f9d0c96098c5cc8f8b1b2a08b48a442738d6e4e020fac34b0eb104a65308129173a09cc5cd865115e22d4c11f86e51732267c7538b8925de04cc09d8faa82531fa475385ed015609cc9c18b5302522dac3458b9b14c208fc2fb412983ea29843458ff9173e09cc5cd88fb16a656bc11f800d0fd217b46a18ea7076a211c4bf80010e46266c3b0817102724ba4094920d08760e6432189d68fd329841398b9b16a608fc3458b99114208cc325855684e73fe45cf8715231a2d4c5c4813315e2))) (q (q (ReplayFast.packedGroup 6 0x1ca41a083570202025c20e85f127224a4c13545f18e520d041ab8101012e107437b82a718e616e41d09250883b49e4129824f1e2a094488787f9043e005c0579149128a0266594863715dd025e080807b237e107404b8253049e3c54128910f002e02bc04c441da31a56dc37483ed26d21a6cad1905727ae4f6a04bc729237e01ec1ab8097109e3fa48f2813b18c1025e39491bf020201ec1ab841d012e0a9c250c1bd008a0aaa153c07b0e520d5c092819b970a0e940cd4097a37e1bdc09d813d002a00ac05680c1012e10b41bd869d23fa1f4415384a108b510768df807b083a0124638441d8e5246fc080807b06ae10742bdc3a5030910762bd841d1d21167e09d87d1002a571a20ec02b083915eea1d8d328aeb086c10b8b128aa7094c46b89c51cf5106e2a989e5021e27320f2c71103c909ae135841a8133025c92580988a373c7479e81471dfd10f621494f10eb50406043851b0cae01ec3948357087a138c11f8575248e01b45bb8aed014202bc06e8251020205340a18f828aeb155412780290276312a2aacdf1029a050c6dc92931b29138e5a8810913cd10f6043851b0cae01ec3948357068210f42aa835d049e37d411f8b5113ce2f742bd81eb09c637143b883a50f76514c9e045558cae363221ec08700c2491c3d1806d1ba6058c5bb8aed014202bc06e82510e3a10f411f825517ba15ec79e443d9e8e3d2421e8f448a37021c03d872906ae0d0450b8b8d17c222bc08487c10ee63384271c1eb1bf9137e9238dd30a850f56306823280f7496403d83b799e61cf4670426f84360f5c18e87bf0f8220dc2cf426ba78205342f8419b8bea4f020b5c7431a25036e10d883280f7186406d807b010e05ac37b912b09fa31a49238b7707a905ae89e807b010e1ca40b580db0cae0d0413594e304de066c393810f033a2f2a137d4e3010e195c58c8575021e3dda135c07b010e1ca40b580db0cae0df41a081051ba6066c57b8305047e22dc10d8b2706aa2cac0438b0f09c613f472b419b842e0c843df879b04d609bc11f82e717c505264e28ab481fb18dc0cd8be309be33aa03dc07b01b605ac3948341231a1bac37686ff01fa46fc0a48b2b0e762cb20a4c149033706742aa414997c633dc393823f03ca20b40968385070e308c439819703362e1207ec72901b6463437486eb0c320edc5768149073607c4918914b00ae005c28d8613049e03f439d8be319d608fc325854c8c6f2cac57b8b270ca20f021dbc72900f6463437486eb0c320d5c1db81bb0c6e0e940f78195030a2bac93c8253049e094401680c31c290ede39480db0c321e741d2929318c249e41298f15076e251459586a116591e760d880f9170918de0a4872906ae463403d86190376184406d861900f6518449c91ed26fd1846583818487074de474895051a02506430841bb84664bbc0dd863682931ca41ab837d256a463437486ed0dd601ec06d86190dee0e0c8f0803f23ea02bc058806504a246bc4b881490f3a06ec16d82330bf51e769bc8a0108f220aa1c1d18d0dd21bac06d816b0c320df4a7181b903621cac1c180df0e02019497a868287072bb430c916900ae45243098017049e03f42cd810f05be19443258cea85bf3ddc78781471e5501ee06d861906fa1ca437b807b237e4634374912b05be1e7441d83a501be45bc7d881b90362015c8a4872b070600642eb8681061f0c3c414483b86fa071c34884408f3b0df41cd8399037206c497a8e0e85bf463437686eb0e522bb430c91bf0ff2036c1be835723c247fc8fa80b1038e46bc0708701268205243ce82df18c603f49bc842d214e08243288ae117261a840a38fea85bf036c30c872906ae1a6c18c842d214e290c16f82088f3b0ae44be82ae8eb351a40a94727820a043ca718ca885bf05ac3938bdf04361d0c16f472782d61ca41a08a95078308fc2f4821b111220ec3ce826a80f71a4437b912b01b6186439488fd18c6174403d83a50732443c17980fd07822f8c1048ca919c608fc2b890b28783194435083c11fb22f721e0c61906a24dfc5a484cd214e410c2ef950e81fb33dc5f38cad19ce194411f8571216901ee8c6837d0dee23f42e8927b18c644ac37480db0c321ca41ab87d100f60f046ed87f90832164c07e894310aa33dc67386510e4d106618c8e051d210f060d781ab1709036e30c837d0782234439585b72b5e17441e5841905f62b5c22080db035e318206dc2fb0e52186439595af06fa11040c2956d118a16ec1ab8e0f04060bc40f780651286014c9bc92e70ede036c67787270c4210ea393ce5b0bbe397a220d1bf22d20ae220cc619078246341e588d10b6e174439595af0b761ba40b5841915da0efa1e5c4fb05fe49321dfc61922d245248f083cb00324ebc89b8441214e1b1466683bf0c96086c84044418af2192c10d907f1e82050c7cd441991a216ec39583c123f6186420c82ff08824e2451b809a88831864468872b0b7610643948399074a4634ad786e90dda05ac1be835708820f2c2a8875901f221cc3934759ab0e232c10d83be8e4f4e4473744418e520d5c9779201083b04ec5c244198e5256bc1be83570fa20614977920118c100de394918d2a5a0d5c47c823306fa49a48fd86eb006e10640168019083a093c8a489390d8e061220cd3b906fa10b43b792af018213d4a8186cf074a) (ReplayFast.packedGroup 6 0x496455282df03260d5c52c875700f6006420e8a9f021e3c3445d956b2a0a3a44a2e404586fa1bdc31480f1057e18a416f817b0576064c06580450c720ffc7e8404580321ca415d925906ae463437483cb09c2012cab58045070513865c291bf00ae3a5c7d88fd10902175c7ed42bf8c520b7c394817b0576032c1ab82bf083a34041ff8b850796015a20ec37d0dee03c21e0c8bb0ffa0efe4f98ad2857f18a416f819302f60aec0658fd1057e0d5689e88e6857f1ca41ab81270c6a0afc5c242df8e5205ec15d925903260d5c1be80cb256a00a400a802b0ae625847e886351d220afe1e59148857704ec56b80151535064e0c9807a84db04cc09687491bba40548f0813f0201032e394835702f60df403d839b074a4a4c0f882df04da04cc0988c3d01960aec0d588f90c510aee1778628819729bc4528055050e060437b923117460aec0658d6a857748c470840cb81960aec15f82c1128e426a065c0cb1dd246d401884b509c21df42818e5284db3f1c7dc826d1f2e48c46d2426d8582060413642dfa526060411981931f2e3f1c7dc82c104db470c74b91bf1b49064e09988b9187905ee8fd862882730414a9c91bf0a0104061198f0d1e7a03f6099874881af0df41aa407b80f6028e560873d157501ee92c807a813355c477140978e761cda03dc0990e520d041ab807b0146035c10a8101047e025c07e8f150aaa0264394834106ae01ec05180d7042a040411f809701fa3c544278d7882032d4427187b517bd03f6119804122de2c2c2e740998e52028c1ab80d7046601ec4278099012e0d0450b8b8d17c2321c6748109060a09bc65380fd008245bc4208b0b19e2150c1e786a681fb1ca41ab807b0146035c4278b8d142e04247f4813b1e2a2e141d2850681af028c04c8097020201ec3948357068204e406b810501fa285c5c68be1190e33a4455821b0f821e0c0bd865d19e20bbc1e58b2923c20214ac3819282f71ca41a080fd17c20d5c5c680d7020a01ec50b88ab0f821e0c3df8837014633a410d8099190e0d7412781252876040404b81390c120f3c25688f52b0e176c6b38193074a120433340fd81ae04140518729068205ec07e87b717bd03f60bd872901ae041405183410e2208fc13691ff23c247d4070924d01fa0dec1d58385105909b611f872906ae01ec06b835d049e025c0518139028e15ec6dc41479be2051c6ca417b8e520d5c04b8341014617c4177822481af1ca41a0835700f6025c04c80a30272035c1cd817b04da2d445c5823f0c9617c43fc854c84db1ca41ab807b012e026405181390682035c1cd817b07420e941368a15190a04240028085164e0ae439585ce84db086c13689e7054f08fc1df426d8c96086c0848f4082f7285c5c68be1190e33a4084821b000a3bfc79a808506722ca43fc8f2c81af1ca41ab807b012e028c09c80d7142e2e3467481090436146a06bc72906820d5c03d80970132028c09c82df16a227545b88b8b0be208fc17787f9171e035c5bc810b2a960a9c78f40d78e520d5c03d82df13aa025c5a8823f0682028c2f887f911aa0bbc5c7837b1716192c99480d704da0b94157817b0755035e394835716a21e5c41e80d717210efe3258ff485bf1ca41a0835700f6025c051813905be138c084823f142a443432589c707820bbc50c42df8a36036c10d87f917be08fc78f8f49054f051c780413986ae48ac07c939102764a4c5768029002a00ac1278bbb134227bc4ea89e7142e285450e823f04360e1c82540a39d4e1ca41ab807b02021c8c0928099012e028c977813b02720a9c918822510b6107408483bf05be1944644441d93ce271c0ce8a18877f042400282df010a194459542a78e520d5c05192ef02763c5403d81010e46049415341398e520d5c05192ef02763c54080918d0dd201ec39181250d26229c09c82a7854e0ad61d28b84854f049463040a382024634376872906ae01ec39181250132025c1bd869b03d2028c17d933715ae2314204956d056a13d42df82dd168213aa051c7291e2a0d5c03d81010e46049415383a52526028a153c101231a1a6c391809906f61ca41ab807b024a09ac5c2813d0fa202b4003867084d71a6c1bd86e915da33148b7807f0756164c97a955c8133040404c81bd8ffe463204cc07b0e520d5c04c884f04663fa41bd869d027606f45c2804120aa33120dec72906ae02647f4813b020201ec4278341012e10741d280a3a462318204cc097020201ec3948357068209ac15385f1055606f41df83a51036026407e8cf119d218bc58880a2877f0404394835700f609ac1df82ab824a00fc15543bf82020a9c394834106ae09ac2f880db15da025c20e807b0dee06f42fa80fd0d2a463440d92a50dd2037c2da85d1077d17d6317851a8be32d445c68aef297a2e2a153c72904d62bb41a083570202025c20e807b06f60bbc34e8a9705720e948fa81bd054e17c45a88b8d16f2447409445f18212146c10d91c517be3294a558cd4854f275450989e7140628645d28a1484d71ca41ab8101012e01ec135837b0d3a2a5c15c83a5054e527407c93910dae26844ea89e7142e285456a9114854f1ca404b826b06f60d041ab8101083a30d4153426b8e520d041ab8101012e107403d826b074a17c415383eb0fba3a422f8c0f9272204f49da89a127f6284c27b802084d7)) (q (ReplayFast.packedGroup 6 0x463438a8f1505821f4463042c1a31a1c54374869d05e60bec14bc2970075090e1bd872906ae46fc918816322de110c135918c832704c434e837b032646fc28e82b705720bbc06f80570486463437487150d0212349f34243a31a1c5418741938d3a2a5c04a80b900be1744997819283ff003c03d872927820e9472c8433181a2e14208812d079239120c9c00f0e520d5c0c98881126e086c8c6841b0e2a18bc11f864b0aae1e2413a4193801e064c10d85791b15064e03d8f3d027315842b2821882631a741bd80cba4d2463204ac0b90e520d5c37b837d0b7a25c406b80cb14d22a5c04a83a5232a3fa486140cb8e520d5c007805f01ae0d0403d80b90b7a1bdc4b8837d02ca032c0988233021e08642b28f97027247ec09983a515ea33b45ea4131842e086c3c840cb8466032c79e8eaf1dfe152479f84d9021a0f141e181fa821b136442940b980be1ca41ab812500f647ec05c810d0ab64e9a086c561043102e6394835700be03b409285bd020e035c37b8971020a003c03d8341017247f40654107824a46fc8ff8a0081731bdc394835701723772065c21704364fac520891d163902e6092920122564bba02fc72906ae47b405c835d00be1fdc0258e0c80bf1ca41ab91ed01720d7403d93910b72017c26f87dd001e562c06591fd1ace085c57391910fd9032e007807b0e520e9496f91632392109426140b98b72129202fd13d0f9501268df91ff23a255440da404582663692007c07b0e520d5c1a080450326003c2b2856928ba1c8c92d80b900924cf4116805f14ed0126394807b001e15941ab81290e5201ec0c9800f0ad2517492d80b90e46159402283410eae012402fc30513722b0c5658ac9021222ac28785e924d501263ab872906ae064c03d800f0aca01141a085b30a2212b49948107079e041452880f3115616bc3df84650ff626e452593e51541003e007872906ae017c0248107020a01ec1a08757019613a44558ac30f7220543858ad0819704cc52f822d03d65234434815480bf01241bd800f0326011402f949d1de6032a02fc00f0e5201ec1ab805f0266090c0868edb1b49043603d872906ae064c007805f026601241bd8c35048601143918c3307e62c244af862880bf003c0c9872900f60d5c52b81091e1a04c402f925b021a3ca40f58c3c821b1ca453d807b0326003c1ab8a570212043453c932914ea0124143834103ce0e6c1d2919f1ec63d4c53682c10aa60e247a487d50fae479c3d9890b0fb20baa02fc72900f6064c007835714ae04240868a7900920dec61a8a6f28ba0f4c7b492471b1101260078193008a1ca403d835700be07fc0248a5702120404086d2590e4629eca2e843d24350126394807b008a064c007805f03fe0d5c099810d1e1a042412183a507423ee416d8e970c5a50540248f1a85b702141478a591f2e39f411942439e1a04247c381eb025107fea4e813b25264c1c29f8ef312a9043651e80f189d2292a02fc00f03260114394807b06ae04149c8835d2876212402f810d02663e5c078945d24b20f02078c35d10924e440998f972876017c92d80f1077e2992078d39102660d7492d824f1f4e50ec08280f10c42187c7e9876f1fcd0436394807b0326003c9c88357008a0d74a1d884900be04141a08a57147e29e43a483210f7e20dc086925b14f6335c1e786291d220f2c8f0410d8e520d5c52b8105008a0d0403d8193001e4e441ae943b1092017c3a483210f7e20dc53c945d296e496453d405f820a49643918e0d28ba10a491c805f14de28fc41f8a7a80bf04cc45d957d1d2d003e0c980450e5201ec1ab89af0266003c082939106ba017c4248f9710d6496439189bd1176517202fc0450e5226e403d89af001e0d5c08289ad020e26dc28785c300bd041e0c986f70b661c1a007c729008a0d5c4d689af060a01ec0c99329136e0b6c0868107137204cc389887110de0d04a4686df0fc620741dc875123260cfc16581ff001e46ec12186190bd2188c30d89bb077a1c6a16dd329136e26bc0998f0d276a3dd42e189b883270114394807b06ae064c4d789ad137226cc3c389c0832701ec3948ccb06ae011435c81250682064c15f8a7114ee2404996940103d6204c53683031e521e141b8839b28b2103a15fc4e9299a08620c9ca57045a04cc0f58f0d25263ca2065c13b2526167c983404580f6011466585bb019620bc29e40cb819647848fa80e102f7493431440cb80f601142b4945d24b61594565872900f60df408d8105008a15a4a2e925b0e4615941ab834102f6032c1cd81950eb22b2409482db060a00b4910864d23ee1ee43e29193070e2b42065c17b01961ca403d837d0b760594631811b008a15a4a2e925b0e4615941ab8341256a0b6c01681290326142428785451586367c9dc92af2a05064e56485e9020a501c31487b90d2e22848a8417b80f601142b28a76819701ec02285651879011602280cb0b7654b431440cb8e520d5c06586590251049e3aa901e8197032c34740f19fca4e447bb40cb80f61ca4022834128020a4482281710c5102e6387871314f501160bd837d0e5201ec1ab8341008a296405c949d245603e49c880fb06d6538c540932d153d02e6314872906ae05ec0c9804501e20b7c06589a9017103c65518a590466291410e8f968173296409380b9153d032e0bd8729008a) (q (ReplayFast.packedGroup 6 0x1cf44a28afe81cf0c148a887b90f8a1f9a065c21715ce1cd41c38a408173010c2dd945726220df48c692690dd21bb404180330e520d5c37b83a5054e039c94f92b50a0651842b9829b042500de02185bb06fa463493487150dd21bb4041800f1272118406180b122b604c4109818505360c04960803681131ca400780330086020c8c687151d4e0df42dd816506ae49fc62c824f030a0e946b385510436051c5b6823f1699020e02185bb06fa020c89e853b0c1a032a041c72906ae010c2dd86f70e0e08ca021c72906ae010c04191bf02c601048b787231616213c04494570a79020e02180830e520d5c8c687151e2a02e41088fe9043d084604194570e52010c8c680b90a7a1cac38a8f1506ae0b9c2d1872304224bbc10fc13b032508468c687150dd200cc1a58193027a03043184193801e0b7c39440b986ae0d74ac58539109218348a2408380861ca48c68c330dd61ba48bc958a8087010c61980430e520d5c17385a3001e01ec9c8943b06ba020c05c91bf23c247d401f8dd323fe02bc05880e10112496439191c9085a1cac39782b9056a084417590130a8e405a05cc043260202e4394807b2722003c17383570b46020c6b3819306a231ca0c9c72906ae496410f40b98e520d5c1ae943b00f64e4400783a525be458c8e49259085a130a041c07b0e520d5c116866b0aca3f8c09989cd03d640f40c98242808700cc394835705ce168c007807b0086020c1d282a724b20c3c39183f32b8e0cfc6b380b906a3086c15a82fb0ef50cfe07c939113420cfc63285c7101d0cfe72c8d8b0aca28942aa430f81060a9c021833f061e5274201853d0e564cba19fc0330e52020c1ab86f7287614e4a18868d25490c3e007819b0e510a9e92c910e8107020c3948357231a515c38a89c504a2093c96f835d1b8e0eaa098d2590261020e15380438e520d5c17385a30066003c03d91bf15da491c22491350086015c92c872307c20f2ca2b914b015e02b405880df0e02094423c870901060dc49c6838504220ae4395853d020a0c3c19f83511486098c5d0433f801e1ca41ab812904363452187c00f0e121ca41ab82e7006601ec1a082eb061e04a40cc9151060a1ee43e2919284230b9c019800f00f61ca41ab82ed05d60c3c094819902663e642a38f9481071ca412882e70066003c03d835707220eac244872d06f6084417682eb061e04a42b18199070e04cc0418b36861f177c25742ed914207ac43542eb999a3e5c2a7907285cf0b9c2d985d084db09b47cb42e7a27a1ca41ab82e700f64ed400793110a7a50ec090835d0ba2173c97782eb0a7a4964086824f09864d048f042eb8b9e1bdc1cf933927f6311a173c59526224ea429e42df970a0e9463042db883618bc11f81331f4e3e8c7d08e8907b23e9202cc12500b10b067b682591e92151c66842aba46a0daa153c185001d087e0a4835d049d017e6b786151ab1012602c8ae700be012443541dda2d23f520b4cd7904b235da098c251018625b206bc133012a18bc571823f1f59025678282551e010166757841b0c5e0a9c440404992665702019c72906ae1bdc06b8033043e0df44b8804880671ca406b91bf00f604c49da8357006608b42b28095001e05a40ff8059015a07748b48057229224fc00b92591faa273412789db04da218a02cc13101ae05a42e89547268217642da805709aa01620ffc1d72b4105a606b91bf02620df42de81b70372074446480dd00ae143206bc72902624ed437b80d7170a0e8492885bd0b6a257206bc72906ae035c2de85b90249035e09885d10e520d5c0b4869901ae4fa4176812482d300cc3948357045a04c49da8168826347b40984169812a1ca41ab803302d21cf457941698e5202541ab823300f615940b488ad1acd05a604a8729001e0e948d893c12ae22512098c729026216d40b48357006608b437b85a3024a494403d872906ae15941d081bd0b8e24dc77e89e082631ca41ab86f703fe0df42de8971026246fc024850124324652024c5bd1ba6041c02487ca848701ec3948357017107fe03d872906ae00cc1168565012a003c0ff9391024a0d744248e0d043e090c1d292df23924f02121c5651ace21ac57381eb1f91087e1558dd283ff01ec3948357006608b42b2813115da064c33581bd9eea3f8c09f903c832701ec3948357045a159400783a525be48c48a5866b1fe63332098c07b0e520d5c01980b9845a15943358e58812b1ca41ab803300f62a5c09885bd0b72025454b85d0812b049411685650cd615bc7ba405f843621ac573893311b500ce3948357032600cc02f81bd0465017e01992590326025405c805f182e07fc1218695043e13dc17f931b275e136c00c91491271090e394910f07320d5c03d800f056a4fec09e81391e7a41ac8278f970672106a0ffc0330326025405c805f103601ec09c800f0e520d5c0ff821713863d4c1318f768067064c04a80b900be003c03d872906ae2014121803324b20b0479e841b0c5e1314208823f20e6093482742c1842e270c7a982551b1254547a442b590d62b9c27493ea83ff3cf483089c305ce09d2019c05f0172064c12188050e5201841d2839f231a1c548878b85027a4ed49fd803303fd090e394835725de058c09d82b50e520d5c92c8f1502c64bbc09d8c61001d064e05c800f06f61a7409881930486) (ReplayFast.packedGroup 6 0x1cf44d340b5934e1cf44c740a9a44a0dba050c18d0efe460a04bc03705c102568d783ac8117044c1a280bd0b3a1962040c819045901fe03f8081016a02dc7564089a13a370a041cc930e72324203dc05d27b901663488237040e09f402c40638d2e0bec50540598d062ebc34340498d2a4e72022c2dd233500de0f780648067049400d88851ebd00c678d83eb248d00960d5938e801f51343828cf88017496404b872906ae01ec0128139006e2bb48df8033001e0d0403183a501be34e48fa808300163ec409385d1037a02242198045047e171c6b2400b806e1ca403180df2292006403d800f06ae009409c80a10106015c1cf83990eb247d469c916f074a025c57691bf00660d0402481bd0062113442f800b00b202a416040318e520d041ab807b001e00cc0128037237e2bb409c809700c60e648b78d3923ea037c02b80a10106452400c804900620e942178095277210b43b7903328c20a1c04580a984ea220449b862f0c8a543a045c0051ee63c0c045409580f6003c01280370272018c06f9315014101262e0810d1d4a4d2c02482db1ef20a1c0028f0d1ee63da47b58f63059e11a2031c07b001e00cc0128097006e04e40508063229202547528019021a4f0a04ac729006e018c8a48017049e006403d800f06ae009409c80a1010645a402b91e1012e2bb40198ccd012a02a405c93b90ede46345c986eb2a06082205cc72900f6003c019803715da0d5c0128139012e028403180572292005c1279169199a47840418019012a4f0c054c44d231a1fd437595030112416a04acccd15da025422693f505d62d2416080d7083502566668aed237e02543b780a8812b333417582db1ed6153c04a40a995da46fc9dc918d17261bac10482750b520404395872f0885018e394807b001e00dc1ab80250272028404b80af0162038403180dd26821c0412880a90172032c8c6826b241a2492065c72906ae009401983191c0a264205cc1252ad605b45c98209223242cc12e90c681531ca4057825100f64d04058800f006e0d5c012813915da3334054937901da0494ab5842d020e05b442c82eb0e56086c997857881531ca4057825106ae01ec01281392682003c66680970e0200dc06e80e101422bb48df80a908920bac5c982c104123ec413a40a98e5202bc128835700f6009409c9341001e333404b8701006e037407080b1015a028457691bf1faa11649dc842d172600ac1e282090b623ec42d481c504ea1cac221810081432bb48df924700d6374c036816300c2028476d81ad002e4d0438e81bd049e0bac12a8fcb19a1025e01b809700c2028492640978d161ca401b80b9012e0f2c8a48017049e00641ab807b004a04e48df80a905de2bb48f08101001e1bdc9d7844d0196192c44088fd0ba215e463a40cb8e5200dc8a48017049e0d5c03d8025027246fc05c80a905de2bb48f08101001e1bdc31788fd0ba210cc0de83a5199902e601b86930171025e03d8025027200dc576809702663f9205cd32f270e0f2c8b440978e5200dc1ab80970153210411940978e520d5c03d8025027200dc8df800f05de2b9c83f408380ae0772022c1290432142c0228d13191e086c0878856808b1c3c0228bf112020c14099823f156501169e588391022240201bc037004a00cc007872906ae01140418097083206141cf80cb01524dfc266845f12c234040cd40a98e5200cc0128037008a020c0078357012e10640c2839f0196118423183bb2a0a066a04bc80507fe13f41638c59189e197404b90fe8107443c93c8131049e094400b93f5080a118462788051725011601b803301060114098825127ea1182022c033006e020c05480b9001e01140c240b9a8c202e2054c083231a1ba41bd869b2b46451478a80a9019700dc019813d0fa2030405cd37f127102a6394835700f6009409c8037001e064c09285b70ba2396c72c8089841219442194083a31a1ba401280330e520d5c0418f15008a1a6c30791751a02087a041c7290066009400783571faa45d4a398d010276093c0cd4045804a1ca41ab8f1525de04ec0444037804a00cc3948357006e1a4c8c6932f0dd21e2c453804528e61ab411840458e5201ec0078025006e1a4c997918d02720d5c02195af032603b409281bb11be069c17d93031cb649d412e843a808704ec56b92ee806f0094019872906ae00dc4b0813b1a0201140168042808b1ca41ab8033004a00dc4b08d010276101c00b8043849e064a01bc02500661ca41ab8043008a020c6038251006e3fa4044d201032500de394807b0066010c0228083208e301c1288025100a003c1ab883509860e9417f803704d9020e39480330086011401283571d22117c9bc81310325011609d813d00563a448d2404388c60094019800f0e520d5c16383330466201462c86d320da1cdc39e88c0804b010c0128354806f2b9c45085650089009604180430b760df48c694570dda1ba438a926929c64c4401b91bf248e015c8fa91ff07c202a40e3959b029215cc0128365042500de00780330086020c8c687151d4e16ec1be86f7006e49fc044824f18d221340c240378e5201ec00780330086020c8c687151d4e515ca718115020a16ec1be93110dfe05941ab834107c200dc2ea80b9030a184411e95710aa627140ca81ef08ae0abc62395470912090c06580e70332))))) (q (q (q (ReplayFast.packedGroup 6 0x52943cf41078c96189a080c8a305f601a46c78697284613dc54e40ed86f203b41d340bb952202ea076d15d0f5a19da038c07111bd039e3a18b5881bf17142e48bdc81bb1cf404740d78d2a13e2064cc3509f9031e41b8078817353345f440b5979a281415f8ca0811f52046888057801601345cb8bef2902344402b8c570b0232dc66e404d97de2b1c1a4804c80e719a42cc405780e6015c687407380e6023c6848ac71a162fbc05a842f02b502d65cb8343047e195c277821b0f29023e0478d0f17de342c563842f016a1a6c598819d02b62e5a05ac23f193217da047cac71a16195c2178693270e40b45f740578e86340a02ac10f25b9013656394811a22553401f823f1a1500fe1bc83572a9a119a018c37b294a1a441bd91bf016a0be48a4803f0662015c02a80b9003618ec15b808f2596031c06b8a670212043c06480311e6201341ed40d7a05e053487240c9830e194a063cf5f1e660964ab8800c811f46fc05a82f9229200fc00b805700aa035c05c842f003618ec143808f1ebe3c947998f55000a3d6444a82590bfe4b3c06484830c3200342d0875f1eae201c3d580c71ec1023e8df837b016a0be48a4803f0662015c02a80d70172006c06e8c1d011e149206ec37b0662006c02680dd20ce0e5c5ba821b192d037600d863b009a0dec1988a670212043c32980dd089e3cc41ed40dd88da116205ac37b0169035e8df837b00c2058c05ac51f0571015617c916f00ae414a00dc63b06f6244c02a801b075e443c17c800d016a2bb48b79149007e18a412c90111f2204fc79940b58c7618a431d89130e4a1ba400d837b075e0be4179910f04ae001c152803a8037244c31d837b0036211405a87250036035c15286e912260bcc31d829681af0dec48988450c76032e12b86288037032c02a87250dd21bb400589130dee18ec1bd828701ba451ca7b8845246247fc03692cb0656568c2178581089e037c17980d70d22006a06bc00d03fe458c35a824701ae18bc7998f570dc23d5200dc39d001a006c0f788fd261a174452184b51256433c83290d521b6096484340df81ba4524918837b074e1104157840b0e564bd48ed40d78a96436477390e31daa437a065d1bf12260dec42280b904ae0a8c4ff40b98c7618a202ac0551c4d02d64ff862880ab004400580b5228e435c06e837b29ee3f0402a8913050e211491891ff237e01b4965800d20ce3d7c9b58ee5089e43840fb80eb21ba4b3c1d98746816b0deca7b8fc1075e40bc17c80b5229200fc09f8f5e816b0deca7b8a92815737d472486251cc102a64818320814f439c31090da814b0df41c781670ed206cc0da8973053237e2050c58d097e16342e880a503ce05741a6900507364a4c8038f7f092e0e1c5f280a1028611b480440a582ba06047fb81eb14362fdc287835f070e349204fd5cb013e0fc40528227045e11b45d440a583da070a04fc1172739025639e822c810f0d6401240798c964f2a03bc69306ee05bc4d885ed0f160a74054401f803e027a03ac72d094e566c0dc80f307f501ce359828b15510046008873900221d044ca40718bda1f7c42385be808b09fc0af86708023004402280b900e60de41ab954d15ba262439e807080e701cc03b8095031e01e403a8087223e4c3c4bb408780ea209c3c287d3081e262c0058079014a021c2c0894f0fc62442043c0a7010d029621780a7129e24b40528886814f002c03c87e30b06241c052887880ef01dc04ac07911de1f8c46e407780f201d497b8823101a51fa039c96511e601cc4a9891909d2222c0c78c6280e7240440987c329922462022c011131e25ec4ca891f12d2002c2ac80750b92511a008c0b50022011437b8077031e23f404a8073113621d4443878710f101ce03a807303d6042c0c58781101a4d1c47785a5122d025603a80730252247c0c8889080ef0044022837100ee025410c4077802201141b886f700ee02560c7933480ef01cc4748911031e169447e8882808b0dc40224071924e11fc461401180220de4022c3572a9a21144c4804508fe01da022c9270e7a247a008c011029e01140948995123e40ec4c583870f9e25a43e4808b232501163a1801192921bdc34588fd00e200441bc835723024cd440040118dee1a2c47e800b0022160430183cb008a16d454b847309ee12a2022c9890d1656bc092807900e6011404a80051d9a106c11f86b8812b23fc04e93db05f6061403bc8c30e7a22ca022d3b9008a28cc34f867d2ad901164c4807300ee039c06f8ec71d9619f430e8ed280231bdc34588fd01ae0044053804512261c9404a8989086e1ba40558251019611d44c4868b00ea01cc03b80e701be3a7c76392f50cfa4d5436440458022029c37b868b11fa002c03a807300ee1c8435995af131210dc51980cb01ce037c74f8ec70b4e0112073c989019601cc03b8edd0cfa09a206fc0730c3e1884778867d1cd1032e03c80731dd63b32053c00b08e6157c2c14045ab060bdc6038044812b18b47d78095013901c637b868b11fa1b943d286ab019601c400880a701af2a5c1a540a78bda229c34582852a4e029c000816125860e42038c5ed114e1e94372800b00e201d4039807712f2266c22893db05e20ccc4bf82850002076c75040cb80e201d4039807706f2056c1ab889f29da08ac3b08a33065a0a140798ea08173) (ReplayFast.packedGroup 6 0x342134c49501a1099e395828c8297052c55f425d82960d3a12bc14b068d09560a5928e8497052c3f742438296333a11dc14b111d08be0a591b68457052c998422782964942110c14b05a5087e0a58e7e8427052c942421182960e4a107c14b151908360a588bc8413052c337420782964ce20ffc14b0ec507b60a5957683d3052cac141a9829606a20f1c14b12dd07860a5944283bf052c95241dd82963a520ecc14b0419000e0a5800283af052c10741cd82964af20e3c14b253d07160a582ac8387052c8ac41bf82961cc20ddc14b0de906e65af89ed021e273a024c9a3009106d638987e680f74fe45ef40499bd601ec2dc804912ea4e72024d39d18fe11b402484a083671f7c3b6419d84ce26fa024c04918c5066614083628327073446d4191899a191a0b6c0570ed9053e0a588fc826f16d40264057831601c4359814b0316350c0b685ed01a21a4c0a7815b06fe064499b813700ae08ea0c8c14b1a863a9c349848b09363a54a93416d831606440ad8ea702da350c0c54191831606440ad8ea702961a4c2f68d4312fe50443c58001241a259c2d98a351d2a46bca85419180e2062e38c807a829f1c643d341298c66053a06ec59d1c39023e0ad808a809b04a40ad808b025252140ad808f009a210a039d2c109f90136094818b01a203745f4804d19f61b2c561404d97d20c14026837d0252521400585830b7603440088cff03d22cbc0398ac28317062ca4291ed0099062e06e8c8c8253023c094873d032104a6026818b0702064ca4283572a9a21140948bdb157211fc1db41738b3a05e2094c08f025216740b94129811e17440948be914ea2fb42e3818d8c96439a094c8450ba204cc094818d08fe08820c5c08f290a210c047818b0e7a2fa20c5d48500161604047818b060a52140058559033232bc0458133021e471c3b8815683331c34a42800b0ab21cf410c81330bb9064e047948519aa002c2c08cfb0ba215e46588193172a1e1c5f5419399aa52141ab8ac517d654342ce94c68323521400894ac8213193c06840b9829625c202cc31900b1010e2f68042816b052c895404da9060134a1e40579a86124c4bf404d809a02e402b404d816a03440268b8717b6334c50888af03d6042404587c10ee637f205cc73d017104a6a7b8fbe8173002c2ac804d0252287c5f48109011622bc09987c10ee6055a05ac00b0b02064405a808f0172062a0c8c08f009a02520c5c73d19a502e639e80b8809b062c0ad9485009a0de41ab800b0b02063e81886ed23010136026948506ae18ea0c6d5071585062e0c5804d831a013439e8cfe831b1cec026418ba9060044a1e4179847e00fa022c01100161a6c73380450d6212aa0b9c73d158505c61b9830b0cee50a46e6815b071a17820b6c0711281053eab895b48297052c0a741618432043c116415f8bd20a220a7c6f70dfa0d4c37d82410a5d052e37b86fd06b1046606080b107e903be08793ee81d34e5443240d1a40e0344301955481a3034490380e900225552074c15b240e03a44218b6e81d33164a2e881f177a1cf45e1404580fe0dd4822804481a331bc39e8c5a817b455c4c285f3099102ee1888d2880cf05b41614043853a1982008c0110086019c077942a8087010c00881e303ae1d3a033c18f0322002a008c00b031a0bfc17b80710d261adc0c7842f0e4625e40ef95af00860d5c086879f06f254348c0887b045e1d8436c86eb0dda1ba4015931d0c1e062c08c92f30326057c05d85b128562bec23a800100d22a4c008859d017a044c06886bf2a9e07ac0bc83b680230d5c856959d007e36f47108dfb058a0042021c06700861e92033c18d0d26063c391814b149e54a43d2916f01d2167437c92a500cd03a60c78723001605840a780e9299a028a0a5c0710d264e140c7818d05fe1cbc0cc87a5002646140b8815f029648d40b9836a8297063c391807103321e949779201031a45bc009897905fe25fc0ec800100d2052a0b8c07102e106660c7818d05fe02dc06083f482970e640a5418f831a1a4c0c7800b072a0e6439294910dd249a4299860e831f066c0ad8199031d066e2c1800a8157092c0554149829251720c9c2270652354439484512921063600586930da206340c8c4511a8506360c880710d261b440c681931a86126c29983b50801064e0c8869327d2064c34986d1032201c4950848b12fd06662e584ba83271a4c3688c0728ce063a0c8c6930da2056c228860f0dd246020c7c0710981063600c91a72aae0f9ca99418b8ede112ca1541878432142c08788cd23ed05b615e861f0c3a428a0afc72312f216fa074c15f045901c603886ac819f056c1ac885080e30ccc46284090c76033c1bd8071037e350c228800b06b1033e17d837b118a1a6c37c878d192a1ab4204899b2ada146415880e925ea1e3434d86f906f61cc43f48c95019e19f42d840cf83c6033c1c840e986f61be464a878d00c64c0c462816d08120004199956d0a320b749ad80e90b6105b61bd86f9192a1e348be930282c329cc35f8a7682bf1afc52e414f84321afc556414d87d217ba0a4c08919920cd421c87791b05051e31290da81e3251451e8a3f135603c452440d183c226d2008c01101a1050e0088744827300443b3413180221daa093c3d70436167413786db0dba181c9a28522822f1cf44f0410d86f2)) (q (ReplayFast.packedGroup 6 0x42608482e705260b04170826f07e24f72149c10905ce1cf414983f127ba192c16142938e7a0424173826f0585042616d810902db0bd4149816d15bd0a4e008829285eb09bc12f80112a8a344a084c10905ea0b6c155862904be349a17ac3f12221088e39e8bc882d729cc3258bde82131adc16d8109044613f41fb816a85b7114400542d98502231c66b42b3856605b41378a78856729ec12f8bfa85630aac53d822b18050aae1378628853f132c876427fa4ee09e42e18286828f051c874414b829643b2068c40d01a109f621880d084f710e4068427789ce0342137c65701a1097e33180d084b710fc0684259886a0342129c41101a108ae33480d08447196c06842058b1a46820bec58d02f901362d5804c83eb16b402641e58b5e01320e9c5b100990726239804c836711dc026416f82de01320d4c5170099067628c804c833316dc02640f58b660132038c07101e905160a28dd082e31674137415f865218020a8c371055504be35b939c809f00440274119816e0462052c1ef0149040e2ce81e4814310c40504101815e0662072cebb0eb1033e00882f4819b1674a2a40b58b3a547204fc723013d0286066812e810f4b2c0054079897a034202cc551199205a409f8d9304b23652029c4ed1491013e01680172bae49fa023c2330aa20bb46bb4037860e0c1413b401d804a00740ad837b0b16157417e80371fba04946c4403786f61a5c012801d0aba162c17e81bf00e202d42bf82db1c71009617d86970da2007417d802501ca2ba47a8402585f600741bd8025006e033c0f040378f5e46bc61a84fe804b073c574801d86f60bec9db82e7066a009413f827b00b203040238253003a17344d4804d0ba20b643e8804f2606223401b81b304ee0be4a4b404f949a00dc9218798806f02849e9401d803a0ccc27b8caa803b01c423d93b7004a011c129833504f6016413e837b040e231417d8697006e16fc00e9303039e074c220858504821c5c44c93c104b608a4ac58b4111c208ba00ec37b040e16fc0238335004a09ec02c80c1276e231417d80710d2e08149548a4d03aa1104027858504822e140a8857d0039013e366867d0b621bac37985170b0a10b459181c8806f011c19a802504f60164060837b040e231417d8697006e07bc22092a91ea2013c14f92ad00a5013e00e81af0b0a2e12023c2fb009e0dec1038047010e0bba027c04f06b2073a027c025066a09ec02c80c1118a0dec1ac8100808f0cd4012827b00b20bec14f80470096013c029803680b323141f7404f85f6009414f8047009e206c9db804100960b9c03893dd00b2173402682d90ba24f34655889905e635b471d80790a7e120441885090ea5016603893b705f6206c17393dd033a3f7444c80590c9607d416f815e80b33f7444c864b0e7a08b416e815e808f009414f807112bd009619a837b040e231417d80710d2e49841598047004a040c158822b00b1040e02384991fd2097a012c2fb06f60acc1118171067e030405f9261008e0cd410388c50d2e009427b84711a321264366802f25121bbc0d49303039e223491b8329020506a603492a923e256341a14025a76e190c19f80c1017e0bec1bd9261066a081c4628697056200940d481af006e11049548b850da2121444c434388a646ca19fc33506f6081c462869705e211bc24894230d0a17e411585bd09ea11e219ac6971ab906ae1bd81bf006e06ac9298e0e86631cf4150402380462ee2196c0231b41028601180a0813f008c04f432b80460d32007c023001d0c3e01185e485f3008c24342f3804611b2175c0230b2d0b9e01184b685c3008c37342df8046131a16ec02317ad0b6e01183d085b3008c25f42d38046125a167c02311d50b1e0118ce4858b008c51442c380462b3a160c02315c90af60118b348573008c69042b580462fda157c0231a6d0a8e0118c36850f008c67c42798046349213bc023176907d60118bac8367008c544418b804628ea0b6c64901a10446288804c812f1a5c1bd81bf118a48d41d580970e6609e2011c2a30316008c38c87db0ed90176ab8824f138a159a02bccfd299d008e0c5828703663fe40d9944100ae08cc0118111042e06cc510805d0e32049444083591e650446011805703ea5104510805d1672272458e86550221008e0d980570466008c024816c80af1db402b82b50366008c3f893f128820abc10b85ed14421c6445383cf0e7224dc16c8005225209da15bd40523e61ec2157cb47055e008c10a85ed14421c6415a88a7079e1ce47bd89cb0c0a2c9215ac7df02d90abe02b8b46855b00ac3b0936283671ce40d94199818606620d9c1f5288206cc32a935e83671c649e9818b0bda07d43818a210e3206cc16c871f10ba202c3a082190e7e4424a578d22836706cc0ad42a7913e01320fac18b0eda1a342f9947b21761e2c0fa920d02b64bec4fa42a383160a1e38c828680af25e402b4237a85a08da14ed11300990a6e1f281ba844f0df42de8226829f053c02641a58b52013208ec8bf009901de1c085bb0a2a069408e8a8e808701dc0214299a2ae157c2bc42979ae2013c93f95790f1e08da146c10b125215849ff428b8d2a06fa07ac0f503c10a261be820684570dec34b822a850f01c49ce428589b6090a140c21d064109b62838263235a35da135cdaf0b1e38d20e4c1c908b6) (q (ReplayFast.packedGroup 6 0x1ba4344408580020e141bc83a903de553443d815b001653dc42283a701c6031403f80ed010a136422787250dda4c7496981a703ea0f8c04fc59d022601244c64085800201fc1c28379075207bc43d83a701c6056c042830123f6460499286ed0f3e043422e92d926390216000941f00020e141bc83a70752246c98e82a5034e49ea03fc001070a0de41d383a901c6056c00880d480ef244c00040498092197c55d40498b86172456840439c3a37b46cf8037866e044a012c00b0001008e0008723002213f200fd24f063d004e08880f5032a07c408e81e5001f00741244001a73a0874000800f0026007ca1b8d1b08ca0724137850f00864f32009c00f0002004c1b88b448027003c012801f0026008c9ee821d00024f3401b8899019a1efc85d87a904e2021446740238526003a009c001001e559c3594001867e008c00f800f273a0004024801325de012c06781208093008c9ce800f272601242c48e0c80934e74011800f27260684349814d0852000417395a904de094c00f8f6f11324f3410b80851d81010e13f859110461ef401b80cd1131000600f804300260002021cea7004500069ce8023001e007c3498d4307e206841fe83272aae4bbc11c920d008625fc49286a900020d14a06811d03b605da021c37103ba06fc07a404182220b6a011c01f037a0b9a00fc33f02b6003c0708717025e010c024802327e2027c1bc8041003e0974296807e8083008c03b800f02b6027c0708717025e010c09d887b06f2047c99d815d04ae1e3c020829d031607440be418b801e056c097933b0276550c0bec2f3170905760df81110385047e9b18825041e06fc088402380ee04bc00780e10e2e21ec1bc832f023e008c2a985fb04ad008e0ad800f01c21c5c0978043009256a408f807710f6007c298822e803f056c00780e10e2e04bc02193d30046007c07a8111065101de0ad800f01c21c5c0978043027621ec173832b013e01241bc830b061a536c011807702ba56a41928e8f08ce3afc167823f061d0576007815b0092027c09780e10e2e010c185830d10f6536c011807705e630ba03bd3d3001e4fc4412801f0539010e007809f0092010ca7f82cd29c20c8c03b412f801e056c04f833f17810386007939d02b601241bc8b448047003c0ad80490109007e09d827f258e05f474c8ea902ba0be200ec0bf2339003e09790030046043c00793cd055e007c1a0801d11323dbc801821706421f0440880e1055e007434587db044e053c9ee955310fa0b72070c00f1fba4f4c1579003003e003c9e68341003a3dbc44c821706421f04408892904dd02167b793d3010a32aa00fc00f055e007400f8233055e003c00e818b003e1fc47ee808b05d23dbc9e9897918ce0384655418b855e007400f800f0fb608ca011c00f2799007e00793cd11320abc00e801f042e3dba00fc2af003e008c041c37d0b7a0a2a011c8990b3a003c8018f8f28ed007e44c859d001e007c2bb8f32803f04148018cab024e3a9c9ee400f801e2264120859d2a1a16141698fbc801f400c157800f04f20ad416384e50b0a008c00f827f258e0a1c7f1818b22060aea00fc2790046161416384e5056a00741a082a7003e158c47187c70d16202c0a7892927a5007e04182bd008645ec00f87e105890a1e2b088b10e15062e08582c4801f0abc1a3810b0ae2003c39e818b05420a1c02182a305be205ca46833085bf142c405879322ee179c1e788a727ba089c16f43478e7a0d1c0c582a1066221f44048815291a0a1a1a3c34103d61cf4150828d050d0cc60cc8288810314849ca808086530bcc29d4317a2c6191a118c2311c410b661db85c926ed0b06713827b1c4108c670d827d1c39087600e8f6e83a30744ac04203899e33220dfc029062245cc10194292b0106f69ee93cd05821cf444c881f056906ce726858f1ca906a6061800309b905fe0e1823081770df4a5d407f840e4e7202bc6130c1e08c439585d28087010c346805680874e7419f807f0086015e05c939d01764f740df805725821a2c0d9900304fe0cc4182817f08ca346c173881f113105fe959882311321ef406640bba7ba06fc02b821d062e0cfc163939f25821a2c10c82dd0366142c963827f046606a483782e71a3605fc99f405788264f3419f837706162a640808585027a090416c80bb1c12225c8e495c52a860e640de819900ad06f6963827f1fc606f4167832919990b661208a99027a16140b792c704fe3f8c169c2d30e7a008a161c10f05b10b06150881f058106a616182b5222a08b202bcdcd06160ddc0b781a90176015c1b74283805e0a0cacf8687068b135c8764343a1da3ab20dfc33f1edd01fe46c807e83670ddc0cc81be835306a40d981e4867f00749ce40f381e656020a5c4d702950bae21692730056006420a40e1810a0baa037cf5f067e3d54a788f5704f635f47ac80e100dd0cfe12d82591eb2411c7ab43359cbe161c6da432d9b86370413d8dc885fb09ec3d042e1a8ae0fa41f881290e2a109480080c3000504a638a85eb0c7e515c0dd4109a55604a40848715001614a431f85f303750ae624e86af09e50abe15c873d055d04a6094939c85b703d40d2426f865a0b1a094c10904de111468d90bb0d1634f4094867e852716ec144426f84de4f7412f889884df0424ab3947b07fa00740ad920d2175) (ReplayFast.packedGroup 6 0x400980270b760df40058581008600e42a08c63052613f405c84a32aa206da01cc5bb06fa081c01c405183c60612024c16d000100e600081a3001607c401f83a50b0216ec1be94bb004e056c27e92d70962172c061869d0466094401c4013804e004c14e4043800200fc1cd800b0b0216ec1be94bb004e056c963803705b2318c0218553015619cc6a186910cea08cc1b683cd032a065c0284043800200fc1cd800b0b02089c01385bb06fa52ec07283a50e42056c1498043022a046c295819503c6173c024804d846600e2024c915082a070c02b4043804e16ec2a09551000216ec01f800b0b0207c41d2837d2976173c0db8c310136005c1278038807f000401385bb06fa002c2c0815b0e4a244c3758043007e02e405d804d082e0c4c9dc8048809b000401385bb0016160405d80431226056c060842b0093022c118403f8002010c2dd80270e4a1bac2a0811b06fa49a4489800b0b0200fc1d483af22860aa48ea92f5009204d411840498002002c2c0808e807f000402185bb004e1c943758541001616040ad91cf00264b1c045803e808700042dd837d0e4a49a40058581008652fc0e392c1180e469444e40438002002c2dd80270e4a1bac2a081fd06fa49a42c0815b09fa3a0c05c848f2a8e105c020819501160f8a01fc0010b0208c48ab819507c500de71d8e5504fa391a013c0010b760df493d868d044e000401b800b004e1c8429b85290b760df42c0815b2af249fc34885f3291e06ec31f831522ae0eeca2783670d1100e60c28628806f00040058581006e0a4c4544037806e000400580270e4214a40f1858129e216ec1be94bb02ca14dc0ad8399073601d40a481850c1a0a5a01bc0010016009c39085290b0253c42dd837d2976059429b815b0d1a56740f18037008600fc0eb8df51b1a36a43058e571c6208dc0758e8b0972072c1658de104ee04c401c81f701a2050a021d59d006e00fc6fa8d8d1b52182c72b8e311c0603ac74584b903960b2c13b8139026246ec1298a06807f0acc13d8def1c5a0ce46d140379c92367c6f68e2b06720aca013c0010016160448994f10b760df40b2815b011652ec4228e2700860424160402580021c4c0998305000e022c0058559021e471c3b887c702aa4be419e400f821e01540ac40078002001c2ce800f06f25534422950d004a00fc56f80271bd200dc7e240278002056c005858106f20ea4007803f028203dcaa693b9240a027c39286eb03a5009600380250b3a18a2012c00102b6002c2c0837900221c941e5863b0dda1ba43cf9031012600941c7846e804b00040ad87250dda002c2c0801106f218ec818879f012621ec15686e90f5e31549444007800201fc0ad8085000e004448987290e4a48ac2c086ed01aa0464a06837910f61e7c1e5863b294a48d4062903123e2075406980490331001e0008027000e244c56f400780021e7c000954d000201fc0428379000e0e440ea801b2699001e0008379294a02140ad80252456009c1db858100fe251c006933b0616012c026839d000e0dbc979816f258e012602490ac800f1eb40038d432682111c06e8e250a9e3662026c379294a27fa013c15b0002009c3944049819a0382013c07f0c320944013950d01c6091a013c07f0c32094400780ed0002186402487250232009c27d86c5125e01a4ab1404980021d942c0807f0c32094435a87010182136c3d784f1267645a4000800d0e4a006c05386eb060227fcab1804903e6069c07b804c804f000439286e90dda009c08980010e4a1bb4008858106f204343cf801b263a081c22e903109264b62089c0010022493494487ad1235009e000801109b64ee43b7924d005a009c944893b2b8a228ca4f40ed846a113c70c40e38c3200340078963089e03b407190d30c3e4342071c00d1c52187c81790e1073a1b3c4ff80e3218103b6076861f1c5103b60f38a9281c71af4210407f80020214171820b05aa01fcaa69563003a4b7c0718adf00020664aa68725048e1bac9dc81a481c7021416a803f041627fa06ac001122600344108466810b003c01f8e1880ff0004aa6800101aa01fc042817905b10356024807e819b012411f82d880ff02fc0618d4100fd021605f80c31a82038403fce25007f0434000400f80020e141bc954d07520e9c07180852772003c06680d501c201fc17b82d70c52167401f814710fd01fe06a807f01da044c2ce846a82270004aa6838506f20ea404283a701c6003c06680d500fe03b443380e12772029c01f40ed80020e141bc83a9074e038c042800f019a0354070954d14fe3014600859d0319038606f943f17f10356000838506f20ea41d380e3010a003c06694f72a9a2114495804902e60b62066c001283e0004066819906f20e141d4931d032a528402640cd80020e141bc83a902b6002c2c092df00fe063c000879f00020e141bc83a7054a49ec09b80cd00020e140e78379074e0ea4071815b0016458c281954d010a4ee48b792df00fe1604a3240cf876e2fcc2e38c04810b00041c28379074e056c00585810752021496f81f9244601fc06781d30de6067448d931d206208a409140cf8002056c005838506f20ea404292df00fe07e42c080cf0cda1e7c412800106f253dcaa68845070a027c00d40cf80020336a0f931c810b0004042838506f20e9c16b82d10e4a)))) (q (q (ReplayFast.packedGroup 6 0x56c011853327d20f542a98001001616040119247007f06140bd40398002009c005813d0b02008ca7892470e4214cc29b85290026056c0a98039237a00fc0f18043009206140a480f125be07a2024d2ef038608e2021c001004e002c39080230a52160492394f1027a00e401f81e30a6614dc17283a5073e077c0a480430c1a0162021c0010046002c2c08027248e53c4196872102b614a40f180130a6646f429b823305da011c02f86e30312081c134403f8002008c0058581248e14dc0098109040500e60008027001604f40118581248e14cc29b80390212127493d83a1199100e6000800b0b02004c01185290a6e009c39094f1027a0fe40ad83f7046600e4923853303c600fc0f9832d02920bb40c2804700be0b941cf81890dc652fc134403f8002009c0058721004614a42c0924729e2078c29b813d02b60fdc1198153015e00fc020c3a500b2052201fc001004e002c39080230a52160492381e3030a035c3144039a48e127c320941501b201440a440378116006a017c0010016008c29985ce804f0004005858102b6022c0118027226a042471340278002002c011858102b6022c92380010046002c2c08913058253c470e40238002004c005858102b6008c3d18dd300d64b2c03680611db606b40b1829d002e005405780ad2b02472401785410dde184c92685cf004d00be000800b0b02008c035801700da02bc8e48013015a374c14e80152b02058c0d68edb00c24b2c3d1815b0e56099c30b86d1004f18a438482ed0306009c115825f145d009e838907b04fa41d2011c001001616040ad808b0026008c37586e90e2a1c8400d80270e5603d430792c704663744712802d8e6a1714450402781161504713835d2a92012412780ca8047000400585810026056c39280230e5e0dec1b883a1004e064401784fd005a5044acb83270dde012c0bf402d805a01e2017c0010016160439280230742056c009872f06e2009c0c8807906f60044016c23305da00fc6f04027807200bc060915709b20104966805480470004392800b0b02004c011872b0a4e03d42dc8043074a133c8b192df252624c43688003009a00b40138036809b455c212805500560742021c001004616e40058535008600040058581234a04f427e8b4500923322021c0010016160401780f5258e0004021800b0b0210940ad872b04120f1c121915701ea01541b3868680870004005872b0b0202dc05880c1017a00ba011c0010026002c2c0815b00ae008c01791570c8e136402080c100ca01540798540804f4a2c31e8067019e0edc0998fdf1f6e3e9435d8fe08047000401380130016160401184cf286e4fda011c00100161604009815b24f6009c026864700f23c2c000800b0b02004c0ad8647004613f460381e10d8208cc17680430c7a01246f0404d8002002c2c0801302b6030c8b184cd09a201e4021863d009a008c27e81e1009208cc1768de0809b0004005858102b61a64a1b820d28c20132013c00100161604009927b004e458c03987af07561b1c064886c80e700040058013004e030402b858100ca1504095802f22ae136402a804080cb0004005801322c603042c081110a5631b4963805522ae00b404440278002002c2c0815b004e00e202bd391293a1502021c00104a2000c37792b0807f375412c8dd6804f0004009800b0b02009ca5f850527ee39b44c940278002002c2c08c07234a45b4659889280270004005858102b60df42dd8027007e1c84a5d80130182029401c8e83297e469201cc243005f00b472b8e3704b2390a016c02d04b609ec719402d805a38f2009c001001616042dd837d2976009c01c802f1c7a004c72b802d84fa3922009c001005e00e400585810b760df4a5d8e570002002c2c0815b004e00fc39085bb06fa52ec00988770072015c05c915702ca00bc71e8e51199211f408a811b0a5601a4016821f00e6010402a83b101fe182c5e2402f800200e40098877001616042dd837d007e52ec3908165004e056c0328e3704f638cc6ce805725820aac01782b102660eda017c001004e002c2c085bb06fa059401f94bb002600e40328e371b7e36740ad872110ee09ec7198057027e360408a811b0a5600b40178c63084617640218d430d22178c18c88a11ba900b60168311053610a2034c1d923950196000800b0b02009c2dd837d007e52ec01c801310ee1c840b2815b04b2096c6d18e4322ae015c96082ab00ca00b40158019039a144c8e58def00d201ce9a981a903f501a672a804100aa03fc1b38e2d1bfe0ce406f838a80cb00042c08429084a513c0618213011214ac14d4057a2ae0a141258243250e10a4061804100aa084caa8829a807300040058581007202e403940398002318c00985bb06fa002c2c0803909fa301c0e3839100c900e6aa380130b760df424784a30082475433282048027000401f839b01ca07c40058721004e00e4009863f0536000437784d32561004e000803900264b1c01f800b0b0216ec1be94bb0e42009c0ad915700ae01549418c390172092a02bc001001600fc39080270b7616040ca854118761bbc37995510132514202ac335008601540d98db280ab096c13540439caa096c71d40398002004c963803f074a002c2c085bb06fa52ec01c9157208e10a49b8824d18761b3c0ca833505560b6470986288073) (ReplayFast.packedGroup 6 0x17611980db1e65016e0008077076e028c003808b004a0024092805b1432004450a864b1ebd016e012873b1439015602a8d7c80af15bc0b04055a48e4b2c036806b1eaa3d64058801904fa109c7ab405380ee0094011800913ca22d450440518c52167401189050152086c5fe404d8046001c593932d1481012600493a6805b0bb479940258002009448980010e4a1bb401681f100920df4003808b00ba18a400d8101060227fca528260807b008c0048ab1150e4cb455e4025800e022c024856d001201249d38023265a0df40118563004a1cf45db403b80460024183803b007a17149cd8cac807b0004011800b0ab2001c00481611706086201dc0090046170c9968218806f00047e78724805b00dc016837d000e4ad411383a9075e0b54024800927f6022ca308301261a03648ea81b103324de46a090ed07c500de0008007006d00b60008007006e00041be83a9009a0d940b78913044e0ebc16a804900761cac016403b807617e4a308342805b0004004822706fa001c01e83a9075e0b544898049009a0d9458b816f258e03e41198145005a42b2026c37d07520ebc16a91f0809700040049490809300041be80830e4a0aec31d86ff0092000431d89130022008c003800901162114119804b076e013423f8a49155a2af41eb82c2809b01ec0b5906680970004003808b12262114006863b002208cc011800900961d248338d3f17a629c45e886210c3e041a025c0070466022c0118009004a04cc0c98f908093008c004804919162f240128c8080930004489817500921cf46414049804600240128133153e31ec0818b0c8047001c0118b73000e08b43a180070012012c02493e280970004003822d00222eaa024c007130e0004024800b0ab24f144048815009a001c0258b5c809b01343488049000e08b4a46814f00a101360039381000e08b4004804d20ee01460248007011608b40288116809b0004003868b0c060044024822d0046002c2ac80090576053c96385c3009a04cc5a78b550e92295c59d8b56809b001c119822d115a3e62024c0010092013430183b6809b0004003800916f2008c5b8804900222e2c52e822d001615642f4864b1cca0b24345810b029e2752011c023000e08b4041937a8093001c11240238002001c0048023004e0494026804900221d2c78a805316f227545c783b714ba2d44085865124cd014e003822d0012014c4e98b7f14b62e045a781eb0ca204cc11f902125263eaa029c007045a045c003808b045a07ac14680e68093001c045822d00120122026c007004e022c116802300124bec024cb8b16fa27640268b54804700040118049000e00248f7881b045a04940459077000e045c00385fd046607ac085805107be3ccc1d28f1c80a307ac39e828d16b901260038009045a022c0248b8f170227740f5828d16b101360f5828c8097001c04a404984e6001e0008357000d010e57a884b16490106396872f002900fe0c08009024a4e8201cc1691b1900be1d292df128e141a014c00100120d5c0b0800106ae00242b74015800208440ef93e9228a49ec1d08015004f0004011c009033500560008357001204940118015004e4e842b140278002005401180e506ae002409280270a0e35ec0148d8d04c635da014cf1504664bbc100896b132d009e0008357001204941a0800b0ab250d40138f2303d6061c55d402780020d5c1228009024a0d0418d80530f721f34314801110363574119809d162200141b0828f1d550056000835700120d0400a402380020d5c1a080090026005620d81b90d72270c18489370e1a0e1c621823d06761f1c3dd80b50129004e000800906ae0d0400993e100020d5c004812506820c1445587b90f8a005450189b3036a08f4283401580020d0445587c110221ee43e2830506ae0024092800b0ab21b54290850b136a27bc283823d06760e1c50e401393ca27344f189e9123a279a004c02f000200e400580230b020024955863f2ba6004c05780bf0186301c15c850480270004009802700161604011803900124aac31f95d3248e042439085370a52000c31e804124763322009c009027a02fc13280408013000401c800b004e1c8401185330a52004c2c0815b007e03e407d813b027a48ac014801500564bbc05f80ad018247245dd87e5001206ec31e8255251619e434a84a8807f000401c80230016160401392470e4214cc294801302b600fc1cd83a522c64b7c1d0831701ca18fc0248003037618f40c2928b0cf60f748de80f0807f000401c80230016160401387210026056c01f933f0c5100fe0008581248e14dc294803f25d6252c05b80c30086332412f82e10531010e02480030ad500fe000924702520cb411982ed1992022417e8d76807300bc000800b0b02008ca788027248e1c8429b85290026056c01c80b3017e09440208049007e0b941cf83a527f60f7419680112af20bb409d86e305ea052201fc001001616040ad80230a52009c39080390166491c05f82510082012401f40418002004c01180ad0c8202fc059800b0b02009c92387210a6614a40ad81091d064694a1b94bf009207a41cf805b030a566201cc0010046002c2c092470a6614dc009813d00724fa40208109093a080a020c001001616040ad8023004e14cc9f483d50aa604f4a7892470a6e0104000800b0b02)) (q (ReplayFast.packedGroup 6 0x34ab8801700820024012800b0e42001c1d283992356088488785090de651f41b4803b008a09d401b803f00a22862022c0010012005c00683410046002c2ac800705f6011415b87c110225072022c015001a0d04011821b042e013201ec017001a0d040118007001224dc39a80a880770024010c0170046086439e8bd9141e0afc656401f800200240068007002e049400a801f074a0084024801105f600a40234021804200e601b873d005900de00b8025004600245138ce3057e2fd2016c017004a008c0048a3918120afc67b4021800200341d28009000e005c09280150046004417d810f008d007e004800d000e005c09280150052141a00dc0070466002400b812500ae3d0200cc001002e00341a08023001615640038749006652a443540178002002400b91fb274e000400c800d002e47ec05c8025004621841a094010e7a009467b40198002005c00691fb004a008c05c88610682500467140178002005c003800d0036004401b8233002a002c00486030d160a240a786c92596006466d95af00720e6417b9379033e0a7c34093570de221ca00cc001001a002c00d80170d161b249658007002200dc1198015020a00641d28c0f00b20aec00d40198036336c00bc001000e003400d8011006e08cc016837d002a00f402282e5074a0e6417f86c3256a053c00b860305e21aa4607816706da05441388303003200ec00f8105036246fc01093b500b1007e0198015001a0d040118009063a007c3df8b1f018e2c7201dc00d06824e6c0114019802a008c0038009043205849f58127003e2cca00bc00100320df400d800d008a07fc17f83a5000e004401b8233002a00ec0d7809b002e472c15d80588077003400d80450d86053c0258019074a00f4016803b0d49012e000800b001a1c84003814a80770004003800d002200dc119837d002a002c3908009009e07b4a8291cb1cde016200cc0010016003400d80450d86053c17f83a5007a00b41a08023000e00248df91e10eba2bb48a492c700320d14351862b027e043c0b0835b206a1cf401d8c1e808b00f4926801a807b0004003801b002200dc119801500164b2c36281850c0649e201bc00100220054006800700120cccab6808705f600c40af8fe912a200dc1cd91a913f100de17d86972ada0ccc0d593028063000417d8333010e00546358d44803700040168009002a00940068341004600c440987c300362f54087812723ee2ff45d98045006d006e01888130f86002400d803d0431006e00a80230062204c3e1941b101220540128009003600f459094331cea066201ed4c90045006e00a802300620c140168025007a043c0b8801b19d500f600a80230062204c3e1802500121fac66140378002002c0068721000e572c3468d430bda3a9c0a79385038a1e2c97782828063008c0128049021e4e9462f402d80120094011802d18fa043c01893a5191100c60118025001a2f1c0048c7d021e46e2016c031066200040168023002200542ba800b0ab200dc08780e9232d00c60008011002a002c006834100461564199956d04761a5c17d84d1033200dc0878b830062085410d82ef011a30540488096806f002463c403180020054011800b0ab2043c8cb88130f862194016c223178900560008629005a00548fd8dce802b00b43148023006e00c439e8a7f155652ac34a8137002900c60188036805b000401b8023001a043c31480110682002c2ac8007009600b41bd8dcb00e20a449cb83d7007900b6000803700460034087847b0c52004400583410ab2001c016873d0e6a2b644e083d70c09012e000800d0c521a2c0118037021e004400583410ab2001c0a7919710261f0c02580530e7a1cd48a88a7e80a70004006862900220d040118ac90502292a025c001001a0d04011810f00161564314868b029e2e0c1be8011000e372c03885630e7a2a2a01bc0090d1d00960048025100500ce01180070012064a00ac001001600540064031804629dca668aba805b000400683410046002c2ac8ac9154229dc1eb940e8057008c5f881271789009639d874300462fe4a668ce6803b043c0114015a4f612cc00a401b8002204c00683410eea002c2ac813302ad003603b80250012001c006862f0d72008c20d805b11690036000804b000e022c0128009024a01dc011801d005a016c006803300363d7c01886210c3e3d5c7b0876f09b600ac3f9813b1e660bac07e8f06806326f456584e914f500b6003808b004a0024092807700dd007600e8001000e022c0128009024a014c7ab800b00ee0154025812d0a9e3d749a081f91e4a01f422a9169006200dc016401d8002001c045800b003a012c2858559083e148202dc0770529014e000800b00ee00940038009024a022c02a844f1af9007602580070116009400481250046086400e8f5d0b8e283c2748bd8803b002403b8025000e04940458219003a07e41288f2503d6014a025c001000e022c00d8001009600246568aad00b6001c0458025024a008c58c82171e6608cc008859a80b7001c004802500ad012e011810f0002017c02d807700960edc051800701160094004812500460174392801b1ebe1ba432883ed17c6338c595874d1911017600080070116006c051800701160094004812500ba008a02fc0010146001c04580250012049401180110036) (q (ReplayFast.packedGroup 4 0xd04011800b0ab244a401040038006003c012400380020094009803905f6004400680031a7245bc1cc83a5004e002c22792cb237e001c0048017024a0054011801f003a036c0028f351e763cb479b801b1e3a0704165862107661dda012c001002600e417d8011000634e48b780270016113c96591bf000e002400b8125004605849f580051e763cb479b801b0c42028200fc001002600e417d80110e7a00f2009c01f0e7a004a00fc0010016000c965803b004e113c8df80070012005c0928015004a008c0b08037000a004440d833327d600ac1198f3b1e6e120c01a82bf1905004e00080270016000c2278aed259646fc0038009002e04940128937005a0014008881b06661cd41198eff1e763cdcabd8034801f1cf40048219002e008c5ec8a0f09d232b2001c3cf002e003400f803f0052000400680270006012440d8011008a55c400b8041000e0024092801500260eac031802f006618b479a83a30085000e0008045001a005c02080030a1200241a0800b0ab2001c00781610101011600680170082000c37995711cf600a4009400f801a005c02080030de655c400e801306d2003a009c0070012005c09280151b1a09b46bd40038002005c005800d0e4201a496f8002801f00040068341001615640118017002607ac007403f8002) (ReplayFast.packedGroup 1 0x90042000401c8007004600140018015001615640774005800a00e4003c001042a000c008803100310016000800d002e001c004841b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33777 : (runProg 6 (evenMask 217) (s33777,get4 s33777 0) p33777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h64 h76 h84 h91 h96 h107 h112 h116 h117 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33777 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,Z7329,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5011 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R (R Z5498 u91 91) u127 127),Z1760,Z1760⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6825 u4 4),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4082,(R Z7564 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5104 u84 84),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R Z5716 u127 127),Z1931,Z1931⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6899 u116 116),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u65 Z431 65),Z4303,Z7823,(R u65 Z431 65)⟩,⟨(R Z1231 u84 84),Z5225,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2079,(R Z5821 u112 112),Z2079,Z2079⟩,⟨(R u57 Z3019 57),Z7040,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z652,(R Z4646 u127 127),Z652,Z652⟩,⟨(R u126 Z1545 126),Z5379,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2282,(R Z6740 u4 4),Z2282,Z2282⟩,⟨Z3454,(R Z7186 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3735,(R Z7421 u116 116),(R u65 Z27 65)⟩,⟨Z888,Z5033,Z888,Z888⟩,⟨Z1797,(R (R Z5552 u107 107) u112 112),Z1797,Z1797⟩,⟨Z2623,(R Z6843 u4 4),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),(R Z4128 u84 84),Z7608,(R u7 Z309 7)⟩,⟨Z1113,(R (R Z5141 u84 84) u112 112),Z1113,Z1113⟩,⟨Z1965,(R Z5753 u107 107),Z1965,Z1965⟩,⟨Z2830,Z6920,Z2830,Z2830⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4344 u91 91) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5274,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5850 u112 112),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3107,Z7070,Z3107,Z3107⟩⟩,⟨⟨Z687,Z4722,Z687,Z687⟩,⟨(R u96 Z1644 96),(R (R Z5402 u112 112) u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2332,(R Z6758 u4 4),Z2332,Z2332⟩,⟨Z3522,Z7219,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R Z7486 u116 116),(R u65 Z64 65)⟩,⟨Z938,(R Z5059 u84 84),Z938,Z938⟩,⟨Z1832,(R Z5662 u127 127),Z1832,Z1832⟩,⟨(R Z2664 u116 116),(R Z6863 u4 4),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4186 u84 84) u127 127),(R Z7695 u116 116),(R u71 Z331 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5164 u84 84) u107 107) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),(R (R Z5773 u112 112) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2907,Z6952,Z2907,Z2907⟩⟩,⟨⟨(R u12 Z549 12),Z4506,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1394,Z5305,Z1394,Z1394⟩,⟨Z2187,(R Z6014 u4 4),Z2187,Z2187⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7093 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4920 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5452 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,(R Z6786 u4 4),Z2401,Z2401⟩,⟨Z3569,(R Z7255 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3862,Z7518,(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,(R (R Z5081 u84 84) u112 112),Z981,Z981⟩,⟨(R Z1869 u116 116),(R (R Z5692 u112 112) u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2681,(R (R Z6883 u4 4) u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u71 Z367 71),Z4260,(R Z7761 u116 116),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),(R Z5190 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2032,(R (R Z5797 u107 107) u112 112),Z2032,Z2032⟩,⟨(R u121 Z2949 121),(R Z6990 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z623,(R Z4588 u127 127),Z623,Z623⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5331 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u12 Z2246 12),(R Z6722 u4 4),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3382,Z7136,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z749 71),(R Z4951 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1740,(R (R Z5476 u91 91) u107 107),Z1740,Z1740⟩,⟨(R u64 Z2462 64),(R (R Z6804 u4 4) u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3633,Z7286,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3707,Z7392,(R u1 Z14 1)⟩,⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R (R Z5507 u91 91) u127 127),Z1764,Z1764⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6831 u4 4),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z269,(R Z4088 u107 107),Z7588,Z269⟩,⟨Z1077,(R Z5113 u84 84),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5722 u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6904,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u12 Z452 12),(R Z4316 u91 91),Z7827,(R u12 Z452 12)⟩,⟨(R u57 Z1248 57),(R Z5251 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,(R Z5827 u127 127),Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z7044,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z663,(R Z4655 u112 112),Z663,Z663⟩,⟨(R Z1574 u32 32),(R (R Z5383 u107 107) u112 112),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6744 u4 4),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3491,(R Z7200 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,Z7440,(R u65 Z31 65)⟩,⟨Z907,(R Z5040 u112 112),Z907,Z907⟩,⟨(R Z1815 u107 107),(R Z5567 u112 112),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2635,(R Z6847 u4 4),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z318 71),(R Z4150 u84 84),(R Z7616 u116 116),(R u71 Z318 71)⟩,⟨Z1118,(R Z5146 u84 84),Z1118,Z1118⟩,⟨Z1971,(R Z5758 u107 107),Z1971,Z1971⟩,⟨(R u117 Z2854 117),Z6929,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z491,(R (R Z4368 u91 91) u127 127),Z491,Z491⟩,⟨Z1328,(R Z5280 u107 107),Z1328,Z1328⟩,⟨Z2164,Z5855,Z2164,Z2164⟩,⟨(R (R Z3123 u116 116) u128 128),Z7078,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z692,(R Z4732 u127 127),Z692,Z692⟩,⟨(R (R u96 Z1655 96) u128 128),Z5415,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2342 u125 125),(R (R Z6762 u4 4) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3531,Z7224,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3818,Z7491,(R u65 Z68 65)⟩,⟨Z943,(R (R Z5064 u84 84) u107 107),Z943,Z943⟩,⟨Z1848,(R Z5671 u127 127),Z1848,Z1848⟩,⟨Z2669,(R (R Z6867 u4 4) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z336 7),Z4211,(R Z7728 u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z5172 u84 84) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z5781,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6961,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z556 12),Z4543,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u12 Z1402 12),(R Z5312 u127 127),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2196,Z6362,Z2196,Z2196⟩,⟨Z3325,Z7103,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4931,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5463 u91 91) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2413,(R (R Z6791 u4 4) u116 116),Z2413,Z2413⟩,⟨Z3575,Z7262,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3875,Z7533,(R Z190 u84 84)⟩,⟨Z992,(R Z5086 u84 84),Z992,Z992⟩,⟨(R Z1894 u53 53),(R Z5697 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2685,Z6887,Z2685,Z2685⟩⟩,⟨⟨Z387,Z4275,Z7767,Z387⟩,⟨(R Z1203 u32 32),Z5194,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2051,(R Z5802 u107 107),Z2051,Z2051⟩,⟨(R u121 Z2955 121),Z7003,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z629,(R (R Z4595 u107 107) u112 112),Z629,Z629⟩,⟨(R Z1495 u125 125),Z5353,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u12 Z2251 12),(R Z6726 u4 4),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3390,Z7148,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z769 12),(R (R Z4959 u91 91) u112 112),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1746,(R (R Z5481 u91 91) u112 112),Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z6809 u4 4),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3645,(R Z7290 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3713,Z7401,(R u65 Z19 65)⟩,⟨(R u65 Z856 65),(R Z5021 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z5525 u112 112),Z1773,Z1773⟩,⟨(R Z2608 u116 116),(R Z6835 u4 4),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z290,(R Z4095 u112 112),Z7592,Z290⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5129 u84 84) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1954,(R Z5736 u112 112),Z1954,Z1954⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6909,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z459,(R Z4331 u91 91),(R Z7844 u116 116),Z459⟩,⟨(R u121 Z1279 121),(R Z5261 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2115 121),(R Z5837 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),Z7054,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4668 u112 112),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5389 u107 107) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6749 u4 4),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3503,Z7205,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3775,(R Z7459 u116 116),Z35⟩,⟨(R Z911 u84 84),Z5045,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1819,Z5574,Z1819,Z1819⟩,⟨Z2656,(R (R Z6854 u4 4) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4162 u84 84) u112 112),Z7626,(R u71 Z322 71)⟩,⟨Z1124,(R Z5151 u84 84),Z1124,Z1124⟩,⟨Z1975,Z5762,Z1975,Z1975⟩,⟨(R u117 Z2863 117),Z6935,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u12 Z500 12),Z4411,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1340,(R Z5291 u127 127),Z1340,Z1340⟩,⟨Z2171,(R Z5862 u127 127),Z2171,Z2171⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7084,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z699,(R Z4909 u84 84),Z699,Z699⟩,⟨Z1659,(R (R Z5424 u91 91) u112 112),Z1659,Z1659⟩,⟨(R Z2347 u125 125),(R Z6772 u4 4),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3547,Z7235,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R Z7499 u116 116),Z87⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5070 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1855,(R Z5678 u107 107),Z1855,Z1855⟩,⟨Z2673,(R (R Z6872 u4 4) u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z343 7),(R Z4228 u112 112),(R Z7739 u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),(R (R (R Z5177 u84 84) u112 112) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z5788 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6969 u116 116),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z565 12),(R Z4556 u107 107),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1409,(R (R Z5318 u91 91) u107 107),Z1409,Z1409⟩,⟨Z2209,(R Z6713 u4 4),Z2209,Z2209⟩,⟨Z3339,Z7113,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z733 71),Z4940,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1723,(R Z5467 u91 91),Z1723,Z1723⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6796 u4 4),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3595,Z7268,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z194,(R Z4051 u84 84),(R Z7544 u116 116),Z194⟩,⟨Z1023,(R (R Z5092 u84 84) u91 91),Z1023,Z1023⟩,⟨(R u117 Z1903 117),Z5705,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2692,Z6891,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z415 65),(R Z4280 u107 107),Z7791,(R u65 Z415 65)⟩,⟨(R Z1207 u32 32),(R Z5201 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2055,(R Z5808 u107 107),Z2055,Z2055⟩,⟨(R u121 Z2962 121),Z7021,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z638,(R Z4610 u107 107),Z638,Z638⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5364 u107 107),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u12 Z2255 12),(R Z6731 u4 4),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3433,Z7159,Z3433,Z3433⟩⟩,⟨⟨(R u96 Z798 96),(R Z4972 u112 112),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1752,(R (R Z5488 u91 91) u112 112),Z1752,Z1752⟩,⟨(R u121 Z2542 121),(R Z6814 u4 4),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,Z7295,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R Z7409 u116 116),(R u65 Z23 65)⟩,⟨Z877,(R Z5026 u107 107),Z877,Z877⟩,⟨Z1790,(R Z5542 u107 107),Z1790,Z1790⟩,⟨Z2613,(R Z6839 u4 4),Z2613,Z2613⟩⟩,⟨⟨Z295,Z4111,Z7596,Z295⟩,⟨Z1105,(R Z5135 u84 84),Z1105,Z1105⟩,⟨Z1959,Z5745,Z1959,Z1959⟩,⟨(R u126 Z2815 126),Z6914,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z483,(R Z4339 u91 91),(R Z7849 u116 116),Z483⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5268 u107 107),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R (R Z5842 u112 112) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7059,Z3071,Z3071⟩⟩,⟨⟨Z682,Z4683,Z682,Z682⟩,⟨(R u96 Z1637 96),(R Z5397 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2323,(R Z6754 u4 4),Z2323,Z2323⟩,⟨Z3509,Z7212,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3782,(R Z7481 u116 116),(R u1 Z43 1)⟩,⟨Z915,(R Z5055 u127 127),Z915,Z915⟩,⟨Z1824,(R Z5656 u112 112),Z1824,Z1824⟩,⟨(R Z2660 u116 116),(R Z6859 u4 4),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4170 u84 84),Z7631,(R u71 Z327 71)⟩,⟨Z1128,(R (R Z5157 u84 84) u107 107),Z1128,Z1128⟩,⟨(R u7 Z1984 7),(R Z5768 u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2884,Z6941,Z2884,Z2884⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4486 u112 112),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1358,Z5298,Z1358,Z1358⟩,⟨Z2180,(R Z5958 u4 4),Z2180,Z2180⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7089,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z704,(R (R Z4914 u84 84) u112 112),Z704,Z704⟩,⟨(R u1 Z1678 1),(R Z5444 u91 91),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2391 126),(R Z6780 u4 4),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3563,Z7244,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7509,(R u7 (R u1 Z101 1) 7)⟩,⟨Z974,(R Z5077 u84 84),Z974,Z974⟩,⟨(R Z1865 u116 116),(R Z5687 u112 112),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2677,(R Z6878 u4 4),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z363 71),(R Z4252 u127 127),Z7747,(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5182 u84 84) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2021 71),(R Z5793 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z6978,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 (R Z572 u4 4) 12),(R Z4563 u112 112),(R u12 (R Z572 u4 4) 12),(R u12 (R Z572 u4 4) 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R Z5324 u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨Z2242,(R Z6717 u4 4),Z2242,Z2242⟩,⟨Z3375,Z7132,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4946,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1734,(R (R Z5472 u91 91) u127 127),Z1734,Z1734⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z6800 u4 4),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3611,Z7278,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4063 u91 91),Z7558,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1051,(R (R Z5096 u84 84) u91 91),Z1051,Z1051⟩,⟨Z1919,(R Z5710 u112 112),Z1919,Z1919⟩,⟨(R u117 Z2757 117),Z6895,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4287 u112 112),(R Z7801 u116 116),(R u65 Z424 65)⟩,⟨(R u96 Z1222 96),(R (R Z5215 u91 91) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2072,(R (R Z5816 u107 107) u127 127),Z2072,Z2072⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7036 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z647,(R (R Z4620 u107 107) u127 127),Z647,Z647⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5373 u107 107),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2259,(R Z6735 u4 4),Z2259,Z2259⟩,⟨Z3446,Z7169,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z817 1),(R Z4995 u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R (R (R Z5493 u91 91) u112 112) u127 127),Z1756,Z1756⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6818 u4 4),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3674,Z7308,Z3674,Z3674⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,Z7337,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5012 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R Z5500 u91 91),Z1761,Z1761⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6827 u4 4) u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z4083,Z7568,Z247⟩,⟨(R u117 Z1067 117),(R (R Z5106 u84 84) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R (R Z5718 u107 107) u112 112),Z1937,Z1937⟩,⟨(R (R u117 Z2767 117) u125 125),Z6900,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z436,Z4306,Z7824,Z436⟩,⟨Z1235,(R Z5228 u112 112),Z1235,Z1235⟩,⟨(R Z2080 u112 112),(R (R Z5822 u112 112) u127 127),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z3020 57),Z7041,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R Z4648 u127 127),Z653,Z653⟩,⟨(R u126 Z1546 126),Z5380,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6741 u4 4),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3456,Z7189,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3737,Z7436,(R u65 Z28 65)⟩,⟨Z895,(R Z5035 u127 127),Z895,Z895⟩,⟨Z1803,(R Z5556 u107 107),Z1803,Z1803⟩,⟨Z2629,(R Z6844 u4 4),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4130 u84 84) u91 91),Z7613,(R u7 Z315 7)⟩,⟨Z1114,(R Z5142 u84 84),Z1114,Z1114⟩,⟨Z1966,(R (R Z5754 u107 107) u112 112),Z1966,Z1966⟩,⟨(R Z2848 u53 53),Z6923,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4350 u91 91),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5851 u112 112) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7071,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z689,(R Z4727 u127 127),Z689,Z689⟩,⟨(R u96 Z1646 96),Z5405,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2334,(R Z6759 u4 4),Z2334,Z2334⟩,⟨Z3524,Z7220,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R Z7488 u116 116),(R u65 Z65 65)⟩,⟨Z940,(R Z5061 u84 84),Z940,Z940⟩,⟨Z1835,(R Z5663 u107 107),Z1835,Z1835⟩,⟨Z2665,(R Z6864 u4 4),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4187 u84 84) u127 127),Z7715,(R u71 Z332 71)⟩,⟨(R u7 Z1139 7),(R (R Z5165 u84 84) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5776,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2908,Z6955,Z2908,Z2908⟩⟩,⟨⟨(R u12 Z550 12),(R Z4510 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1396,(R Z5306 u127 127),Z1396,Z1396⟩,⟨Z2188,(R (R Z6022 u4 4) u116 116),Z2188,Z2188⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7097,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4921,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R (R Z5453 u91 91) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,(R Z6788 u4 4),Z2402,Z2402⟩,⟨Z3570,Z7256,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z180,Z3863,(R Z7520 u116 116),Z180⟩,⟨Z983,(R Z5082 u84 84),Z983,Z983⟩,⟨(R Z1870 u116 116),Z5693,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2682,Z6884,Z2682,Z2682⟩⟩,⟨⟨(R u71 Z368 71),Z4266,Z7762,(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),(R (R Z5191 u84 84) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2042,(R (R Z5799 u107 107) u112 112),Z2042,Z2042⟩,⟨(R u121 Z2951 121),Z6998,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z625,(R Z4590 u107 107),Z625,Z625⟩,⟨Z1485,(R Z5333 u112 112),Z1485,Z1485⟩,⟨Z2248,(R Z6723 u4 4),Z2248,Z2248⟩,⟨Z3384,Z7141,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z751 71),(R Z4952 u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1741,(R (R Z5478 u91 91) u107 107),Z1741,Z1741⟩,⟨Z2463,(R Z6805 u4 4),Z2463,Z2463⟩,⟨Z3635,Z7287,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3708,(R Z7393 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z5018,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R Z5508 u91 91) u127 127),Z1765,Z1765⟩,⟨Z2596,(R Z6832 u4 4),Z2596,Z2596⟩⟩,⟨⟨Z270,Z4091,Z7589,Z270⟩,⟨Z1079,(R (R Z5114 u84 84) u127 127),Z1079,Z1079⟩,⟨Z1951,(R (R Z5724 u107 107) u127 127),Z1951,Z1951⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6905,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4322 u91 91),(R Z7828 u116 116),(R u12 Z453 12)⟩,⟨(R u121 Z1268 121),(R Z5257 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R Z5831 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3030 57),Z7046,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4663 u112 112),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1578 u32 32),(R Z5384 u107 107),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6745 u4 4),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3498,Z7202,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7442 u116 116),(R u65 Z32 65)⟩,⟨Z908,(R (R Z5041 u112 112) u127 127),Z908,Z908⟩,⟨(R Z1816 u107 107),(R Z5569 u112 112),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,(R Z6849 u4 4),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),(R Z4152 u84 84),Z7623,(R u71 Z319 71)⟩,⟨Z1119,(R (R Z5147 u84 84) u127 127),Z1119,Z1119⟩,⟨Z1972,(R Z5759 u107 107),Z1972,Z1972⟩,⟨(R u117 Z2855 117),Z6932,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z492 u76 76),Z4384,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1336,(R Z5282 u107 107),Z1336,Z1336⟩,⟨Z2166,(R Z5856 u127 127),Z2166,Z2166⟩,⟨(R u126 Z3207 126),(R Z7080 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,(R Z4904 u84 84),Z693,Z693⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5416 u127 127),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2344 u125 125),(R Z6764 u4 4),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3533,(R Z7225 u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,Z7492,(R u65 Z69 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5066 u84 84) u112 112),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1849,(R Z5672 u107 107),Z1849,Z1849⟩,⟨Z2670,(R Z6868 u4 4),Z2670,Z2670⟩⟩,⟨⟨(R u7 Z337 7),Z4216,Z7729,(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z5173 u84 84) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z5782 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6964,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z558 12),Z4547,(R u12 Z558 12),(R u12 Z558 12)⟩,⟨Z1403,(R Z5313 u91 91),Z1403,Z1403⟩,⟨Z2198,Z6550,Z2198,Z2198⟩,⟨Z3326,(R Z7105 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),(R Z4936 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5464 u91 91) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2423,(R Z6793 u4 4),Z2423,Z2423⟩,⟨Z3579,(R Z7263 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3881,Z7535,(R (R Z191 u76 76) u84 84)⟩,⟨(R Z994 u4 4),(R (R Z5087 u84 84) u127 127),(R Z994 u4 4),(R Z994 u4 4)⟩,⟨(R Z1897 u53 53),Z5699,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2686,Z6888,Z2686,Z2686⟩⟩,⟨⟨(R u1 Z389 1),Z4276,(R Z7768 u116 116),(R u1 Z389 1)⟩,⟨(R Z1204 u32 32),Z5196,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2052,(R Z5804 u107 107),Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z7016,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z631,(R (R Z4596 u107 107) u112 112),Z631,Z631⟩,⟨(R Z1496 u125 125),(R Z5356 u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u12 Z2252 12),(R Z6727 u4 4),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3425,Z7154,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z4965 u91 91) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1749,(R Z5482 u91 91),Z1749,Z1749⟩,⟨(R u121 Z2535 121),(R Z6810 u4 4),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3647,(R Z7292 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7404,(R u65 Z20 65)⟩,⟨Z859,(R (R Z5022 u107 107) u112 112),Z859,Z859⟩,⟨Z1787,(R Z5535 u112 112),Z1787,Z1787⟩,⟨(R Z2610 u116 116),(R Z6836 u4 4),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z291,(R Z4096 u112 112),Z7593,Z291⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5131 u84 84) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1955,(R (R Z5737 u112 112) u127 127),Z1955,Z1955⟩,⟨(R u126 Z2809 126),Z6911,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z472,(R Z4332 u91 91),Z7845,Z472⟩,⟨(R u121 Z1280 121),Z5262,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2117 121),(R Z5838 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3034 57),Z7055,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4670 u112 112) u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u96 Z1633 96),(R Z5390 u112 112),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6750 u4 4),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3505,Z7207,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,Z7475,(R u1 Z40 1)⟩,⟨(R Z912 u84 84),(R Z5046 u127 127),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1820,Z5575,Z1820,Z1820⟩,⟨Z2657,(R Z6856 u4 4),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4163 u84 84) u112 112),Z7627,(R u71 Z324 71)⟩,⟨Z1125,(R Z5154 u84 84),Z1125,Z1125⟩,⟨Z1976,Z5765,Z1976,Z1976⟩,⟨(R u117 Z2864 117),Z6937,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u12 Z503 12),Z4416,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1346,(R Z5292 u112 112),Z1346,Z1346⟩,⟨Z2173,Z5866,Z2173,Z2173⟩,⟨(R u64 Z3220 64),Z7085,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z701,(R Z4911 u84 84),Z701,Z701⟩,⟨(R u1 Z1663 1),(R Z5428 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2380 126),(R Z6774 u4 4),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3548,Z7240,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z88,Z3830,Z7503,Z88⟩,⟨(R Z969 u91 91),(R Z5071 u84 84),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1857,(R (R Z5679 u107 107) u127 127),Z1857,Z1857⟩,⟨Z2674,(R Z6874 u4 4),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z344 7),Z4230,Z7740,(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R Z5178 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R (R Z5789 u107 107) u112 112),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),Z6970,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 (R Z567 u4 4) 12),Z4559,(R u12 (R Z567 u4 4) 12),(R u12 (R Z567 u4 4) 12)⟩,⟨(R u12 Z1410 12),(R (R Z5320 u91 91) u112 112),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2212,(R Z6714 u4 4),Z2212,Z2212⟩,⟨Z3341,Z7124,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z736 71),Z4942,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1724,(R Z5468 u91 91),Z1724,Z1724⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z6797 u4 4),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3596,Z7274,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4058,Z7548,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R (R Z5093 u84 84) u91 91) u107 107),Z1044,Z1044⟩,⟨(R u117 Z1905 117),(R Z5706 u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z6892,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4283,(R Z7792 u116 116),(R u65 Z418 65)⟩,⟨(R u96 Z1210 96),(R Z5207 u127 127),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2059,(R (R Z5810 u107 107) u127 127),Z2059,Z2059⟩,⟨(R u121 Z2963 121),(R Z7025 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z641,(R Z4614 u107 107),Z641,Z641⟩,⟨(R u126 Z1533 126),(R Z5366 u112 112),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2256,(R Z6732 u4 4),Z2256,Z2256⟩,⟨Z3437,Z7163,Z3437,Z3437⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z4977,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1753,(R (R Z5489 u91 91) u112 112),Z1753,Z1753⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6815 u4 4),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3663,Z7298,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3722,Z7412,(R u65 Z24 65)⟩,⟨Z879,(R Z5027 u107 107),Z879,Z879⟩,⟨Z1791,(R Z5544 u112 112),Z1791,Z1791⟩,⟨Z2617,(R Z6840 u4 4),Z2617,Z2617⟩⟩,⟨⟨Z296,(R Z4119 u127 127),Z7601,Z296⟩,⟨Z1106,(R Z5136 u84 84),Z1106,Z1106⟩,⟨Z1961,(R Z5746 u127 127),Z1961,Z1961⟩,⟨(R u126 Z2816 126),(R Z6915 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z484,(R Z4340 u91 91),(R Z7851 u116 116),Z484⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5270 u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2131 u107 107),(R Z5844 u112 112),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u64 Z3089 64),Z7064,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z683,Z4698,Z683,Z683⟩,⟨(R u96 Z1638 96),(R Z5398 u112 112),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2325,(R Z6755 u4 4),Z2325,Z2325⟩,⟨Z3512,(R Z7213 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,Z7482,(R u1 Z45 1)⟩,⟨(R Z916 u84 84),(R Z5056 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1826,Z5657,Z1826,Z1826⟩,⟨(R Z2661 u116 116),(R Z6860 u4 4),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4177 u84 84),Z7639,(R u71 Z328 71)⟩,⟨Z1129,(R (R (R Z5158 u84 84) u107 107) u112 112),Z1129,Z1129⟩,⟨(R u7 Z1986 7),(R Z5769 u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2885,Z6942,Z2885,Z2885⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4487 u112 112),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1363,Z5300,Z1363,Z1363⟩,⟨Z2183,(R Z5962 u4 4),Z2183,Z2183⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7090,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z705,(R Z4915 u84 84),Z705,Z705⟩,⟨(R u65 Z1689 65),(R (R Z5445 u91 91) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2393 126),(R Z6782 u4 4),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3564,Z7245,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3854,(R Z7510 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,(R Z5078 u84 84),Z975,Z975⟩,⟨Z1866,(R Z5688 u112 112),Z1866,Z1866⟩,⟨Z2678,(R (R Z6879 u4 4) u116 116),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z364 71),(R Z4254 u91 91),Z7751,(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R Z5184 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2022 71),(R Z5794 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),Z6979,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4564 u112 112),Z599,Z599⟩,⟨Z1447,(R Z5325 u91 91),Z1447,Z1447⟩,⟨Z2243,(R Z6718 u4 4),Z2243,Z2243⟩,⟨Z3376,Z7133,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z4947,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1735,(R (R Z5473 u91 91) u107 107),Z1735,Z1735⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6801 u4 4),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3613,Z7279,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4064 u91 91),(R Z7559 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5097 u84 84) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,Z5712,Z1924,Z1924⟩,⟨(R u117 Z2758 117),Z6896,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4288 u112 112),Z7808,(R u65 Z427 65)⟩,⟨(R u96 Z1223 96),(R Z5216 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2075,(R Z5817 u112 112),Z2075,Z2075⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7037,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z649,(R Z4623 u112 112),Z649,Z649⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5375 u112 112),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u12 Z2260 12),(R Z6737 u4 4),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3447,(R Z7170 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),Z4997,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5494 u91 91),Z1757,Z1757⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6819 u4 4),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3675,Z7309,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3694,Z7359,(R u1 Z12 1)⟩,⟨(R u65 Z845 65),Z5013,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R (R Z5502 u91 91) u127 127),Z1762,Z1762⟩,⟨(R Z2584 u58 58),(R Z6829 u4 4),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z267,Z4084,Z7578,Z267⟩,⟨Z1070,(R (R Z5108 u84 84) u112 112),Z1070,Z1070⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5719 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6901,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z440,(R Z4310 u127 127),(R Z7825 u116 116),Z440⟩,⟨(R u57 Z1239 57),Z5229,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u112 112),Z5825,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3021 57),Z7042,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z654,(R Z4651 u112 112),Z654,Z654⟩,⟨Z1553,(R Z5381 u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6742 u4 4),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3458,Z7195,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3739,Z7437,(R u65 Z29 65)⟩,⟨Z897,(R Z5037 u112 112),Z897,Z897⟩,⟨(R Z1813 u107 107),(R Z5557 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2632,(R Z6845 u4 4),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4131 u84 84) u91 91),Z7614,(R u7 Z316 7)⟩,⟨Z1115,(R Z5143 u84 84),Z1115,Z1115⟩,⟨Z1968,(R Z5755 u107 107),Z1968,Z1968⟩,⟨Z2850,Z6926,Z2850,Z2850⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4366 u91 91) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1317,(R Z5276 u127 127),Z1317,Z1317⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5852 u112 112) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7072,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z690,(R Z4730 u127 127),Z690,Z690⟩,⟨(R u96 Z1649 96),Z5406,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2336,(R Z6760 u4 4),Z2336,Z2336⟩,⟨Z3527,Z7222,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,Z7489,(R u65 Z66 65)⟩,⟨Z941,(R Z5062 u84 84),Z941,Z941⟩,⟨Z1845,(R Z5665 u112 112),Z1845,Z1845⟩,⟨Z2667,(R Z6865 u4 4),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4188 u84 84) u127 127),Z7723,(R u71 Z333 71)⟩,⟨(R u7 Z1141 7),(R Z5166 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5777,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2914,(R Z6957 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u12 Z552 12),(R Z4520 u107 107),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R u12 Z1397 12),Z5310,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2191,Z6030,Z2191,Z2191⟩,⟨Z3319,Z7099,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z716 7),Z4927,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R (R Z5457 u91 91) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2404,(R Z6789 u4 4),Z2404,Z2404⟩,⟨Z3572,Z7258,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3866,Z7528,(R (R Z188 u76 76) u84 84)⟩,⟨Z985,(R Z5083 u84 84),Z985,Z985⟩,⟨Z1871,Z5695,Z1871,Z1871⟩,⟨Z2683,Z6885,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z369 71),Z4272,(R Z7764 u116 116),(R u71 Z369 71)⟩,⟨Z1182,(R (R Z5192 u84 84) u127 127),Z1182,Z1182⟩,⟨Z2047,(R (R Z5800 u107 107) u112 112),Z2047,Z2047⟩,⟨(R u121 Z2952 121),(R Z6999 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z626,(R Z4591 u107 107),Z626,Z626⟩,⟨Z1487,Z5338,Z1487,Z1487⟩,⟨(R u12 Z2249 12),(R Z6724 u4 4),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩,⟨⟨Z754,(R Z4956 u91 91),Z754,Z754⟩,⟨Z1743,(R (R Z5479 u91 91) u107 107),Z1743,Z1743⟩,⟨Z2472,(R Z6807 u4 4),Z2472,Z2472⟩,⟨Z3642,(R Z7288 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,Z7398,(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,Z5522,Z1767,Z1767⟩,⟨Z2605,(R Z6833 u4 4),Z2605,Z2605⟩⟩,⟨⟨Z287,Z4092,Z7590,Z287⟩,⟨Z1082,(R Z5127 u84 84),Z1082,Z1082⟩,⟨Z1952,(R Z5725 u112 112),Z1952,Z1952⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6906,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4328 u91 91),(R Z7830 u116 116),(R u12 Z454 12)⟩,⟨(R u121 Z1270 121),Z5258,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),Z5835,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3031 57),Z7049,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4666 u112 112),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u96 Z1581 96),(R Z5385 u107 107),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2295,(R (R Z6746 u4 4) u116 116),Z2295,Z2295⟩,⟨Z3500,Z7203,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,Z7443,(R u65 Z33 65)⟩,⟨Z909,Z5042,Z909,Z909⟩,⟨(R Z1817 u107 107),(R Z5570 u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,(R Z6851 u4 4),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4154 u84 84) u107 107),Z7624,(R u71 Z320 71)⟩,⟨Z1121,(R (R Z5148 u84 84) u107 107),Z1121,Z1121⟩,⟨Z1973,(R (R Z5760 u107 107) u127 127),Z1973,Z1973⟩,⟨Z2857,Z6933,Z2857,Z2857⟩⟩,⟨⟨Z493,(R Z4387 u107 107),Z493,Z493⟩,⟨Z1337,(R (R Z5284 u107 107) u127 127),Z1337,Z1337⟩,⟨Z2167,Z5860,Z2167,Z2167⟩,⟨(R u126 Z3208 126),Z7082,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z695,(R Z4905 u84 84),Z695,Z695⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5417 u127 127),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2345 u125 125),(R Z6769 u4 4),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3545,Z7226,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7495,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z5067 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1851,(R (R Z5673 u107 107) u112 112),Z1851,Z1851⟩,⟨Z2671,(R Z6869 u4 4),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z4224,Z7734,(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R (R Z5175 u84 84) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z5786,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2928 u128 128),Z6965,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4554 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u12 Z1404 12),(R Z5315 u91 91),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2204,Z6554,Z2204,Z2204⟩,⟨Z3328,Z7107,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R Z4937 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R Z5465 u91 91),Z1706,Z1706⟩,⟨Z2425,(R Z6794 u4 4),Z2425,Z2425⟩,⟨Z3589,Z7266,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3955,Z7542,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z995 u4 4),(R (R Z5088 u84 84) u91 91),(R Z995 u4 4),(R Z995 u4 4)⟩,⟨Z1899,Z5700,Z1899,Z1899⟩,⟨Z2689,Z6889,Z2689,Z2689⟩⟩,⟨⟨(R u1 Z392 1),(R Z4278 u107 107),Z7778,(R u1 Z392 1)⟩,⟨Z1205,Z5198,Z1205,Z1205⟩,⟨Z2053,(R Z5805 u107 107),Z2053,Z2053⟩,⟨(R u121 Z2957 121),Z7018,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z632,(R Z4598 u107 107),Z632,Z632⟩,⟨(R Z1497 u125 125),Z5358,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2253,(R Z6728 u4 4),Z2253,Z2253⟩,⟨Z3427,(R Z7156 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z776 12),Z4969,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1750,(R Z5483 u91 91),Z1750,Z1750⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6811 u4 4),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3649,Z7293,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,Z7407,(R u65 Z21 65)⟩,⟨Z864,(R Z5023 u107 107),Z864,Z864⟩,⟨Z1788,Z5536,Z1788,Z1788⟩,⟨Z2611,(R (R Z6837 u4 4) u116 116),Z2611,Z2611⟩⟩,⟨⟨Z293,Z4100,Z7594,Z293⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5132 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1956,Z5740,Z1956,Z1956⟩,⟨(R u126 Z2812 126),Z6912,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z473,(R (R Z4334 u91 91) u107 107),(R Z7846 u116 116),Z473⟩,⟨(R Z1282 u91 91),Z5266,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2119 121),(R Z5840 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),Z7056,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z679,(R (R Z4671 u112 112) u127 127),Z679,Z679⟩,⟨(R u96 Z1634 96),Z5391,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6751 u4 4),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3506,Z7208,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,Z7476,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),Z5048,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1821,(R Z5585 u127 127),Z1821,Z1821⟩,⟨Z2658,(R Z6857 u4 4),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4164 u84 84) u112 112),(R Z7628 u116 116),(R u71 Z325 71)⟩,⟨Z1126,(R Z5155 u84 84),Z1126,Z1126⟩,⟨Z1977,Z5766,Z1977,Z1977⟩,⟨(R Z2876 u127 127),Z6938,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z519,(R Z4420 u127 127),Z519,Z519⟩,⟨Z1347,(R Z5296 u112 112),Z1347,Z1347⟩,⟨Z2175,(R Z5868 u127 127),Z2175,Z2175⟩,⟨(R u64 Z3221 64),Z7086,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z702,(R (R Z4912 u84 84) u107 107),Z702,Z702⟩,⟨(R u1 Z1666 1),(R Z5429 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2382 126),(R (R Z6777 u4 4) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3550,Z7241,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,Z7506,(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R Z5072 u84 84) u127 127),Z971,Z971⟩,⟨Z1859,(R Z5680 u112 112),Z1859,Z1859⟩,⟨Z2675,(R Z6875 u4 4),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z361 71),Z4232,Z7745,(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),(R Z5180 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2018 71),(R Z5790 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),Z6975,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u12 Z569 12),Z4560,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1414 12),(R Z5321 u91 91),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2213,(R Z6715 u4 4),Z2213,Z2213⟩,⟨Z3372,Z7129,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),(R Z4943 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1726,(R Z5470 u91 91),Z1726,Z1726⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6798 u4 4),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3609,Z7275,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4059,(R Z7550 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5094 u84 84) u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),(R Z5707 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2749 117),Z6893,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4284,Z7798,(R u65 Z421 65)⟩,⟨Z1212,(R Z5212 u91 91),Z1212,Z1212⟩,⟨Z2062,(R Z5814 u107 107),Z2062,Z2062⟩,⟨(R (R u121 Z2964 121) u125 125),Z7026,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z644,(R (R Z4618 u107 107) u127 127),Z644,Z644⟩,⟨(R u126 Z1535 126),Z5371,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u12 Z2257 12),(R Z6733 u4 4),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3439,Z7167,Z3439,Z3439⟩⟩,⟨⟨Z811,(R Z4978 u127 127),Z811,Z811⟩,⟨Z1754,(R (R Z5491 u91 91) u112 112),Z1754,Z1754⟩,⟨(R u121 Z2547 121),(R (R Z6816 u4 4) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3666,Z7303,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3724,Z7413,(R u65 Z25 65)⟩,⟨Z882,(R (R Z5028 u107 107) u127 127),Z882,Z882⟩,⟨Z1792,Z5549,Z1792,Z1792⟩,⟨Z2619,(R Z6841 u4 4),Z2619,Z2619⟩⟩,⟨⟨Z297,(R Z4120 u127 127),Z7602,Z297⟩,⟨Z1107,(R (R Z5137 u84 84) u127 127),Z1107,Z1107⟩,⟨Z1962,Z5750,Z1962,Z1962⟩,⟨(R u126 Z2818 126),Z6918,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z485,(R (R Z4342 u91 91) u112 112),(R Z7852 u116 116),Z485⟩,⟨(R Z1312 u58 58),Z5271,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2151,(R Z5845 u112 112),Z2151,Z2151⟩,⟨Z3091,Z7068,Z3091,Z3091⟩⟩,⟨⟨Z684,(R Z4706 u127 127),Z684,Z684⟩,⟨(R u96 Z1640 96),(R Z5400 u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2326,(R Z6756 u4 4),Z2326,Z2326⟩,⟨Z3515,Z7216,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,Z7483,(R u65 Z62 65)⟩,⟨Z917,(R Z5057 u84 84),Z917,Z917⟩,⟨Z1829,Z5660,Z1829,Z1829⟩,⟨(R Z2662 u116 116),(R (R Z6861 u4 4) u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4179 u84 84),(R Z7641 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R Z5159 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),(R Z5771 u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2888,Z6946,Z2888,Z2888⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4490,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1364,Z5301,Z1364,Z1364⟩,⟨Z2185,(R Z5990 u4 4),Z2185,Z2185⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7091,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4916 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R (R Z5447 u91 91) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),(R Z6783 u4 4),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3566,Z7253,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z7512,(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,(R (R Z5079 u84 84) u107 107),Z977,Z977⟩,⟨(R Z1867 u116 116),(R Z5690 u112 112),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2679,(R Z6880 u4 4),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z365 71),(R Z4255 u91 91),(R Z7752 u116 116),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5185 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2023 71),(R (R Z5795 u107 107) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z6980 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,Z4570,Z609,Z609⟩,⟨Z1461,(R (R Z5326 u91 91) u127 127),Z1461,Z1461⟩,⟨Z2244,(R Z6719 u4 4),Z2244,Z2244⟩,⟨Z3378,Z7134,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z746 71),Z4949,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1736,(R (R (R Z5474 u91 91) u107 107) u112 112),Z1736,Z1736⟩,⟨Z2459,(R Z6802 u4 4),Z2459,Z2459⟩,⟨Z3620,Z7284,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4068,Z7561,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1056 117),(R (R Z5100 u84 84) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1925,Z5714,Z1925,Z1925⟩,⟨(R u117 Z2761 117),Z6897,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4292,(R Z7810 u116 116),(R u65 Z428 65)⟩,⟨Z1224,(R Z5220 u91 91),Z1224,Z1224⟩,⟨(R Z2077 u112 112),(R Z5818 u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7038,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z650,(R Z4624 u112 112),Z650,Z650⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5376,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u12 Z2261 12),(R Z6738 u4 4),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3449,Z7174,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z825 1),Z5000,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R Z5496 u91 91),Z1758,Z1758⟩,⟨Z2560,(R Z6822 u4 4),Z2560,Z2560⟩,⟨Z3677,Z7314,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3696,Z7367,(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,(R Z5506 u91 91),Z1763,Z1763⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6830 u4 4),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z268,(R Z4087 u107 107),(R Z7586 u116 116),Z268⟩,⟨Z1076,(R Z5109 u84 84),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5720 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6903,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u12 Z443 12),(R Z4315 u91 91),Z7826,(R u12 Z443 12)⟩,⟨(R u57 Z1242 57),Z5233,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2082 u112 112),Z5826,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3022 57),Z7043,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R Z4654 u112 112),Z657,Z657⟩,⟨Z1566,(R Z5382 u107 107),Z1566,Z1566⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6743 u4 4),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3489,Z7198,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3741,Z7439,(R u65 Z30 65)⟩,⟨Z899,(R Z5039 u112 112),Z899,Z899⟩,⟨Z1814,(R Z5566 u112 112),Z1814,Z1814⟩,⟨Z2634,(R (R Z6846 u4 4) u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),Z7615,(R u7 Z317 7)⟩,⟨Z1116,(R Z5145 u84 84),Z1116,Z1116⟩,⟨Z1969,(R Z5756 u107 107),Z1969,Z1969⟩,⟨(R u117 Z2852 117),Z6928,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4367 u91 91) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1326,(R Z5279 u107 107),Z1326,Z1326⟩,⟨Z2163,Z5854,Z2163,Z2163⟩,⟨(R Z3120 u128 128),Z7073,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z691,(R Z4731 u127 127),Z691,Z691⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5407 u127 127),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2339,(R Z6761 u4 4),Z2339,Z2339⟩,⟨Z3530,Z7223,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,Z7490,(R u65 Z67 65)⟩,⟨Z942,(R Z5063 u84 84),Z942,Z942⟩,⟨Z1846,Z5670,Z1846,Z1846⟩,⟨Z2668,(R Z6866 u4 4),Z2668,Z2668⟩⟩,⟨⟨Z334,Z4192,Z7727,Z334⟩,⟨(R u7 Z1143 7),(R (R Z5171 u84 84) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),(R Z5778 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2920,Z6959,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z553 12),Z4531,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1398,(R Z5311 u127 127),Z1398,Z1398⟩,⟨Z2194,Z6310,Z2194,Z2194⟩,⟨Z3321,Z7102,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z719 7),(R Z4928 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5461 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2407,(R Z6790 u4 4),Z2407,Z2407⟩,⟨Z3574,Z7261,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3868,(R Z7529 u116 116),(R Z189 u76 76)⟩,⟨Z988,(R Z5085 u84 84),Z988,Z988⟩,⟨Z1893,Z5696,Z1893,Z1893⟩,⟨Z2684,Z6886,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z370 71),Z4274,(R Z7766 u116 116),(R u71 Z370 71)⟩,⟨Z1195,(R Z5193 u91 91),Z1195,Z1195⟩,⟨Z2048,(R (R (R Z5801 u107 107) u112 112) u127 127),Z2048,Z2048⟩,⟨(R u121 Z2953 121),Z7000,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z628,(R (R Z4594 u107 107) u112 112),Z628,Z628⟩,⟨Z1490,(R Z5339 u127 127),Z1490,Z1490⟩,⟨Z2250,(R Z6725 u4 4),Z2250,Z2250⟩,⟨Z3388,Z7147,Z3388,Z3388⟩⟩,⟨⟨Z758,(R (R Z4957 u91 91) u107 107),Z758,Z758⟩,⟨Z1744,(R (R (R Z5480 u91 91) u107 107) u127 127),Z1744,Z1744⟩,⟨Z2507,(R Z6808 u4 4),Z2507,Z2507⟩,⟨Z3644,Z7289,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3712,Z7400,(R u1 Z18 1)⟩,⟨(R u65 Z854 65),(R Z5020 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z5523 u107 107),Z1771,Z1771⟩,⟨(R Z2607 u116 116),(R Z6834 u4 4),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z289,(R Z4094 u112 112),Z7591,Z289⟩,⟨Z1088,(R Z5128 u84 84),Z1088,Z1088⟩,⟨Z1953,(R Z5733 u112 112),Z1953,Z1953⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6907,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4330 u91 91),Z7831,(R u12 Z456 12)⟩,⟨(R u121 Z1271 121),(R Z5259 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z5836 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R Z7051 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4667 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u96 Z1582 96),(R Z5387 u107 107),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2310,(R Z6748 u4 4),Z2310,Z2310⟩,⟨Z3501,Z7204,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R Z7451 u116 116),(R u65 Z34 65)⟩,⟨Z910,Z5044,Z910,Z910⟩,⟨Z1818,(R (R Z5571 u112 112) u127 127),Z1818,Z1818⟩,⟨Z2655,(R Z6852 u4 4),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),(R Z4160 u84 84),(R Z7625 u116 116),(R u71 Z321 71)⟩,⟨Z1123,(R (R Z5150 u84 84) u112 112),Z1123,Z1123⟩,⟨Z1974,(R Z5761 u112 112),Z1974,Z1974⟩,⟨Z2858,Z6934,Z2858,Z2858⟩⟩,⟨⟨(R u12 Z499 12),(R Z4396 u112 112),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1339,(R Z5285 u112 112),Z1339,Z1339⟩,⟨Z2169,(R Z5861 u127 127),Z2169,Z2169⟩,⟨(R u126 Z3209 126),Z7083,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z696,(R (R Z4906 u84 84) u91 91),Z696,Z696⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5421 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2346 u125 125),(R Z6771 u4 4),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3546,Z7227,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,Z7497,(R u65 Z71 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5068 u84 84),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1853,(R Z5677 u107 107),Z1853,Z1853⟩,⟨Z2672,(R Z6870 u4 4),Z2672,Z2672⟩⟩,⟨⟨(R u7 Z342 7),(R Z4227 u112 112),Z7738,(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R (R Z5176 u84 84) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),(R Z5787 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6968,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z562 12),(R Z4555 u107 107),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u12 Z1408 12),(R Z5317 u91 91),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2207,Z6558,Z2207,Z2207⟩,⟨Z3337,Z7108,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),Z4938,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5466 u91 91) u112 112),Z1712,Z1712⟩,⟨Z2426,(R Z6795 u4 4),Z2426,Z2426⟩,⟨Z3593,Z7267,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4049 u84 84),Z7543,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z996 u4 4),(R (R Z5091 u84 84) u91 91),(R Z996 u4 4),(R Z996 u4 4)⟩,⟨(R u117 Z1900 117),(R Z5701 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2690,Z6890,Z2690,Z2690⟩⟩,⟨⟨(R u1 Z398 1),(R Z4279 u107 107),Z7779,(R u1 Z398 1)⟩,⟨(R Z1206 u32 32),(R Z5199 u107 107),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2054,(R (R Z5806 u107 107) u127 127),Z2054,Z2054⟩,⟨(R u121 Z2961 121),(R Z7020 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z635,(R Z4602 u107 107),Z635,Z635⟩,⟨(R Z1498 u125 125),(R Z5362 u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2254,(R (R Z6729 u4 4) u116 116),Z2254,Z2254⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩,⟨⟨(R u96 Z787 96),(R Z4970 u107 107),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1751,(R (R Z5487 u91 91) u127 127),Z1751,Z1751⟩,⟨(R u121 Z2541 121),(R Z6813 u4 4),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3651,Z7294,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7408,(R u65 Z22 65)⟩,⟨Z875,(R Z5024 u107 107),Z875,Z875⟩,⟨Z1789,Z5540,Z1789,Z1789⟩,⟨(R Z2612 u116 116),(R Z6838 u4 4),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z294,Z4102,(R Z7595 u116 116),Z294⟩,⟨Z1103,(R Z5133 u84 84),Z1103,Z1103⟩,⟨Z1957,Z5741,Z1957,Z1957⟩,⟨(R u126 Z2813 126),Z6913,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z476,(R (R Z4335 u91 91) u107 107),(R Z7848 u116 116),Z476⟩,⟨Z1288,(R Z5267 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5841 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7058,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z680,(R (R Z4672 u112 112) u127 127),Z680,Z680⟩,⟨(R u96 Z1635 96),(R Z5396 u127 127),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6753 u4 4),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3508,Z7211,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,Z7480,(R u1 Z42 1)⟩,⟨(R Z914 u84 84),Z5054,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1823,(R Z5586 u127 127),Z1823,Z1823⟩,⟨Z2659,(R Z6858 u4 4),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),(R Z4166 u84 84),(R Z7630 u116 116),(R u71 Z326 71)⟩,⟨Z1127,(R (R Z5156 u84 84) u127 127),Z1127,Z1127⟩,⟨(R u7 Z1981 7),(R Z5767 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2878,Z6940,Z2878,Z2878⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z4478 u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1349,(R (R Z5297 u112 112) u127 127),Z1349,Z1349⟩,⟨Z2177,(R Z5872 u127 127),Z2177,Z2177⟩,⟨Z3231,Z7088,Z3231,Z3231⟩⟩,⟨⟨Z703,(R Z4913 u84 84),Z703,Z703⟩,⟨(R u1 Z1672 1),(R (R Z5430 u91 91) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2384 126),(R Z6779 u4 4),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3551,Z7243,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,Z7508,(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,(R (R Z5073 u84 84) u91 91),Z972,Z972⟩,⟨Z1862,(R Z5686 u127 127),Z1862,Z1862⟩,⟨Z2676,(R (R Z6876 u4 4) u116 116),Z2676,Z2676⟩⟩,⟨⟨(R u71 Z362 71),Z4243,(R Z7746 u116 116),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),(R Z5181 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2019 71),(R Z5791 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),Z6976,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 (R Z570 u4 4) 12),(R Z4562 u112 112),(R u12 (R Z570 u4 4) 12),(R u12 (R Z570 u4 4) 12)⟩,⟨(R u96 Z1433 96),(R Z5322 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2214,(R Z6716 u4 4),Z2214,Z2214⟩,⟨Z3373,Z7130,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R Z4945 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R Z5471 u91 91),Z1729,Z1729⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6799 u4 4),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3610,(R Z7276 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4060,Z7556,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u53 53),(R (R (R Z5095 u84 84) u91 91) u112 112),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u117 Z1914 117),Z5709,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2755 117),Z6894,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4286 u112 112),Z7799,(R u65 Z422 65)⟩,⟨(R u96 Z1217 96),(R (R Z5213 u91 91) u107 107),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2068,(R (R Z5815 u107 107) u127 127),Z2068,Z2068⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7032 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z646,(R (R Z4619 u107 107) u127 127),Z646,Z646⟩,⟨(R u126 Z1536 126),(R Z5372 u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u12 Z2258 12),(R Z6734 u4 4),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3443,(R Z7168 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4992,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5492 u91 91) u112 112),Z1755,Z1755⟩,⟨(R u121 Z2548 121),(R Z6817 u4 4),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,Z7304,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3733,Z7419,(R u65 Z26 65)⟩,⟨Z887,(R Z5029 u112 112),Z887,Z887⟩,⟨Z1794,(R Z5550 u127 127),Z1794,Z1794⟩,⟨Z2620,(R Z6842 u4 4),Z2620,Z2620⟩⟩,⟨⟨Z298,(R Z4126 u84 84),(R Z7603 u116 116),Z298⟩,⟨Z1108,(R Z5138 u84 84),Z1108,Z1108⟩,⟨Z1963,(R Z5752 u127 127),Z1963,Z1963⟩,⟨Z2825,Z6919,Z2825,Z2825⟩⟩,⟨⟨Z486,(R (R Z4343 u91 91) u112 112),Z486,Z486⟩,⟨(R (R Z1313 u30 30) u58 58),Z5272,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5846 u112 112) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3095 u58 58),Z7069,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z685,(R Z4707 u127 127),Z685,Z685⟩,⟨(R u96 Z1643 96),(R Z5401 u112 112),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2330,(R Z6757 u4 4),Z2330,Z2330⟩,⟨Z3519,Z7217,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R Z7484 u116 116),(R u65 Z63 65)⟩,⟨Z926,(R (R Z5058 u84 84) u91 91),Z926,Z926⟩,⟨Z1830,Z5661,Z1830,Z1830⟩,⟨(R Z2663 u116 116),(R Z6862 u4 4),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4182 u84 84),(R Z7683 u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1135 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),(R Z5772 u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2897,Z6949,Z2897,Z2897⟩⟩,⟨⟨(R u12 Z547 12),Z4494,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1365,(R Z5302 u127 127),Z1365,Z1365⟩,⟨Z2186,(R Z6002 u4 4),Z2186,Z2186⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7092,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4919 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5451 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2396 u112 112),(R Z6785 u4 4),(R Z2396 u112 112),(R Z2396 u112 112)⟩,⟨Z3568,Z7254,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3861,Z7515,(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,(R Z5080 u84 84),Z979,Z979⟩,⟨(R Z1868 u116 116),(R Z5691 u112 112),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2680,(R (R Z6881 u4 4) u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z366 71),(R Z4256 u91 91),Z7753,(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),(R (R Z5186 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2030,(R (R Z5796 u107 107) u112 112),Z2030,Z2030⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6988,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z620,(R Z4586 u127 127),Z620,Z620⟩,⟨(R (R Z1470 u30 30) u61 61),Z5330,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2245,(R Z6720 u4 4),Z2245,Z2245⟩,⟨Z3380,(R Z7135 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z748 71),Z4950,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1738,(R (R Z5475 u91 91) u107 107),Z1738,Z1738⟩,⟨Z2461,(R Z6803 u4 4),Z2461,Z2461⟩,⟨Z3632,(R Z7285 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4080,(R Z7562 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1058 117),(R (R (R Z5101 u84 84) u91 91) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1928,Z5715,Z1928,Z1928⟩,⟨(R u117 Z2764 117),Z6898,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4294,(R Z7813 u116 116),(R u65 Z430 65)⟩,⟨(R u96 Z1228 96),(R (R Z5221 u91 91) u127 127),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2078 u112 112),(R Z5820 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3018,Z7039,Z3018,Z3018⟩⟩,⟨⟨Z651,Z4639,Z651,Z651⟩,⟨(R u126 Z1544 126),Z5377,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u12 Z2262 12),(R Z6739 u4 4),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3451,Z7185,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z827 1),(R Z5001 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1759,(R Z5497 u91 91),Z1759,Z1759⟩,⟨Z2576,(R Z6824 u4 4),Z2576,Z2576⟩,⟨Z3689,Z7322,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33777 ok33777)
