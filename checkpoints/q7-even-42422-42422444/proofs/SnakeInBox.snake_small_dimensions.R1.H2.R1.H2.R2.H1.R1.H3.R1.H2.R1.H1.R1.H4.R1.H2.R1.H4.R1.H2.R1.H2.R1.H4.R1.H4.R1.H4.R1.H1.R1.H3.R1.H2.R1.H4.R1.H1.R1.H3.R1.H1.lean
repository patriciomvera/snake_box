import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s35197 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 7305703376888051138596) (lf 57349)) (node (lf 3422871587) (lf 15033172054) (lf 3422871587) (lf 3422871587)) (node (lf 1144019321196232862) (lf 1116991671688151092) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805189808295) (lf 6125057697579801018376) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9195012228) (lf 1116978478823964700) (lf 828759093828583472) (lf 9195012228)) (node (lf 32438613270563) (lf 1144000075715313692) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933703852103) (lf 1026922976333332538) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798647) (lf 6789077436038792790028) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 139647037456470) (lf 10805715085) (lf 10805715085)) (node (lf 11879702701) (lf 112155286831144) (lf 11879702701) (lf 11879702701)) (node (lf 6107619411) (lf 1144039658134208576) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 6272613642368306118676) (lf 3227927) (lf 3227927))) (node (node (lf 120407060603027) (lf 119858847760436) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653868811560468630) (lf 94562832351276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114603679) (lf 1117018059967332438) (lf 17114603679) (lf 17114603679)) (node (lf 3309887) (lf 7969714100451206758426) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597573) (lf 3187075) (lf 7969876235535350530084) (lf 1597573)) (node (lf 55528894308389) (lf 128658296356966) (lf 55528894308389) (lf 55528894308389)) (node (lf 13356277955) (lf 9150422830154240180278) (lf 13356277955) (lf 13356277955)) (node (lf 130857656139978) (lf 6494019600652427411464) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000833945388945089052676) (lf 810742494416699403) (lf 882806687403638840) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 8486529180390187106332) (lf 1417261) (lf 1417261)) (node (lf 113813212455107) (lf 9371981919621785370682) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114783983) (lf 7231844329804901122060) (lf 17114783983) (lf 17114783983))) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 126450682888232) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311307530437) (lf 1035944469373550664) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277089) (lf 7231952420594004721684) (lf 3277089) (lf 3277089))) (node (node (lf 1279039888305586188) (lf 128655075131446) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 136351858475188) (lf 8412634126500250615852) (lf 136351858475188) (lf 136351858475188)) (node (lf 7181475939) (lf 9372063005305799114848) (lf 7181475939) (lf 7181475939)) (node (lf 3490121) (lf 7969849208440028119066) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 7305739406784581795878) (lf 1409392645)) (node (lf 1368103) (lf 1008892084880736284) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718439) (lf 7969822176946659196936) (lf 17114718439) (lf 17114718439))) (node (node (lf 253963) (lf 102258876825611) (lf 7969885257028256448574) (lf 253963)) (node (lf 11879686309) (lf 1116987273641295912) (lf 11879686309) (lf 11879686309)) (node (lf 42336231399437) (lf 1035940071326974016) (lf 42336231399437) (lf 42336231399437)) (node (lf 3260675) (lf 6789167508031340363788) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 524328) (lf 117108525670547) (lf 117108525670547)) (node (lf 828761849185206420) (lf 1008926169741606952) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106603593) (lf 1117015860944044104) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244331) (lf 6789122477532624715798) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 14630469696) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 819754092523339828) (lf 105015911276715) (lf 105015911276715)) (node (lf 1603336999258325028) (lf 6051198663690790535176) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539285) (lf 7969759139746015428640) (lf 3539285) (lf 3539285)))) (node (node (node (lf 73735) (lf 15033491552) (lf 8781623047872106397734) (lf 73735)) (node (lf 8486322024707295297670) (lf 819740898920677404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47833655337027) (lf 9150639002936354357302) (lf 47833655337027) (lf 47833655337027)) (node (lf 1666396739890462770) (lf 5682263784414951669772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433759) (lf 125353654517824) (lf 1433759) (lf 1433759)) (node (lf 11879702699) (lf 918834384642424872) (lf 11879702699) (lf 11879702699)) (node (lf 7449731147) (lf 128649974693952) (lf 7449731147) (lf 7449731147)) (node (lf 3260685) (lf 891789697402585100) (lf 3260685) (lf 3260685))) (node (node (lf 10256777044238822162438) (lf 112161729380396) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505339063) (lf 7822230229749414133804) (lf 135802505339063) (lf 135802505339063)) (node (lf 16644833497) (lf 9150593979034708475980) (lf 16644833497) (lf 16644833497)) (node (lf 3424565) (lf 828744800177422358) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293661) (lf 17046683720) (lf 53330676293661) (lf 53330676293661)) (node (lf 34638576148527) (lf 1144013269854847028) (lf 34638576148527) (lf 34638576148527)) (node (lf 13208400238163494748198) (lf 7305586267904576503816) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391845) (lf 972865486348484640) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548869) (lf 3359091) (lf 7010591500505180471332) (lf 548869)) (node (lf 12013838499) (lf 123159932829786) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228129) (lf 9150566944242804670516) (lf 35738356228129) (lf 35738356228129)) (node (lf 2040039) (lf 7231862342004387381256) (lf 2040039) (lf 2040039))) (node (node (lf 106507) (lf 100059182333963) (lf 882802289357127728) (lf 106507)) (node (lf 90068884532267570048622602) (lf 1026906483658915868) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535120437257) (lf 7822338323837052616762) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712130743) (lf 6789095450437302304780) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879587985) (lf 1144037459110920203) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 123151745286184) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1117021358502264896) (lf 14295916739) (lf 14295916739)) (node (lf 3162395) (lf 7305631310497920057364) (lf 3162395) (lf 3162395))) (node (node (lf 6862900449933387776138) (lf 128654940913716) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 66524279136309) (lf 1026915279751872556) (lf 66524279136309) (lf 66524279136309)) (node (lf 123159933730974) (lf 1144050653250650198) (lf 123159933730974) (lf 123159933730974)) (node (lf 3178821) (lf 6789149501329412243482) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 1105931) (lf 972867685371740196) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 139653681234026) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 100061330014262) (lf 13624729795) (lf 13624729795)) (node (lf 1071985919098699946) (lf 8781415865796572561416) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 95118293082253) (lf 1116987274916986924) (lf 7969885253729721565240) (lf 95118293082253)) (node (lf 26941055082509) (lf 9372062967922403770396) (lf 26941055082509) (lf 26941055082509)) (node (lf 129206375243971) (lf 116553870278720) (lf 129206375243971) (lf 129206375243971)) (node (lf 140204243271870) (lf 6125057699778824273932) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112869908) (lf 954875276826345512) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 118761551708356) (lf 123151745466440) (lf 118761551708356) (lf 118761551708356)) (node (lf 3309861) (lf 855765298430066708) (lf 3309861) (lf 3309861))) (node (node (lf 86322065875085) (lf 12482838586) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 1026915279752052780) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 5460866824533992112136) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 6125057710773940551712) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630683653) (lf 12482723851) (lf 8781478932684030279718) (lf 4630683653)) (node (lf 30239724199971) (lf 1116978477548240924) (lf 30239724199971) (lf 30239724199971)) (node (lf 125908377182403) (lf 9150539923744552026166) (lf 125908377182403) (lf 125908377182403)) (node (lf 140203773485263) (lf 855758701360300040) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 7969885260326791331908) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 98960878764072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1495239061920055308) (lf 116554004594752) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3449251) (lf 6789194529629104635916) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283269) (lf 704552) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772698647) (lf 1035951066443415592) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 1144039658134208584) (lf 66526426882121) (lf 66526426882121)) (node (lf 3375405) (lf 6789140491931134230550) (lf 3375405) (lf 3375405))) (node (node (lf 10805829783) (lf 15704342592) (lf 10805829783) (lf 10805829783)) (node (lf 855786745484361882) (lf 8412535051706494795828) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15369789605) (lf 7010429355525432049672) (lf 15369789605) (lf 15369789605)) (node (lf 3473751) (lf 7010591498306157215776) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122439) (lf 15301959780) (lf 7969786166841337839658) (lf 1122439)) (node (lf 31339370061863) (lf 7527109337371195686940) (lf 31339370061863) (lf 31339370061863)) (node (lf 98530627489893313900199942) (lf 954865381221597242) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1859795) (lf 6272559594774731063308) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 136347495432203) (lf 1187857) (lf 1187857)) (node (lf 11745452199) (lf 1008906378532012072) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 1035947767908483136) (lf 16040714443) (lf 16040714443)) (node (lf 3211535) (lf 675621313334919188) (lf 3211535) (lf 3211535))) (node (node (lf 86871553228934) (lf 125355869110316) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015642841255) (lf 8486313016404165951532) (lf 105015642841255) (lf 105015642841255)) (node (lf 190221619183690) (lf 9372062994310682837068) (lf 190221619183690) (lf 190221619183690)) (node (lf 3408183) (lf 882787995705966614) (lf 3408183) (lf 3408183))) (node (node (lf 123705863954589) (lf 125358016593996) (lf 123705863954589) (lf 123705863954589)) (node (lf 96111964126363120197550110) (lf 1008905279020531764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577847527) (lf 6272586614173472079880) (lf 16577847527) (lf 16577847527)) (node (lf 3539301) (lf 7010510435711887654948) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3506547) (lf 828752496758816804) (lf 286739)) (node (lf 15235080355) (lf 125359358771296) (lf 15235080355) (lf 15235080355)) (node (lf 4362477601) (lf 9150639001836842729524) (lf 4362477601) (lf 4362477601)) (node (lf 61030076604459) (lf 7969732104954111623176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1155211) (lf 4832165899) (lf 972874282441506864) (lf 1155211)) (node (lf 129205167038635) (lf 954848888681562140) (lf 129205167038635) (lf 129205167038635)) (node (lf 12101460469257547055112) (lf 9371900854828492554298) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1144050661371723958) (lf 7453178237092054122508) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1812111379) (lf 1117019160754192486) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 136347495432232) (lf 12550840499) (lf 12550840499)) (node (lf 981901281160872082) (lf 112155958018120) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293467) (lf 7231862348601457147924) (lf 3293467) (lf 3293467))) (node (node (lf 8043618172539877081226) (lf 12214337590) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35737953542185) (lf 954857684640268332) (lf 35737953542185) (lf 35737953542185)) (node (lf 139652608147614) (lf 9150621008329054142554) (lf 139652608147614) (lf 139652608147614)) (node (lf 3162439) (lf 7305676349792728727578) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597587) (lf 10470121500) (lf 7969759143044550311974) (lf 1597587)) (node (lf 125906229502117) (lf 819740897712603164) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235375299) (lf 1035927976698970166) (lf 15235375299) (lf 15235375299)) (node (lf 13503516619794991923246) (lf 7453277314084833198088) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552966797) (lf 1026919677798285323) (lf 8781560007372927746104) (lf 112711552966797)) (node (lf 1351104630041640972) (lf 94562832187432) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043708269824413548682) (lf 125351037042752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 991329) (lf 7231862344203410636812) (lf 991329) (lf 991329))) (node (node (lf 1220629) (lf 126454307012636) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 1053954470104891432) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 139646433149000) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260711) (lf 891794095449096212) (lf 3260711) (lf 3260711))) (node (node (lf 10805813397) (lf 125356808634426) (lf 10805813397) (lf 10805813397)) (node (lf 1414164371814563866) (lf 9150566939844758159404) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007363) (lf 6272523563778688778248) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 7969732118148251156512) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221568645) (lf 1105992) (lf 7969849215037097885734) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 774704902646890524) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377182341) (lf 1144014369366655030) (lf 125908377182341) (lf 125908377182341)) (node (lf 1958065) (lf 7969876220142187741192) (lf 1958065) (lf 1958065))) (node (node (lf 1433745) (lf 5771886603) (lf 972886377069412422) (lf 1433745)) (node (lf 4228259887) (lf 1008905279020367912) (lf 4228259887) (lf 4228259887)) (node (lf 13758972044) (lf 1035944469373550656) (lf 13758972044) (lf 13758972044)) (node (lf 3211529) (lf 7010591487311040937996) (lf 3211529) (lf 3211529))) (node (node (lf 954862087049461892) (lf 15435874344) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 65425170161703) (lf 1117018059967332392) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 1144042956669141064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3522861) (lf 6789149499130388987926) (lf 3522861) (lf 3522861))) (node (node (lf 12819095707) (lf 14227767368) (lf 12819095707) (lf 12819095707)) (node (lf 1482925) (lf 918833285130879028) (lf 1482925) (lf 1482925)) (node (lf 1892455) (lf 666607517010395144) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 7969822190140798730272) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 16643981323) (lf 828755795293700138) (lf 1122313)) (node (lf 26940786647049) (lf 954848888547180572) (lf 26940786647049) (lf 26940786647049)) (node (lf 113263053914246) (lf 1026922976333267002) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023543) (lf 7231790286609372577804) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 112159514787912) (lf 5435957261) (lf 5435957261)) (node (lf 16040452263) (lf 1144014369366392872) (lf 16040452263) (lf 16040452263)) (node (lf 53331750395977) (lf 1026943867054456896) (lf 53331750395977) (lf 53331750395977)) (node (lf 3326223) (lf 6789095454835348815892) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 139649520484396) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 819749695013699628) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 9150566961834990714964) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277113) (lf 6051252716781923729434) (lf 3277113) (lf 3277113))) (node (node (lf 123156108132508) (lf 119860995244116) (lf 123156108132508) (lf 123156108132508)) (node (lf 105015911309471) (lf 1144013269854912564) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577781927) (lf 6051252706886319079432) (lf 16577781927) (lf 16577781927)) (node (lf 3539303) (lf 7969741127546529169444) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 7305766427282834440228) (lf 1106053)) (node (lf 1351717) (lf 139653010145376) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 7822257256844736544822) (lf 5033730115) (lf 5033730115)) (node (lf 131407411962059) (lf 7305658325498614562824) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 126453166161960) (lf 855785089639366712) (lf 1155085)) (node (lf 8633859947400709554314) (lf 8265123215508996046876) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829979623499) (lf 9150593969139103825978) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130745) (lf 6125039685380314759180) (lf 16712130745) (lf 16712130745))) (node (node (lf 3422740499) (lf 1144050653250650123) (lf 3422740499) (lf 3422740499)) (node (lf 12282388643) (lf 5771952168) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 116554004594760) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3490077) (lf 7305658332095684329492) (lf 3490077) (lf 3490077))) (node (node (lf 15944730714125) (lf 12214517814) (lf 15944730714125) (lf 15944730714125)) (node (lf 11511308769138242404404) (lf 1035922479140896812) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15101272225) (lf 9150612004428334268512) (lf 15101272225) (lf 15101272225)) (node (lf 3293511) (lf 7305739400187512029210) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 11543830572) (lf 7453277330577507614758) (lf 872488965)) (node (lf 1026919682631049378) (lf 918820090991149084) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55530505183301) (lf 1026920777310076982) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943847) (lf 7231952413996934955016) (lf 16040943847) (lf 16040943847))) (node (node (lf 7527046286980976582794) (lf 100059853537287) (lf 7305793463174249873470) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 981879282806915112) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634058124478159274122) (lf 139646433034304) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3187075) (lf 8781388846397831544844) (lf 3187075) (lf 3187075))) (node (node (lf 10182836931262867980292) (lf 11543085096) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12416622757) (lf 119852807929896) (lf 12416622757) (lf 12416622757)) (node (lf 12617969311018801217558) (lf 1117012562409111624) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3457321) (lf 5903651740395191353366) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 589888) (lf 1302559) (lf 1302559)) (node (lf 12819325083) (lf 9371972904725949218860) (lf 12819325083) (lf 12819325083)) (node (lf 8634112179769926238370) (lf 7969624018563054534664) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391829) (lf 747685504442744864) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 1106006) (lf 891803991053746214) (lf 11074183301)) (node (lf 819750800901554310) (lf 810733699129049116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276495052932) (lf 9150611981338590085174) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 974899) (lf 7969903241739952013320) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 123151745286151) (lf 1695883) (lf 1695883)) (node (lf 7449468971) (lf 1144013269854748712) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 119852807929920) (lf 5436465227) (lf 5436465227)) (node (lf 3326217) (lf 828739302619283468) (lf 3326217) (lf 3326217))) (node (node (lf 47830836371475) (lf 98967589650476) (lf 47830836371475) (lf 47830836371475)) (node (lf 101717107957927) (lf 6715425585324827770924) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007636) (lf 1117004865827684428) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309873) (lf 6789194535126662774806) (lf 3309873) (lf 3309873))) (node (node (lf 1564831) (lf 15301640264) (lf 1564831) (lf 1564831)) (node (lf 1564735) (lf 1008905279020466228) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 6124994647185017716744) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539291) (lf 882793493264105504) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79791760605864921497911300) (lf 810733698323546123) (lf 7969903260431649685546) (lf 79791760605864921497911300)) (node (lf 10920724715757726105608) (lf 1026906483658850332) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1035941177349128326) (lf 1144016568389730362) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147447) (lf 7969660049559096819724) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 1117004865827602439) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1053944574500093992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12396644407632502259728) (lf 1144037459110920256) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3277077) (lf 693635711844433940) (lf 3277077) (lf 3277077))) (node (node (lf 50031738707987) (lf 12080185396) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925158) (lf 9150404810258172526636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 9150639019429028773972) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473723) (lf 7010483408616565243930) (lf 3473723) (lf 3473723))) (node (node (lf 1335331) (lf 128657088397396) (lf 1335331) (lf 1335331)) (node (lf 140200551833759) (lf 9150503893848021368884) (lf 140200551833759) (lf 140200551833759)) (node (lf 127008828350631) (lf 7231844327605877866504) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 7453250307880231714852) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 7453277329477995986980) (lf 90117)) (node (lf 6644097059) (lf 15301640278) (lf 6644097059) (lf 6644097059)) (node (lf 1144019320927797406) (lf 1144013269855027252) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9076870067985174806694) (lf 6272631650169745866760) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9664798854) (lf 1144000075715018763) (lf 7969822198936891752496) (lf 9664798854)) (node (lf 58827831877675) (lf 954848888547246108) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535120453641) (lf 1035930175722291258) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986667575) (lf 6051225687487578062860) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 1008926172627337306) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 116553870213160) (lf 11879686289) (lf 11879686289)) (node (lf 5839151171) (lf 1053968763756265536) (lf 5839151171) (lf 5839151171)) (node (lf 3277079) (lf 6789122476433113088020) (lf 3277079) (lf 3277079))) (node (node (lf 120407194820755) (lf 123157382692916) (lf 120407194820755) (lf 120407194820755)) (node (lf 1515577) (lf 918828887084367916) (lf 1515577) (lf 1515577)) (node (lf 17114554575) (lf 1117019159478976598) (lf 17114554575) (lf 17114554575)) (node (lf 3350935) (lf 6789140494130157486106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3219847) (lf 891802891542118436) (lf 1204359)) (node (lf 55528894341157) (lf 136354877866086) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 100060390490166) (lf 13624713411) (lf 13624713411)) (node (lf 130857656139946) (lf 6789167505832317108232) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 81000834017446539126980612) (lf 94562295316491) (lf 7969876246530466807864) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 9150611967044938924060) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 9150639005135377612858) (lf 120410416455883) (lf 120410416455883)) (node (lf 140204310388927) (lf 7305631306099873546252) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161191059) (lf 102265050841116) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 128649974579240) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 1053958868151468104) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326241) (lf 7305739396888977145876) (lf 3326241) (lf 3326241))) (node (node (lf 88521223397525) (lf 136351656640566) (lf 88521223397525) (lf 88521223397525)) (node (lf 136351858475188) (lf 8486421102795223040044) (lf 136351858475188) (lf 136351858475188)) (node (lf 7181492323) (lf 9372063007504822370404) (lf 7181492323) (lf 7181492323)) (node (lf 3162443) (lf 7305793443383040573466) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 12214255627) (lf 7453313359374526644262) (lf 2483134469)) (node (lf 30239724216359) (lf 1026906483658653724) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115943860034904068) (lf 8412634131997808754742) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 17114718415) (lf 8781478916191355863048) (lf 17114718415) (lf 17114718415))) (node (node (lf 385055) (lf 102263910039610) (lf 972881979022901310) (lf 385055)) (node (lf 97318390243469) (lf 1144008871808172072) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 1053954470104891456) (lf 44535388872717) (lf 44535388872717)) (node (lf 3318163) (lf 7010528436916257636364) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 589864) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 1035947767908483112) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 1035953265466703944) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260715) (lf 7305631311597431685142) (lf 3260715) (lf 3260715))) (node (node (lf 4228112411) (lf 15033172032) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 7527091336166825705524) (lf 105015911276699) (lf 105015911276699)) (node (lf 1603336999258325028) (lf 6124985639985762959368) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 6789194540624220913696) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 15033171979) (lf 6789194546121779052586) (lf 188423)) (node (lf 26940786663461) (lf 8264961085922410414108) (lf 26940786663461) (lf 26940786663461)) (node (lf 47834058006599) (lf 9372062982216054931510) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023651) (lf 5903624713299868942348) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 126453166161984) (lf 1695903) (lf 1695903)) (node (lf 11879702695) (lf 954863182198259752) (lf 11879702695) (lf 11879702695)) (node (lf 7449731143) (lf 136347495612480) (lf 7449731143) (lf 7449731143)) (node (lf 3293453) (lf 7969885229540465754124) (lf 3293453) (lf 3293453))) (node (node (lf 10256777044239291965446) (lf 116559775957036) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 810742496698466348) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 8486529206778466173004) (lf 136354476007636) (lf 136354476007636)) (node (lf 3473717) (lf 7969822184643240591382) (lf 3473717) (lf 3473717))) (node (node (lf 10625612834976808796176) (lf 116561923440716) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 69823216705591) (lf 918833285130944564) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911075) (lf 675614716265152520) (lf 16040911075) (lf 16040911075)) (node (lf 3424613) (lf 6272640672762163413028) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 7231952429390097743908) (lf 155659)) (node (lf 15235063971) (lf 125358956118106) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 8412724202890844700724) (lf 35738356162593) (lf 35738356162593)) (node (lf 2040037) (lf 7305649318299359805448) (lf 2040037) (lf 2040037))) (node (node (lf 221195) (lf 102263909990440) (lf 891809488611885104) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1035913683047874588) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166948361) (lf 9150503897146556252218) (lf 48933166948361) (lf 48933166948361)) (node (lf 17114783975) (lf 7010456379322219577356) (lf 17114783975) (lf 17114783975))) (node (node (lf 792721505079361672) (lf 1117018060974129252) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959857203) (lf 125351036977192) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 1144042956669141056) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 720657309608706068) (lf 3195163) (lf 3195163))) (node (node (lf 8043492070650799079562) (lf 136351522422836) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 35737953558569) (lf 1035922479140831276) (lf 35737953558569) (lf 35737953558569)) (node (lf 139653010899102) (lf 9150593986731289870426) (lf 139653010899102) (lf 139653010899102)) (node (lf 3195205) (lf 7305658335394219212826) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335435) (lf 9060024331) (lf 1071946878650286116) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 139654620758136) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14161600707) (lf 981884780365217846) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 6789194527430081380360) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 98960341893131) (lf 8781541992974418231352) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 819749693805658152) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129207314784459) (lf 5771952192) (lf 129207314784459) (lf 129207314784459)) (node (lf 1040505) (lf 6272631652368769122316) (lf 1040505) (lf 1040505))) (node (node (lf 12013756563) (lf 10469687324) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 981896874993221672) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118761551708308) (lf 125351037157448) (lf 118761551708308) (lf 118761551708308)) (node (lf 3162407) (lf 7305793440084505690132) (lf 3162407) (lf 3162407))) (node (node (lf 10537361557) (lf 116560715481146) (lf 10537361557) (lf 10537361557)) (node (lf 34638576050203) (lf 1116987273641639980) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 5682227753418909384712) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 6493992592248802672672) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9463472261) (lf 12483387450) (lf 7231979452087373643814) (lf 9463472261)) (node (lf 56628540203047) (lf 6641602571436743295004) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 9371900852629469298742) (lf 125908377247941) (lf 125908377247941)) (node (lf 140203773485231) (lf 7969849198544423469064) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1187979) (lf 4832362507) (lf 7969903274725300846660) (lf 1187979)) (node (lf 1433647) (lf 954862082686615592) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 981901273039798336) (lf 112713566560397) (lf 112713566560397)) (node (lf 3547567) (lf 7010555458514021908492) (lf 3547567) (lf 3547567))) (node (node (lf 810733704834072708) (lf 14630469672) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307680295) (lf 1117015860944044072) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332425) (lf 1053968763756265544) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440941) (lf 7010501420816051503126) (lf 3440941) (lf 3440941))) (node (node (lf 12819112095) (lf 16643981376) (lf 12819112095) (lf 12819112095)) (node (lf 1532085) (lf 837768491032854580) (lf 1532085) (lf 1532085)) (node (lf 125909316706469) (lf 7231790284410349322248) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 7231952427191074488352) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 15435874315) (lf 7010591503803715354666) (lf 1237127)) (node (lf 26940786663433) (lf 9150422815860589019164) (lf 26940786663433) (lf 26940786663433)) (node (lf 98531217785703672605851654) (lf 102260353269818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859763) (lf 6493920523659648335884) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 136348770959424) (lf 1140957193) (lf 1140957193)) (node (lf 12819226795) (lf 1026920777309929512) (lf 12819226795) (lf 12819226795)) (node (lf 1695943) (lf 1053962166686400576) (lf 1695943) (lf 1695943)) (node (lf 3244303) (lf 6051225691885624573972) (lf 3244303) (lf 3244303))) (node (node (lf 100065692762246) (lf 126455380754476) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015642841239) (lf 9150395803058917769260) (lf 105015642841239) (lf 105015642841239)) (node (lf 190221619183642) (lf 1008922871206690900) (lf 190221619183642) (lf 190221619183642)) (node (lf 3473719) (lf 891795194960723990) (lf 3473719) (lf 3473719))) (node (node (lf 123705863938193) (lf 136353133035596) (lf 123705863938193) (lf 123705863938193)) (node (lf 96114251527134608856825886) (lf 1026919677798449204) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16040911047) (lf 6789095448238279049224) (lf 16040911047) (lf 16040911047)) (node (lf 3359079) (lf 7305658340891777351716) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548883) (lf 3539315) (lf 7969822192339821985828) (lf 548883)) (node (lf 12013887651) (lf 126458870415456) (lf 12013887651) (lf 12013887651)) (node (lf 11806208975238511067168) (lf 9372062981116543303732) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1630363545429098570) (lf 6494001586253917896712) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1269899) (lf 123154362794024) (lf 8781623053369664536624) (lf 1269899)) (node (lf 129205167055019) (lf 8043735265026314502172) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663051) (lf 1116994970223034426) (lf 1663051) (lf 1663051)) (node (lf 2039929) (lf 693631313797922828) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 1117021358502264839) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 139646432968744) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 1008918473160097864) (lf 1744981) (lf 1744981)) (node (lf 3326235) (lf 7305649324896429572116) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 12214403126) (lf 1286173) (lf 1286173)) (node (lf 66524816023605) (lf 981879282807144492) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843297) (lf 9150639022727563657306) (lf 1843297) (lf 1843297)) (node (lf 3211591) (lf 7453250302382673575962) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597603) (lf 1105960) (lf 6789194543922755797030) (lf 1597603)) (node (lf 125905692565637) (lf 837755296490520604) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 1116992771199598646) (lf 1613893) (lf 1613893)) (node (lf 13503584176538449985582) (lf 792708306576998408) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 6346382602072256233604) (lf 1116991671687872523) (lf 972878680488017976) (lf 6346382602072256233604)) (node (lf 1351106279510409228) (lf 918828887084204072) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634004080183119200394) (lf 126450682888256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 991297) (lf 7305649320498383061004) (lf 991297) (lf 991297))) (node (node (lf 29139004465171) (lf 128653330300956) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973740181) (lf 1117004865827602472) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 1026940568519524424) (lf 47834326425623) (lf 47834326425623)) (node (lf 3309863) (lf 7969885233938512265236) (lf 3309863) (lf 3309863))) (node (node (lf 10805813389) (lf 126456320278586) (lf 10805813389) (lf 10805813389)) (node (lf 1414162721943142426) (lf 8412724198492798189612) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 6493884492663606050824) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 6494001599448057430048) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 589835) (lf 7305793449980110340134) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8412490002516081475612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276964839618) (lf 9150566945342316298294) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1949872) (lf 891787498379329544) (lf 1949872) (lf 1949872))) (node (node (lf 1695889) (lf 9328836672) (lf 1071965570347958342) (lf 1695889)) (node (lf 7449485359) (lf 1026919677798285352) (lf 7449485359) (lf 7449485359)) (node (lf 112713499443340) (lf 1053958868151468096) (lf 112713499443340) (lf 112713499443340)) (node (lf 3227913) (lf 7231952416195958210572) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 15704342568) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424633159703) (lf 1144039658134208552) (lf 65424633159703) (lf 65424633159703)) (node (lf 103972048137830297584173128) (lf 1144050653250650184) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3178801) (lf 747680006884605974) (lf 3178801) (lf 3178801))) (node (node (lf 1302683) (lf 704584) (lf 1302683) (lf 1302683)) (node (lf 1482909) (lf 954862082686713908) (lf 1482909) (lf 1482909)) (node (lf 61029808365639) (lf 7969660047360073564168) (lf 61029808365639) (lf 61029808365639)) (node (lf 3440987) (lf 7305766425083811184672) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134926016521) (lf 16644137080) (lf 7969822195638356869162) (lf 40134926016521)) (node (lf 31338833158153) (lf 85767678853148) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035941177349128326) (lf 1035930175722225722) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523817079) (lf 7305577262904345001996) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 125353654517832) (lf 2214731785) (lf 2214731785)) (node (lf 16040583343) (lf 102258876825640) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 1035951066443415616) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178773) (lf 7010456383720266088468) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 100067638165556) (lf 50031738724379) (lf 50031738724379)) (node (lf 135802505322647) (lf 7527091331768779194412) (lf 135802505322647) (lf 135802505322647)) (node (lf 14698569931) (lf 9150593983432754987092) (lf 14698569931) (lf 14698569931)) (node (lf 3359035) (lf 6125039693076896153626) (lf 3359035) (lf 3359035))) (node (node (lf 1008894837821505680) (lf 123159530176596) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 140200551866551) (lf 8043699249423435006004) (lf 140200551866551) (lf 140200551866551)) (node (lf 15503777959) (lf 6125039683181291503624) (lf 15503777959) (lf 15503777959)) (node (lf 3359083) (lf 6789167521225479897124) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7969849213937586257956) (lf 1138821)) (node (lf 29140078338083) (lf 126459138850916) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033746499) (lf 837769592020877366) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962027) (lf 7453232278088559411208) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217674757) (lf 128652189450280) (lf 7969849224932702535736) (lf 42334217674757)) (node (lf 8633913991695816810634) (lf 9150566931048665137180) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99739700883462732043010058) (lf 9150611983537613340730) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16711884985) (lf 6272613637970259607564) (lf 16711884985) (lf 16711884985))) (node (node (lf 5570224147) (lf 10469310492) (lf 5570224147) (lf 5570224147)) (node (lf 12282388627) (lf 119852807815208) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 981901273039798344) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3178785) (lf 747678907372978196) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 123157516910646) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308765289750364200) (lf 1053936877918814252) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 15101264032) (lf 9371972933313251541088) (lf 15101264032) (lf 15101264032)) (node (lf 3342663) (lf 7453313352777456877594) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409359877) (lf 11543085067) (lf 7969786164642314584102) (lf 1409359877)) (node (lf 1026915284114751620) (lf 954848888546983964) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 55531042054213) (lf 1035927976699035702) (lf 55531042054213) (lf 55531042054213)) (node (lf 17114718443) (lf 7305739390291907379208) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046286980775231620) (lf 100059853537291) (lf 882809985938522174) (lf 7527046286980775231620)) (node (lf 11611234469) (lf 1008900880973791272) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 981896874993221696) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 6789149493632830849036) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 12080021544) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416622741) (lf 123151745466408) (lf 12416622741) (lf 12416622741)) (node (lf 12618104419557713788950) (lf 1026943867054456904) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3522857) (lf 6125012669280108625942) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 13690830912) (lf 2214846491) (lf 2214846491)) (node (lf 12550824107) (lf 9150620983040286703660) (lf 12550824107) (lf 12550824107)) (node (lf 1876069) (lf 5534689829625983565832) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 7969741125347505913888) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 1138774) (lf 7969885243834116915238) (lf 13221666949)) (node (lf 1035923583015338118) (lf 810733699665920028) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8412670172895966150788) (lf 9371972910223507357750) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811091) (lf 972852292208951304) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 123151745286155) (lf 1302663) (lf 1302663)) (node (lf 4228243495) (lf 837769590141796392) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 123151745466432) (lf 5436465223) (lf 5436465223)) (node (lf 3178765) (lf 7969822179145682452492) (lf 3178765) (lf 3178765))) (node (node (lf 47832447049751) (lf 100067101294636) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 810742495222071340) (lf 101717107957911) (lf 101717107957911)) (node (lf 15034163412) (lf 8486484170782192386124) (lf 15034163412) (lf 15034163412)) (node (lf 3326257) (lf 792716003158392854) (lf 3326257) (lf 3326257))) (node (node (lf 35736342749213) (lf 15435874376) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244535) (lf 1026919677798383668) (lf 35738356244535) (lf 35738356244535)) (node (lf 65427854647335) (lf 6493929528659879837704) (lf 65427854647335) (lf 65427854647335)) (node (lf 3318163) (lf 7969876233336327274528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152083120300038) (lf 85766202163211) (lf 7010591507102250238000) (lf 9740205152083120300038)) (node (lf 10920724719606218129416) (lf 1035913683047809052) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535120453701) (lf 918836583665827898) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 8781316788803793485836) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 1117004867103031372) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1116994970222805032) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728595) (lf 1035953265466703936) (lf 1728595) (lf 1728595)) (node (lf 3326229) (lf 7969687075554907602964) (lf 3326229) (lf 3326229))) (node (node (lf 85231410240267290920763402) (lf 112162266251316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 837764092986343468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114603739) (lf 9372062998708729348180) (lf 17114603739) (lf 17114603739)) (node (lf 3506491) (lf 7231844337501482516506) (lf 3506491) (lf 3506491))) (node (node (lf 2617548835) (lf 136353669906516) (lf 2617548835) (lf 2617548835)) (node (lf 860289795624386718) (lf 981883680853770292) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 135805726941383) (lf 7305631303900850290696) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539307) (lf 7969759141945038684196) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 792723699739787300) (lf 155653)) (node (lf 11208532131) (lf 15704342614) (lf 11208532131) (lf 11208532131)) (node (lf 9371806279240076607646) (lf 8412697181293080428596) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892581) (lf 6493992579054663139336) (lf 1892581) (lf 1892581))) (node (node (lf 9664798852) (lf 94567328481320) (lf 7969849220534656024624) (lf 9664798852)) (node (lf 90067113590792198824411146) (lf 981870486714122268) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933166964745) (lf 1116994970222919738) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114800375) (lf 6125012663782550487052) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 1117012563684425818) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 5771886632) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151123) (lf 1117019159478976576) (lf 5839151123) (lf 5839151123)) (node (lf 3293463) (lf 7010483405318030360596) (lf 3293463) (lf 3293463))) (node (node (lf 120409073901723) (lf 125356405981236) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558581) (lf 94563771875372) (lf 35737953558581) (lf 35737953558581)) (node (lf 17114554527) (lf 1117021358502264918) (lf 17114554527) (lf 17114554527)) (node (lf 3408193) (lf 7305649328194964455450) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335431) (lf 3416479) (lf 7969885242734605287460) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 139653412798566) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 918834384642506806) (lf 14161584323) (lf 14161584323)) (node (lf 130857655943338) (lf 7305676339897124077576) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000834017453136196747268) (lf 94567328645164) (lf 7453376419664914595896) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 9150620974244193681436) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206509478091) (lf 9372062984415078187066) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114783935) (lf 720652911562194956) (lf 17114783935) (lf 17114783935))) (node (node (lf 10403111059) (lf 10469507100) (lf 10403111059) (lf 10403111059)) (node (lf 31339638579237) (lf 136347495497768) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 1117009263874179144) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195173) (lf 828743700665794580) (lf 3195173) (lf 3195173))) (node (node (lf 88521223397517) (lf 139650191573046) (lf 88521223397517) (lf 88521223397517)) (node (lf 16644513974) (lf 9150503889449974857772) (lf 16644513974) (lf 16644513974)) (node (lf 6913024035) (lf 9150639029324633423974) (lf 6913024035) (lf 6913024035)) (node (lf 3195211) (lf 7453376403172240179226) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 12214951990) (lf 828753596270444582) (lf 4630618117)) (node (lf 56628003282983) (lf 1035913683047612444) (lf 56628003282983) (lf 56628003282983)) (node (lf 117111747289283) (lf 9150503894947532996662) (lf 117111747289283) (lf 117111747289283)) (node (lf 17114718383) (lf 7231979435594699227144) (lf 17114718383) (lf 17114718383))) (node (node (lf 647199) (lf 1053944576715079738) (lf 7453376426261984362564) (lf 647199)) (node (lf 11879686285) (lf 819754091852234792) (lf 11879686285) (lf 11879686285)) (node (lf 1495239061920104516) (lf 1117004865827602496) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3326211) (lf 7453250294686092181516) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670533) (lf 13690830888) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638441930791) (lf 1117012562409111592) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287348809) (lf 1053967664244621384) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309867) (lf 6125057705276382412822) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 15301640256) (lf 4228112407) (lf 4228112407)) (node (lf 105015911211163) (lf 8043600170231632674868) (lf 105015911211163) (lf 105015911211163)) (node (lf 195719848296484) (lf 6493920521460625080328) (lf 195719848296484) (lf 195719848296484)) (node (lf 3408215) (lf 7305703374689027883040) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 15301927012) (lf 7010555475006696325162) (lf 319495)) (node (lf 31338833174565) (lf 9150404801462079504412) (lf 31338833174565) (lf 31338833174565)) (node (lf 56630687899719) (lf 102259413745722) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 6051198665889813790732) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 128649974513675) (lf 1695919) (lf 1695919)) (node (lf 12819243183) (lf 100061329932328) (lf 12819243183) (lf 12819243183)) (node (lf 13893198023) (lf 139646433148992) (lf 13893198023) (lf 13893198023)) (node (lf 3326221) (lf 972854491232206860) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279781031942) (lf 11543429164) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 8043591158634331406380) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 9150621000632472748108) (lf 1794139) (lf 1794139)) (node (lf 3506485) (lf 7969849206241004863510) (lf 3506485) (lf 3506485))) (node (node (lf 10625756950164884652048) (lf 13690912844) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 69823216705583) (lf 954862082686779444) (lf 69823216705583) (lf 69823216705583)) (node (lf 15504007367) (lf 7969669054559328321544) (lf 15504007367) (lf 15504007367)) (node (lf 3457381) (lf 6494001601647080685604) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 7305739405685070168100) (lf 286731)) (node (lf 11476983971) (lf 136354072559706) (lf 11476983971) (lf 11476983971)) (node (lf 4362592289) (lf 9150593965840568942644) (lf 4362592289) (lf 4362592289)) (node (lf 16644882660) (lf 7453223270889304653832) (lf 16644882660) (lf 16644882660))) (node (node (lf 352267) (lf 4295294987) (lf 7969885249331675054128) (lf 352267)) (node (lf 129204361732267) (lf 1116978477548503068) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933703852041) (lf 9371864826031473524794) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114783927) (lf 7231817308207136849932) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 1117018059967332363) (lf 1204243) (lf 1204243)) (node (lf 3959873587) (lf 126450682822696) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1144050653250650176) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 7969714097152671875092) (lf 3244315) (lf 3244315))) (node (node (lf 8043618172539944263818) (lf 139650057355316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 66524816023607) (lf 1116987273641459756) (lf 66524816023607) (lf 66524816023607)) (node (lf 1144037465285836958) (lf 9150612001129799385178) (lf 1144037465285836958) (lf 1144037465285836958)) (node (lf 3227973) (lf 6494019610548032061466) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597579) (lf 9060401163) (lf 6789167522324991524902) (lf 1597579)) (node (lf 125905692565667) (lf 774704900767809564) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235342531) (lf 1008906378532094006) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 7231916385199915925512) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552868493) (lf 98965375156276) (lf 909828285167910968) (lf 112711552868493)) (node (lf 1351106279510458404) (lf 837764092583575592) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314800843) (lf 119852807815232) (lf 129207314800843) (lf 129207314800843)) (node (lf 1040481) (lf 6789140486433576091660) (lf 1040481) (lf 1040481))) (node (node (lf 14161240211) (lf 119857237147676) (lf 14161240211) (lf 14161240211)) (node (lf 1387139475112755220) (lf 1026932871938015272) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 117112082825364) (lf 128649974693960) (lf 117112082825364) (lf 117112082825364)) (node (lf 3211559) (lf 882786896194338836) (lf 3211559) (lf 3211559))) (node (node (lf 10537361549) (lf 12482953274) (lf 10537361549) (lf 10537361549)) (node (lf 1414164371814629418) (lf 1144008871808516140) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 5903588682303826657288) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 6789140497428692369440) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000343173) (lf 1105984) (lf 7305766428382346068006) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 6715389547731715719196) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 1035927976699150390) (lf 117111747289221) (lf 117111747289221)) (node (lf 140203773452463) (lf 7305793433487435923464) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187975) (lf 112159514787904) (lf 972885277557784644) (lf 1187975)) (node (lf 3288719403) (lf 98961818288168) (lf 3288719403) (lf 3288719403)) (node (lf 13758972100) (lf 1008922871206674496) (lf 13758972100) (lf 13758972100)) (node (lf 3383707) (lf 7305703363693911605260) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 15033172008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 30239992635415) (lf 1144037459110920232) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 1117019159478976584) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457325) (lf 7305649325995941199894) (lf 3457325) (lf 3457325))) (node (node (lf 1319071) (lf 17046683712) (lf 1319071) (lf 1319071)) (node (lf 1532077) (lf 9150422829054728552500) (lf 1532077) (lf 1532077)) (node (lf 15369543845) (lf 7305577260705321746440) (lf 15369543845) (lf 15369543845)) (node (lf 3178841) (lf 7305739403486046912544) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1368199) (lf 16643981319) (lf 7305739408983605051434) (lf 1368199)) (node (lf 31338833174537) (lf 85766739329052) (lf 31338833174537) (lf 31338833174537)) (node (lf 98531217821735768226848774) (lf 981886979388473402) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1728691) (lf 6789068428839538032652) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 139646432968715) (lf 2214731789) (lf 2214731789)) (node (lf 16040452267) (lf 1035927976698888232) (lf 16040452267) (lf 16040452267)) (node (lf 16040714439) (lf 1117012562409111616) (lf 16040714439) (lf 16040714439)) (node (lf 3260687) (lf 6125012668180596998164) (lf 3260687) (lf 3260687))) (node (node (lf 100066162565254) (lf 128654404042796) (lf 100066162565254) (lf 100066162565254)) (node (lf 100617327796375) (lf 9371756731943835041836) (lf 100617327796375) (lf 100617327796375)) (node (lf 190221619118106) (lf 1026937269984608340) (lf 190221619118106) (lf 190221619118106)) (node (lf 3522871) (lf 7969885235038023893014) (lf 3522871) (lf 3522871))) (node (node (lf 88521290514576) (lf 139651667968076) (lf 88521290514576) (lf 88521290514576)) (node (lf 96114251522628260181950494) (lf 1035926877187407924) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 16040911015) (lf 7305604282303086018568) (lf 16040911015) (lf 16040911015)) (node (lf 3408231) (lf 7453232293481722200100) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 8781478931584518651940) (lf 548899)) (node (lf 15235113123) (lf 128657893703776) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 837769590544482358) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098538) (lf 6789149491433807593480) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1400971) (lf 123151745089547) (lf 7231979461982978293816) (lf 1400971)) (node (lf 129205167022243) (lf 981870486714236956) (lf 129205167022243) (lf 129205167022243)) (node (lf 50033081294923) (lf 1144016568389910586) (lf 50033081294923) (lf 50033081294923)) (node (lf 1693419988264353848) (lf 7969687071156861091852) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 5570207763) (lf 1117021358502264843) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 112155286896680) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 1117004865827602504) (lf 48933972369429) (lf 48933972369429)) (node (lf 3375389) (lf 738671708118220820) (lf 3375389) (lf 3375389))) (node (node (lf 18143888236565) (lf 112162400469046) (lf 18143888236565) (lf 18143888236565)) (node (lf 66524279119913) (lf 1008900880974020652) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287299617) (lf 9372063002007264231514) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 765696604417376282) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7158066364012550996100) (lf 327691) (lf 7010555472807673069606) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 85766202261532) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336097181763) (lf 1144014369366474806) (lf 42336097181763) (lf 42336097181763)) (node (lf 13503584176538181550126) (lf 7969786148149640167432) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7526974222789667537028) (lf 1116991672963498036) (lf 1071957873766563896) (lf 7526974222789667537028)) (node (lf 97318390292645) (lf 954857684640038952) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478226456714) (lf 128649974579264) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 794689) (lf 7453223273088327909388) (lf 794689) (lf 794689))) (node (node (lf 29139004465157) (lf 136349911810076) (lf 29139004465157) (lf 29139004465157)) (node (lf 12148170917) (lf 1026937269984591912) (lf 12148170917) (lf 12148170917)) (node (lf 65426780905495) (lf 1035947767908483144) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326247) (lf 972858889278717972) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 136351925076026) (lf 10537312397) (lf 10537312397)) (node (lf 12819325107) (lf 8486511174787770613804) (lf 12819325107) (lf 12819325107)) (node (lf 15772442819) (lf 6789032397843495747592) (lf 15772442819) (lf 15772442819)) (node (lf 3342673) (lf 6789149504627947126816) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 1138760) (lf 882796791798988838) (lf 11074117765)) (node (lf 100617059360931) (lf 8486276978811053899804) (lf 100617059360931) (lf 100617059360931)) (node (lf 954875284410613892) (lf 8412724203990356328502) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 974947) (lf 7969885227341442498568) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 119852807749643) (lf 8781623065464292442182) (lf 1302667)) (node (lf 3154468903) (lf 1035926877187244072) (lf 3154468903) (lf 3154468903)) (node (lf 13758922892) (lf 1117009263874179136) (lf 13758922892) (lf 13758922892)) (node (lf 3260681) (lf 7305739392490930634764) (lf 3260681) (lf 3260681))) (node (node (lf 954862087519248516) (lf 16643981352) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 93696104730989123407855654) (lf 1117021358502264872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438565960) (lf 8043735291414593568844) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211569) (lf 7969741119849947774998) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 14630469704) (lf 12819095703) (lf 12819095703)) (node (lf 1417373) (lf 98961818386484) (lf 1417373) (lf 1417373)) (node (lf 61029808365607) (lf 8781316786604770230280) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473755) (lf 7969849211738563002400) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9740061023700435124228) (lf 17046757502) (lf 7453340383171314171946) (lf 9740061023700435124228)) (node (lf 31339370061833) (lf 981870486714056732) (lf 31339370061833) (lf 31339370061833)) (node (lf 126457193447558) (lf 1053944574500143162) (lf 126457193447558) (lf 126457193447558)) (node (lf 8121147495) (lf 7453151215494289850380) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 128652189450312) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 102259413696552) (lf 1450033) (lf 1450033)) (node (lf 12396576851988690042896) (lf 1053965465221333056) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3195157) (lf 7231817312605183361044) (lf 3195157) (lf 3195157))) (node (node (lf 50029859659795) (lf 102266661453876) (lf 50029859659795) (lf 50029859659795)) (node (lf 135801968320663) (lf 8264961094718503436332) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698569883) (lf 9150611997831264501844) (lf 14698569883) (lf 14698569883)) (node (lf 3391803) (lf 6272613645666841002010) (lf 3391803) (lf 3391803))) (node (node (lf 123156108132496) (lf 125358553464916) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200551866543) (lf 8412634130898297126964) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143526599) (lf 6493974564656153624584) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 7010528450110397169700) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 7305793448880598712356) (lf 1204357)) (node (lf 29140078370853) (lf 136354743648356) (lf 29140078370853) (lf 29140078370853)) (node (lf 5570617411) (lf 8412553067204515938358) (lf 5570617411) (lf 5570617411)) (node (lf 131407411765419) (lf 747672310303211528) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 42334217805837) (lf 136347495235595) (lf 7305793459875714990136) (lf 42334217805837)) (node (lf 8633913990596238000266) (lf 8486511165991677591580) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291179273090748661770) (lf 9371972912422530613306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905708208312) (lf 6789122472035066576908) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 123151745351720) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 1008922871206674504) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211553) (lf 792714903646765076) (lf 3211553) (lf 3211553))) (node (node (lf 1279039888305635340) (lf 125356540198966) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 136901614297269) (lf 1116987273641525292) (lf 136901614297269) (lf 136901614297269)) (node (lf 1859683) (lf 9150621011627589025888) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 828746999200677914) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 12080701492) (lf 7010591501604692099110) (lf 2483101701)) (node (lf 1026919682161262724) (lf 85767678656540) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 55531042086981) (lf 1116992771199664182) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040943823) (lf 7453313342881852227592) (lf 16040943823) (lf 16040943823))) (node (node (lf 253969) (lf 1116992772475125814) (lf 7969876249829001691198) (lf 253969)) (node (lf 95119232770189) (lf 1035922479140667432) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388921925) (lf 1008918473160097856) (lf 44535388921925) (lf 44535388921925)) (node (lf 3227907) (lf 7453232280287582666764) (lf 3227907) (lf 3227907))) (node (node (lf 10182981059645083369476) (lf 12214255656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973625493) (lf 126450683002920) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 1035951066443415624) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 7305604289999667413014) (lf 3162411) (lf 3162411))) (node (node (lf 2214846487) (lf 14227767360) (lf 2214846487) (lf 2214846487)) (node (lf 12550824091) (lf 9150638997438796218412) (lf 12550824091) (lf 12550824091)) (node (lf 195719848542276) (lf 5682263782215928414216) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473749) (lf 6789167519026456641568) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 14630838362) (lf 7969903258232626429990) (lf 13221798021)) (node (lf 1035927981061849222) (lf 8412526031313100505116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276964839556) (lf 9150620988537844842550) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 811059) (lf 8781623031379431981064) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 123154631229504) (lf 1433735) (lf 1433735)) (node (lf 7449468967) (lf 100059853537320) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 125351037157440) (lf 7449747535) (lf 7449747535)) (node (lf 3195149) (lf 7969849200743446724620) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 11543248940) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 810742495758942252) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007636) (lf 9150566957436944203852) (lf 136354476007636) (lf 136354476007636)) (node (lf 3375413) (lf 7231952421693516349462) (lf 3375413) (lf 3375413))) (node (node (lf 53328528793629) (lf 15704342600) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823350956091) (lf 1035926877187342388) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219142) (lf 6789077433839769534472) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 891800692518862880) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79174032212100) (lf 85771235622940) (lf 7305739412282139934768) (lf 79174032212100)) (node (lf 1400875) (lf 1053928081825726492) (lf 1400875) (lf 1400875)) (node (lf 48933166964805) (lf 954865381221662778) (lf 48933166964805) (lf 48933166964805)) (node (lf 8523800663) (lf 5682272791614206427148) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 136348502523990) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1144016568389681192) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839167571) (lf 1053967664244621376) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 6051252713483388846100) (lf 3162391) (lf 3162391))) (node (node (lf 85232590831888008332066826) (lf 116560312827956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076626847213796245654) (lf 837764093523214380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101288607) (lf 1117012562409111638) (lf 15101288607) (lf 15101288607)) (node (lf 3522875) (lf 7305631313796454940698) (lf 3522875) (lf 3522875))) (node (node (lf 2885984291) (lf 139652204838996) (lf 2885984291) (lf 2885984291)) (node (lf 1144019321196298414) (lf 1026919677798563892) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 135805726941351) (lf 720650712538939400) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162479) (lf 6789194542823244169252) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7969786163542802956324) (lf 286725)) (node (lf 11476967587) (lf 16643981398) (lf 11476967587) (lf 11476967587)) (node (lf 35738356228145) (lf 8486484157588052852788) (lf 35738356228145) (lf 35738356228145)) (node (lf 16711999717) (lf 6789140484234552836104) (lf 16711999717) (lf 16711999717))) (node (node (lf 1138699) (lf 98959536488459) (lf 7305793455477668479024) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1008892084880998428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 1144016568389795898) (lf 48933703852101) (lf 48933703852101)) (node (lf 16712130791) (lf 6272586616372495335436) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 1117015860944044043) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 119852807749672) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1144040757645852736) (lf 14698586323) (lf 14698586323)) (node (lf 3326231) (lf 7231844334202947633172) (lf 3326231) (lf 3326231))) (node (node (lf 120409073868947) (lf 126455917625396) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339772813353) (lf 1008900880973955116) (lf 31339772813353) (lf 31339772813353)) (node (lf 139653010899150) (lf 1144042956669141078) (lf 139653010899150) (lf 139653010899150)) (node (lf 3547567) (lf 6272640667264605274138) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3383707) (lf 8781541981979301953572) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 136355146301546) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15235326147) (lf 954863182198341686) (lf 15235326147) (lf 15235326147)) (node (lf 129207784521898) (lf 7969759126551875895304) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112709673787525) (lf 1116987273641295883) (lf 891813886658396216) (lf 112709673787525)) (node (lf 24741897609229) (lf 9150638988642703196188) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410282221763) (lf 112155286896704) (lf 120410282221763) (lf 120410282221763)) (node (lf 17114718399) (lf 7969714092754625363980) (lf 17114718399) (lf 17114718399))) (node (node (lf 12013723795) (lf 10469572636) (lf 12013723795) (lf 12013723795)) (node (lf 1387139475112869924) (lf 139646433034280) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 119311307415701) (lf 119852807929928) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227941) (lf 7969822183543728963604) (lf 3227941) (lf 3227941))) (node (node (lf 10805813403) (lf 12482773050) (lf 10805813403) (lf 10805813403)) (node (lf 16644513972) (lf 9150539918246993887276) (lf 16644513972) (lf 16644513972)) (node (lf 15504023779) (lf 9372063010803357253738) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 891797393983979546) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 12483354682) (lf 7969822193439333613606) (lf 2483200005)) (node (lf 56628540153895) (lf 1053928081825529884) (lf 56628540153895) (lf 56628540153895)) (node (lf 125907840311491) (lf 9371864823832450269238) (lf 125907840311491) (lf 125907840311491)) (node (lf 140203773485287) (lf 7305766411889671651336) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647215) (lf 1116994970222805003) (lf 891820483728162884) (lf 647215)) (node (lf 11611185293) (lf 98960341893160) (lf 11611185293) (lf 11611185293)) (node (lf 1495237412451287052) (lf 1144026463994478656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3350935) (lf 7969759128750899150860) (lf 3350935) (lf 3350935))) (node (node (lf 117110136348821) (lf 14227767336) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638441930775) (lf 1026943867054456872) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769431) (lf 1117018059967332424) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326251) (lf 6493992586751244533782) (lf 3326251) (lf 3326251))) (node (node (lf 10805829787) (lf 15435874368) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 8264961099116549947444) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789637) (lf 6789068426640514777096) (lf 15369789637) (lf 15369789637)) (node (lf 3424599) (lf 7969786161343779700768) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 15301640203) (lf 7305703380186586021930) (lf 581639)) (node (lf 22542605918217) (lf 837755296893321244) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687883331) (lf 918836583665762362) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023603) (lf 6124985642184786214924) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 128652189450304) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 981884780365135912) (lf 16040468655) (lf 16040468655)) (node (lf 1695947) (lf 1026940568519524416) (lf 1695947) (lf 1695947)) (node (lf 3162383) (lf 5682272796012252938260) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 119858310889516) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135802102669463) (lf 8264952087519248678956) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 9150639015030982262860) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522869) (lf 7305793441184017317910) (lf 3522869) (lf 3522869))) (node (node (lf 10625756967207516225552) (lf 123158993305676) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823216705567) (lf 981883680853655604) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007335) (lf 5903651732698609958920) (lf 15504007335) (lf 15504007335)) (node (lf 3506533) (lf 6789149506826970382372) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 7453313358275015016484) (lf 548875)) (node (lf 12013854883) (lf 139652607492186) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 9371972909123995729972) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925227) (lf 738665111048454152) (lf 1925227) (lf 1925227))) (node (node (lf 614411) (lf 9060286504) (lf 7969903263730184568880) (lf 614411)) (node (lf 129204227498147) (lf 9150503880653881835548) (lf 129204227498147) (lf 129204227498147)) (node (lf 12101460473106039095364) (lf 9150539925943575281722) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16577781943) (lf 7305604284502109274124) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 128649974513704) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 954875276826345544) (lf 14698569875) (lf 14698569875)) (node (lf 3277083) (lf 6789140490831622602772) (lf 3277083) (lf 3277083))) (node (node (lf 8043618171440365453450) (lf 102266795671606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524279136297) (lf 1144008871808335916) (lf 66524279136297) (lf 66524279136297)) (node (lf 139653010800798) (lf 8634112174264247173210) (lf 139653010800798) (lf 139653010800798)) (node (lf 3342661) (lf 6789167515727921758234) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335443) (lf 10470088732) (lf 7453250308979743342630) (lf 1335443)) (node (lf 125906229436579) (lf 810733698323644444) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161633475) (lf 1026920777310011446) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833839) (lf 7305703361494888349704) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 112710479093893) (lf 98965106786356) (lf 7969903268128231079992) (lf 112710479093893)) (node (lf 1351106279510458380) (lf 94562295316520) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 129207314768067) (lf 123151745351744) (lf 129207314768067) (lf 129207314768067)) (node (lf 1040449) (lf 7010501415318493364236) (lf 1040449) (lf 1040449))) (node (node (lf 7748434236364146507923) (lf 125354795368476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416622771) (lf 1035940071326973992) (lf 12416622771) (lf 12416622771)) (node (lf 118761551593620) (lf 136347495612488) (lf 118761551593620) (lf 118761551593620)) (node (lf 3227943) (lf 7969876226739257507860) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 123157785346106) (lf 88521223348365) (lf 88521223348365)) (node (lf 1414164371814629402) (lf 8486484153190006341676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772475619) (lf 6051162634893771505672) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 7305649331493499338784) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074084997) (lf 524299) (lf 855775194034716710) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 774704902110019612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311429) (lf 1116992771199778870) (lf 125907840311429) (lf 125907840311429)) (node (lf 9372022478413690945710) (lf 882780299124572168) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1302673) (lf 116553870213131) (lf 8781560015069509140550) (lf 1302673)) (node (lf 3288719399) (lf 981883680853491752) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 1026937269984591936) (lf 112713499443340) (lf 112713499443340)) (node (lf 3178761) (lf 7969786150348663422988) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248530) (lf 15301640232) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307581975) (lf 1035953265466703912) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 1117021358502264904) (lf 66526426865737) (lf 66526426865737)) (node (lf 3506477) (lf 6494001593950499291158) (lf 3506477) (lf 3506477))) (node (node (lf 10671579287) (lf 13690830920) (lf 10671579287) (lf 10671579287)) (node (lf 1532061) (lf 98960878862388) (lf 1532061) (lf 1532061)) (node (lf 125909249589412) (lf 7453151213295266594824) (lf 125909249589412) (lf 125909249589412)) (node (lf 3359067) (lf 828750297735561248) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 16644104312) (lf 7453313361573549899818) (lf 1630343)) (node (lf 31339370061861) (lf 918820090991345692) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821735768159698950) (lf 1008908577555349562) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135255098540210) (lf 7010429357724455305228) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473613) (lf 139647305891904) (lf 3288473613) (lf 3288473613)) (node (lf 12819226791) (lf 1116992771199516712) (lf 12819226791) (lf 12819226791)) (node (lf 1958095) (lf 1144034160575987776) (lf 1958095) (lf 1958095)) (node (lf 3293455) (lf 6272586620770541846548) (lf 3293455) (lf 3293455))) (node (node (lf 819742003734659206) (lf 136350985551916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642742935) (lf 819749694476828716) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 1117009263874195540) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178809) (lf 972859988790345750) (lf 3178809) (lf 3178809))) (node (node (lf 1008894837821505680) (lf 14227783764) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015911309487) (lf 1116991671688036404) (lf 105015911309487) (lf 105015911309487)) (node (lf 16577781959) (lf 7969687068957837836296) (lf 16577781959) (lf 16577781959)) (node (lf 3457383) (lf 747687703466000420) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 7231979450987862016036) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 136354475212896) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 837769591081353270) (lf 4765294659) (lf 4765294659)) (node (lf 1630361895557480490) (lf 7231871349203642138632) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1663115) (lf 125351036780555) (lf 7305766438277950718008) (lf 1663115)) (node (lf 6862972516324592599178) (lf 1116978477548617756) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50032947060803) (lf 9150566947541339553850) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130777) (lf 6051252709085342334988) (lf 16712130777) (lf 16712130777))) (node (node (lf 1812127763) (lf 1117021359777448042) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 116553870278696) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1144026463994478664) (lf 48933972254741) (lf 48933972254741)) (node (lf 3440925) (lf 6789149498030877360148) (lf 3440925) (lf 3440925))) (node (node (lf 18143888236557) (lf 116560447045686) (lf 18143888236557) (lf 18143888236557)) (node (lf 66524816023593) (lf 1026915279751938092) (lf 66524816023593) (lf 66524816023593)) (node (lf 6510223393) (lf 8486529217773582450784) (lf 6510223393) (lf 6510223393)) (node (lf 3260743) (lf 8781415875692177211418) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1089541) (lf 1138728) (lf 7305703377987562766374) (lf 1089541)) (node (lf 810742502000967812) (lf 85766739132444) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412161093) (lf 1008906378532159542) (lf 46734412161093) (lf 46734412161093)) (node (lf 110621361574202983892762670) (lf 7010591485112017682440) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7527046280383705464964) (lf 1144013269854748683) (lf 8781623057767711047736) (lf 7527046280383705464964)) (node (lf 11879686315) (lf 94563771711528) (lf 11879686315) (lf 11879686315)) (node (lf 8634058123378647646346) (lf 136347495497792) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3162371) (lf 7969732107153134878732) (lf 3162371) (lf 3162371))) (node (node (lf 46732801187861) (lf 139648446742556) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 1117009263874179112) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 1053962166686400584) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3408169) (lf 1071938082557263892) (lf 3408169) (lf 3408169))) (node (node (lf 720662262378037388) (lf 139650460008506) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819325099) (lf 9150593961442522431532) (lf 12819325099) (lf 12819325099)) (node (lf 15772442787) (lf 7305541231908302716936) (lf 15772442787) (lf 15772442787)) (node (lf 3375445) (lf 7305658338692754096160) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 7969876236634862157862) (lf 13221601413)) (node (lf 127005875298467) (lf 9150359765465805717532) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026932878448541828) (lf 9150593966940080570422) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 974931) (lf 8781541966586139164680) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 119856096297024) (lf 1071975465952673872) (lf 1433739)) (node (lf 4228243499) (lf 1116991671687872552) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 1144030862041055296) (lf 1695823) (lf 1695823)) (node (lf 3293449) (lf 7453313345080875483148) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 17046683688) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 1144050653250650152) (lf 105015777091763) (lf 105015777091763)) (node (lf 136904298930389) (lf 981896874993303628) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244337) (lf 7453250300183650320406) (lf 3244337) (lf 3244337))) (node (node (lf 1302679) (lf 15033172040) (lf 1302679) (lf 1302679)) (node (lf 102266662387868) (lf 981883680853590068) (lf 102266662387868) (lf 102266662387868)) (node (lf 56631493189671) (lf 6051207670890045292552) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490139) (lf 7305793446681575456800) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740205138888510980100) (lf 17046683659) (lf 891806190077001770) (lf 9740205138888510980100)) (node (lf 10920724719606218145828) (lf 1008892084880932892) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 126457663250566) (lf 1116994970222854202) (lf 126457663250566) (lf 126457663250566)) (node (lf 8121147479) (lf 666609716033650700) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 136348770959432) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 981886979388424232) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396644407632502292496) (lf 1117015860944044096) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3227925) (lf 7305604288900155785236) (lf 3227925) (lf 3227925))) (node (node (lf 50031738740763) (lf 12080119860) (lf 50031738740763) (lf 50031738740763)) (node (lf 7010591510958326464662) (lf 8412535047308448284716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698504347) (lf 9150621005030519259220) (lf 14698504347) (lf 14698504347)) (node (lf 3440955) (lf 6789122479731647971354) (lf 3440955) (lf 3440955))) (node (node (lf 123156108116112) (lf 126458065109076) (lf 123156108116112) (lf 123156108116112)) (node (lf 140200551833775) (lf 8486421107193269551156) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143526567) (lf 6789122469836043321352) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 7305676355290286866468) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 882795692287361060) (lf 1335429)) (node (lf 55528357437477) (lf 139653278580836) (lf 55528357437477) (lf 55528357437477)) (node (lf 6644359235) (lf 8486340043499488362550) (lf 6644359235) (lf 6644359235)) (node (lf 129207851638955) (lf 7969741112153366380552) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 80999653353768227677749252) (lf 136348770959400) (lf 7453367412465659838520) (lf 80999653353768227677749252)) (node (lf 8633913991695749628042) (lf 9150593952646429409308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99740291233317385788735498) (lf 9150620990736868098106) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2089087) (lf 7010483400919983849484) (lf 2089087) (lf 2089087))) (node (node (lf 10403094675) (lf 98966515908636) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 125351037042728) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 1026937269984591944) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244321) (lf 7010591491709087449108) (lf 3244321) (lf 3244321))) (node (node (lf 1279038238836817932) (lf 126456051843126) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12416630964) (lf 1144008871808401452) (lf 12416630964) (lf 12416630964)) (node (lf 6913040483) (lf 9150639026026098540640) (lf 6913040483) (lf 6913040483)) (node (lf 3457353) (lf 7969822186842263846938) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630585349) (lf 12080734260) (lf 7231952430489609371686) (lf 4630585349)) (node (lf 1026919682631049348) (lf 981870486713860124) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 97926090784102505085681668) (lf 1144014369366540342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040943791) (lf 828737103596027912) (lf 16040943791) (lf 16040943791))) (node (node (lf 385041) (lf 1144014369366392843) (lf 891817185193279550) (lf 385041)) (node (lf 11611234445) (lf 1053936877918584872) (lf 11611234445) (lf 11611234445)) (node (lf 44535388921869) (lf 1026932871938015296) (lf 44535388921869) (lf 44535388921869)) (node (lf 3252619) (lf 7969741114352389636108) (lf 3252619) (lf 3252619))) (node (node (lf 99516339626131) (lf 12482723880) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148056213) (lf 136347495612456) (lf 12148056213) (lf 12148056213)) (node (lf 53332287348821) (lf 1053965465221333064) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 6125039690877872898070) (lf 3195179) (lf 3195179))) (node (node (lf 4228128799) (lf 704576) (lf 4228128799) (lf 4228128799)) (node (lf 12550758555) (lf 9372062976718496792620) (lf 12550758555) (lf 12550758555)) (node (lf 195719848542244) (lf 5903624711100845686792) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490133) (lf 7305676353091263610912) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1105927) (lf 14630469643) (lf 972868784883367974) (lf 1105927)) (node (lf 1035927981531652230) (lf 819740898383806492) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 9371981917422762115126) (lf 1630279) (lf 1630279)) (node (lf 679987) (lf 5534689831825006821388) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 125351036977163) (lf 1695879) (lf 1695879)) (node (lf 7449600047) (lf 100060390408232) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 126450683002944) (lf 5302214727) (lf 5302214727)) (node (lf 3244301) (lf 7969876222341210996748) (lf 3244301) (lf 3244301))) (node (node (lf 10256777031044682629126) (lf 11543314476) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 7527082324569524437036) (lf 105015777091735) (lf 105015777091735)) (node (lf 16644776148) (lf 8486511192379956658252) (lf 16644776148) (lf 16644776148)) (node (lf 3391797) (lf 7305739397988488773654) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293663) (lf 16643981384) (lf 53330676293663) (lf 53330676293663)) (node (lf 69823350956087) (lf 1116991671687970868) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219110) (lf 7231799291609604079624) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375461) (lf 7969885240535582031904) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79174032212100) (lf 1008892084880637963) (lf 7453313364872084783152) (lf 79174032212100)) (node (lf 32438747504683) (lf 1116978477548437532) (lf 32438747504683) (lf 32438747504683)) (node (lf 40136939708425) (lf 1008908577555415098) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798679) (lf 6124994649384040972300) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 136348770959446) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681310224) (lf 4832362536) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6107603027) (lf 1117018059967332416) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 6125039689778361270292) (lf 3211543) (lf 3211543))) (node (node (lf 85232590957989897410068490) (lf 12080300084) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653869361651826838) (lf 9150422824656682041388) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603727) (lf 1117015860944044118) (lf 17114603727) (lf 17114603727)) (node (lf 3277119) (lf 720660608143589402) (lf 3277119) (lf 3277119))) (node (node (lf 2886000675) (lf 14630469718) (lf 2886000675) (lf 2886000675)) (node (lf 1144019321196298398) (lf 1035926877187522612) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 131407143297191) (lf 7969714090555602108424) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 7010555471708161441828) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p35197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd241348adca45f022407782a90086027a916c10f02b948ae018845aa4530814913c2f1243f01b490f52258392039a39fc73f051543c604a90f08ddb0bb432740c98dda0322398c04b00d21cc28fec04f22011c0602790f880fb009400f807c810b014404246f990021be2375c0610192018437588150e0247f40ae52238816078a910c4991635487e2f6825aa43b02348e1518b8f221b3a373c0c923161b9a361c061011e1b0c903521ba23e180a90cc5dd10161fb28ffc41b23fd466e8cd80c8a2e30b548b847a590461e9290bc09505c2039a25ac0970969485618180e6a33b03248ce815e8973025c25c521380da0b8c0735211891213ca907c40b14d948361a78704a40b481425c520b8072028a377c0c90dde1f6c4018634a40f1364030841b240d48260309207890611aa901d2030191481601380e6a4071bac36980788de31bc406445638a4e158a900c06102bd47fe308849ea3fb0d0c12c51fb8da61eca8fcc6e7019147de15082fa904b45cc127480b904a202c3304adb87ba2b6a8fac59309f146a60308267007a01d28bfc0f304d60b3c382473388160bfa382c0610e0a1f6c399824d0022001c8bf470580c21b5c38291a8a337466c128477f90021dfa8f9c2a10609461e00b80c9230e1aea3a2c7db0e8947c603581d702d11e3640a878c8f371e0c3cd51efa2b64732395c72b019147b602a82bd23d7081c11b46e98dd203228c4c3ab019246240bd51e980760184079819500ee1bd409c51e782060c128c8c2052321479603080eb013e01dc8f1c6d30dbd0a161d58284a2cf01b48b351e1811a0a123bac8250ee9473e03491cea3bf1ed43c186e4a3bb1d143ed86e2a36f024408182c3236d476e1ee8772a3b30b8c12c51d78ec61ce64038738a3ab033c06d91a2a2cf0b8c8b347d1904a1f426d3c6af1b4d474e37780c88f7320943dc51d186160ca28e7c107234547361858326880b074420246f58dea208c36846c781fe1b1a8e5c1730ee70c2c3b9473f8192461c39f473d90421cf28e4c6b3171d471e02780808e5f205439751c58e3e1b4e40a86d2a37f019413591bea387018c064919d02c9470618581770ee70c9c8a883ae8eab209c3b946dd8dba1d5417d51bf807601d28dec8230db946ee8b682faa37316fc8bbc66122ee1f7a8dbc055016546d6411873ea337466c39751ad80ca46b28d9c1bb032e465606480a10e571b9c41086da8d8f024402580b28d871e6c06486c70de11ae639587330d721b0c3678799232946c637580c8a32b465403c4795902a1e528d7c4e70b2146b60ff824ea357045c8cc46bf80c603d413a80c90dce1bac35c86bf0d9e1c048d4c075000a05728d3c04f21ed469604f82f90dba1d564118754a347013403e51a1809a44028ccd1990191467e40a8700a33b1c048cdc8150dd54666376911502b9465e06486ef05fa1d663618758a32b002423546fd90421bf28c9c063007a03cc8b5c075019245ac367519185de01b41ae82588e1f2004387517ba2f61caa8c7c1c102b94636410872a8e17208c385518b8d721ebc27a479190421e428c4c70b230f208c37451858e3607928c1c1e3019245ac38d418d812606328c0c0cf06091cc607f807c82cf04740b347038e062004398517f82ba01d48bec6fd22f7208436751798e3a1dbe41186f48733032437386b90ede1aac1cc5177904e202211fc095047d443604b910ca2eb1b0c39947f5904a1fd28b9c73301921b0c377423f85d60a6a11cc239003e08fa0c8c093032145c60ff824c832304940c8516f85f245b6064875322d72084373516980da0bbc8b3c20504b1459603682ef040a096a8b1c021006608da1ffc09303210ff61ff80e107f9458607184008edb190435446cb8d961db28a8d1510ee5457e10782110cdd457605584d4a2b720643afc8250ebd456633f84650a6d455e0ec840122ab03942c75153841600d28a8c8270eb9453e27f851aa29b0c241238354901b203433047bb90361eea3e7c7cf104e1c528a5c6850d51452634291478c861aa2366c6cd0f9e15a28a2c56b075e450e3eb87dd0ef545063db913f904e1f3a89ec10906091b2629b84990f8e15a436487d2a27715ac89cc6610fa6206c40651378f6e1f0e41387c2a26b44c4337476190361d82899c5010ad544c601780310b7144be10a82ed053144b61758296a2570ba414c512988961332893c4ab099944962a0912389fa1462890c01d00621152040c069010143d621490f4a23f025c2728429097144760a5802f0479446e39588210ea5446606780d30b11445e06980e303dd11c60378470a22b2004381447388e6444e2f285ef0cdd444606c80df0069082e104820b0cdd443e03784e508e1443627384b8a21707240f6510989de039a883c1230a2144160e68588a2070f346495101820a43da87fc11d029907de06680db03e507c60fb80cf03e143f65c783cd18f143ee342869ca1f301a4083807ea1ef01a403f50f5812e1394258458b80de108423945878b16038c2c350f3846a08bc01a50f185da0a6a877c20d052d1f8641287e0a1db12642b750eb8bfe438a874c12d0315439e284850b0069439618683db0759438e10682e904c143862808568a1b3151427890d8a1bf437c2a38549195d437e655855119b543766718cf70a8a32da86dc247071609da86cc465091d) (ReplayFast.packedGroup 6 0x4c3e8a891d08f771eec3bb530d8b521882985c2eb08014c260a2852ca60f16b42d58034a42b0c0490a53058c8a039a0f4c1eb03d2039a981c10903d94c0609b819ea5ff1d4415847158eaa1c5297ec2910c451eae3d587d4a5f70c2c1d952f9840e0a6297bc08f011a4bc297ac08b01124bce0f0819ca5e3168430b52ef89fe15ba202c2eb078a1012976c0650f321e548ba91b1001a093a975c08f09c21f72974c0910202039a973c01d046d4b962108470a5c7015c05a43ed87560fb2970c4b50972108c26a52df867a016411e518b88d6462c03c52dd89d6071c967857503d6162296dc5af0c410fa6168840b23a61e041f452d9807e11fc23592d7a31601da96ac04b01694b4e049857f0af6039c011818aa5a3073c0928188a59f15d4874527f813e49fc0f252cd82560c440c452cb820e0212964c1c5069e05720d1c11f038e068c0c452c787a608e2962c42124e94b0e07880450986028a960c107010549262db92488bf700c4090812308f217d62fa85fb0cdd4afe34f8590a57b16e4337528fa51e07b2216c42d085619ba8c4c08d05ae462295dc3d302991cfe04682d707561cfa95cd1b505154ade92a83aca56b1ff43e98568a5670b9418252b185ca44f2885c109221545ee0fd91a922f60932957c06b03aa039a956c02f02954aae01c8489098601dc954d1e301414a9e24680770db21ed427c52a58c160e9a951c4c309e94a8600e90f6a30b1bf48c2529f83aa0b941af83faa53b18ec312529b879e10028ffc2d503fe023403291b123a61cbc3a291fea44b01ac912529981c207b294bc2d923614a560ec83faa5270eac0e1817aa523072c0f6528f87aa0c12884c1d922114a362ca84f2a517105c23452898c7a039a943c7830e694a1639a92838f0618c2940c1e5014249fe8de871ca4fb109422c510985e6442293dc4eb08ed49e62d48626a4ef47140f2527589d611c2939c70902f949c618583aca4df130c050526d86860fea935c69b074949a62688454a4cf00cc11e52658b2a0792931c3310479498608081eca4bf182c11c525d8066115a92cc7dd0de21b3c3cd9258a4b7082c11d525980f2002423452578fba461292ac77d0cc11be628b813a8d8304ec37c86c0a3ff09348ff828aa4a71b4c03c524589da162a8d9c0f5091a46ca8d1d1a30e8148fe3ee923ea45b105c23552118f5e13ca905c6a705e6100a904c5cd08b11f2e3e5880ea403045c0dd86df0db6467c384815d02f647fe1a191f987520fea8f4c42108b1109621384250cdd479603a917d231d46ce26e84f4a34b013487b5193859e098c07780430552464a8d1c72f22e1466e02a924486ff06cc059437786ee199c1bf46eb80da1baa8c9c089234920960328824a2ff01948cd511d81da46ca239c06f08e51b0e26f86c28d73019c35c50dd837a464a142c08d0509209e07b92108e670b443994823811e47fa410c11123d1206e04491e4902b016488e4813a1be4372408c1bd245901fe037807e901b06f49004807837a45fa402c4db2411200e044920a80f3018403c407580c201d203bc06100ed01ee030807a82f7022c0bd424d80ca0932051c0890145029604480a4850f0234143417d811605f20bfc08b02fd11ae033846a813f022404f449d811e1272234c06708d111be033846e88db019c236425380ca094a127c065049d0946032825082cb018c0b2415f80c6057a0b0c06302c1058e031816282bb018c0ae449b811e126a050c08901410a2e046828a893f023c24f4289811a0a22400c06b23451ff640d880c8f8f206c3e347e390361f8a35ec8150d791c9e40a87268def205437b47dd904247e235bc8210d6d1e8e41087fc8f0f20843d1477d8f0e1df23b3c7870ecd1d463c387508e771e1c39d47d78fba1f5a3e5c7dd0f951efe3ee87be8f5b1f743d647a18fba1e8238cc7dd0e311fe640387f88fdf201c3f747ab900e1eaa3cfc8070f3d1f9640387e48d8b209c36247f3904e1fca3f5c8270fd51e0e3c188048f6b1e0c3da478f8f061e3a3edc7db10051ca63ed87288ee320043b8472190021c8235dc8230d751e2e411878a8e4b208c392466190261982407c8110cc1202640786608d8b202433040178d8a005a360c6c1002d1af635e80168d771aec00b46b78d6e005a928c3ab03860b5c1f4517180ca45c28c7c11700c6463a925c1bb2495476603691d8a25f0254897512b812a44aa896c095225912c604b84b08177024405d40b7812202da875c06d21d5096603682588967025c25944b7812e12da130c06d04c10976036825c84b701b412d425f80da097a14fc095053d0a5e04a82968533025414c429b812a0a6a877c09521dd0a7604a829c82db01ac0b6416f80d605ba041c069010502d604880b48167024405940b9812202e20b5c06b02d505a60358168a1d3024c874418b8126062a0c4c0930311063e049818e88eb01bc23a447780de11da887c429221d493e0289100a1c701b4871524d8392059e0358166a497022c088819502f549262da8034a48f1d8c3a6c8070e9946fe07a91bea48b06cc0808091058e02ca17cc2d101f2102c17c5243839a07b2920c5cd08ad48fe3d784f6a47b073491dc59903dd0bf616882fca47316640f8447980de11e291bc69b0ac11e063ed8780a46b07041a487048f531e0c3d452338db61c264108708a463)) (q (ReplayFast.packedGroup 6 0x99c82f545990de1aac43a54578d561a9c43a5455837a3dcaa29d0a728a311fc8505209804e00649044f7d811200e405086df0db61b4c8cf87dd00ea090c0ae4e8f9d1e3df40cc8ea29d1f066c0ca8e8ea89f1bf40ae544d89561882a25c06d00de01a470c82dd05b6395c3538e46a89302c426a54478836126aa16c0db0046062c6f3c3cf07fd1bbe03680691c3e017c72e942d05ba1bba6d6c221239936ae6d58dbf1b52065c6de4dab9b5636b40cc8de69b57066c0ca8daaa88b088c2e25443a87238ea89bc4fd226e45628c5c015000e462aa20c26d1c1550fe01f807708821e2c368543d8b3e16f2a1dc4fd22b150e6241848921393cae037943909061224795543980de01a46e6847b1b9550de3da84f4a86b46a4367824b0fb95056344839d282950ce2988f44a5b3105c96c503780de01b40348e191fd73fac1389036a86301bc03680690902123470c542f84c6099c71a531fa63e4cbaa16c06f00d239742ec8e54a8572184428854510b150a63c5843ea84f008c00c814d0e070f4c0a8416584a61c0c0b2542586520c9c098852d0896219411183d51071508ea0e8860a8430ad4182541f907a4734423541d8d6a213289bd1370a31506e06d80cd03e91f3e34087cea83309ac1338ffca82f09ac419541580da01ac187837ca82720f4419839110995046232843b2139503e00c8025047a50361e8823aa81719fc3e59158a8131b543cb848308d2002403b5407859e209235cc6b9049d5016334866d042d500e14f83cd0531500620b847d08d14ffe0fd93fd85ba093a929d2530f654fee0288080a223444423c53f989da11e29fbc5f326f54fd607180d303e94fce06980d10d4e193a9f8c4cb27df108c2585183837e10248c153ed822206640be53eb8d1a1aa29f4c1230a0e05329f3c57507fd47768af82588e230eac152871102f6001400891dc8e231c4438787450dc20a14003809ea7cb0f3c05951dd859a47729f1c4310cdd4f862bb90f4a7bf0b541295285a50a093a941c28725061d1a9d1d3a30c614f7622880590b9d4f6e0d58154a7b313a430c843109654f5e3fc87d4a7ab4b8426853d38fe61d729e8c985125e04dc4fa53cf80d605a401480e6a79b01b412d802b01cd44ee4ad809d12411f3e1868173227506762b587cf03394f2e0268080a79310ec9e3c5a10b79195e32b865927354f1621c85bca787072c9a553c18956134a9dfc59f0b7a13149dec7ad0fcd11762d0845d0c254eee2d087df0fe6184a915c01d24554ee610f82f705654ede02b80baa76b40b4821861120914ece2d093b18b7e4c7e98f87e89eb33d64819834f20f53fa61a38fe88edb1a2c3b653af843e1712407c80f275b1efc28c53ab8f7e203a778c22323993a7e1238f889d373c0c77881971cd939f674d8e9f075639f29d4c5bf274f1f943b153a586120ca29d1c7db23a54e8677e81971cc939f604880931cfa3a7a765c2a705463b2a9cfc75f23993ffe75782a51ffd3c0604b809109a13bbe10f938c9d3702547778e9b032e06647804e9b9dde024404a8e69032a3a6a83ac5a105061852817c4990ad13b9e04b80931dcd3d5e141849920ea3d5c1a7902ea73b168414184990c2d4e6e28d939586523ce63b387c09dcf141c2bc4e7da72a0d3c7738f39033639f29ccc03900e94e5e2f1866ea72b02440498f731dda066c74253938fca16f27bac21f265d3bbe048809501263a1c7ba819b1ddd4e362d085be9e0b025c04a929c9d3f02440498e8b9d164e3478281991d3d3de63ba87689d173a2c7bc48dd8d6223729c8cfa11faa065c76e538f807201dc8f188029d27066c0ca8e929de718ec3294e8b9de6066c745538d832a065c7374ea783323a9a9c5cf271f3e066476d538985d2083412d5387a2fa05729c2c2e326f52cd602b80b696532cd45948439162d4e0e32a865b0a6d4e063aa83aca6ff084c10a866ea6fb023416691d2a6f7081412d537987aa02d29bbc5990b1d4dd603281fb0d6d11b62ec846c844b099c0fd8224a6e7040c15c80b6a6e307441e28188a6df04240e580e6a6db04249b5c1cd01cd4da62768476a6cf0b8415a9365840e0a5a233c1170382018c37491b123861aec397846704a54d8e018933f21ce05329b0c5a10b854d7e02e927ca6bb12fc25e8e70a5af4b5c23440178f52005a9adc1011ced477615291dca6b301640a851dd813e47748f053578e1e1b8405053558382045c0bd46dd80861b729a9c2e507f54d4615291bf269f478c04f46f980921be29a6c6110c654d2e04a82eb01cd1bd624585170dea01da9a4c10f022e398237ac6f502754d1e09583fea68b1aec368519d80c64672919d233013d4d0e15281ff23c14d0602e8034a67f16c499ec68f0cdd4cee16681fd05460a1a36ec4bf05521b74051407d81ca034c03e825aa673073c092816ea6471394991533783a20f1417583faa66b0f1489653338d120e7434e5331820602da7aad047068e3d52997c59f0b7d4cb627e853f0a354cae3f587dea373167c8dc4155823e06220a7c155003a053a994c4330a314c9e2838528a64b155c98e5323885211e222ec5bd0fc61fda229c45300421172990c0570996108c22a531f8ece0c9a98ec5070a554c6e32e85bca6331ee43f085bd0cb6146298bc5070a590ec61ee83b0a62b0c3c1a053138fe61d22988c44b0b9d) (q (ReplayFast.packedGroup 6 0x17c013801923c21d043a286d30d7a1b8c8d488031f5e12ec21a92411fad20e606f806f00d614e47a1810f00da3edc14280db004646fc16786cf0e7a1bf49648fd31072064c4238ea31d1e4dc40c48fbf07524d0a423c0df050a14e40378839032601b47db91bf0dae1d64167826b01ea033400c883da3ee02ca41cc06f00d63d0c087806d1f6e46fc36887250ede46f401d813b0a263f74036806f1f6e09ac07a80dd019a009c00c80250912107c904845508b23ebc25d85bb03f602841138ea305420a8c0598db71f7d20be289813a8a730a1406f806f019a01b403580192846166c7be8539032606544178489206e3a3c7c58fa3016a02cc26582bf058e3e947748f911f0a023c26c8f3d1b760b5486e482f80de3b844328fa68a73508c2c9828501be03cc01d806f00d620bc29c90a71ed620e40de8f188a730a1406f94230b3620bc1ea83cf07a63df401d8131019a00642449037036e02dc437853890730f5406e80cd1c4914e629e859301e620e441e884710ae157c42c84fd10ea15ec42e85190f6e1f0489f87c30ece15ac29c941f0382087478c4875909a037406d806f253621d41ee869b212d21be29e8557107a211c4378859061619dc34a8819102e1d7c3e1942509f614da81bc06f285a21942bd8ed50d3651627bed4230b360a1406f813101b6009c01180190132066c41783cf036e0ffc2bd857709a240dc2448f7d08aa155ca2c4f7d833603cc037806d00d6017c8298f67218a043c0de84bf09b23df281bc06d00de416406e80cd004a0f3c1ea829720ee40dc182908aa06f066c079803b26a138961828e251b75219606d80cd004600640d68865016536ee6dd806f206e3cde13390009c4b00640128339046d0a1614288588e1b066c3864ded819a006415e80b29b6f0f3c14b4893811a07fc35d470d81da0282142c0df00d201bc0358de1021e01b470c813101b60334013802300323cdc72988931caa15042438e4d0b361c3472392c90dfe1dbc8bd82851bda50b40c4931d0aee0f349f29268850b01a4037806b1bc2043c0368e1925921bfc3b7917b236a0b6c0668019235a36dc8cd80b3057e382c1508e2503f60a128d6c041033204ea8bdc06900de01ac6f0810f032606cc09d80411b6d1c368bd806900de01ac6f0810f01ba036c02f8dcd1bda022c38683fb08020d0ca2586a71cae46b426e81b3233203c46db51ad81b603340f6470d80d201bc0358de1021e033400c83a9079a4f946db804103324d5409d86f70e19373606d80231b9945ee034806f00d6378406d8023038a07047238ded1b9b069c1dc8188912701a40378e3b11261a6c03780691c76036c0668dcd03d9224e06f806900de3cdc2c98dfb1ca603ec034806f00d637840de810f00da386406e80db00be224c0f2871f0e3a467c385881125920d0c72383fb07520ee49258dec912701bc034819b1b6e036c066806f00d2008c00c8193032a224c05950e583364a0279bc06900de3cdc71d4fd98cd214b279bc06900de50ac91b8e549bf337e46fe847b1bf53cce9b88dea9e5701ac0348ddf1e5311ec6f14807869e201a78cd27700e93c4e15480a29dd303740668dd5858a0c126e7c28321c937361e983a6823303cc08c4dc98f821d9c1964dc59b8e3c8c2418f248233045c08c490b81ea09ac16787dd233a1b3c002807491fb01bc47e85358a6a1214480c483216514d6854811b891a429a06fc90b0236121424180df284614d448090b29b8707fc4124dc1a74e171208dc0df284614d4485806f004a0d4c6e0848b091a431c85392df0236408a6e0c06f120242a26dfc2d5235936f6133917a9b770bd41359036921714d4a1180df11fa24062cd802300320cec0d8814a91fb01bc0348e3b1c82120471f48939bda21961e68188905b098ca0345db81ba0334182453581be508ca1385570a6721bc359884c8a073f3c2418fcc883f3f5c2418fd8883b099c808435380de01b482d943120b10806812848d2045037e06f806f00d23734798848d091203dc795820100d201bc6e68f331e461a6c0368f1910de157c414805f0896216443286770d2a206440b87e10f864e0c29b85c10a06141401e81fb268a46a2100c06f00d23734795806d1e32009c00c84570b9a3c4c08dc2671065037e06f941d023611fc2418f2d04023c541a6c5cd281d08060368f1b04ce224a08dc0df090a120c7928f350d36166478580f300da3c6c792806b1dd2017c42c882910de1194299853508c61a5440b811b04020b7416d8f3728ae3ca2101c3cf031504660cb8f7c81bf508c034806d1b8601ac6dd8dc701be017c6e48dbf037a51846e98dd11e56136c23d80fb0d36046423285330a6a080c1a682010112023c0458da91b9e36f42bb93f0869b01a40368dc305ba0b3c6ea86511b8908060de91d322ea0802101c0691ba6371c34d806d1b8607ec101811b1b821f7c40b85cd0b821a54485420184a60d0c1d2411b84060804362411980d201b46e1806b1b76017c41688fd069a0d4c16d834f2362470c3ca80130232046c23785db0bae518a1a9c069120237521a6c5d905ba46c43ca846f0026107c20e91c306a60d34a31c6950d8a205aa30c53110b137262cc8dd309023742480cdc90d561a9c480545f8f2e1e5488a91b10016057a88ec08b2239517616d920ca5bf173496f545ba052) (ReplayFast.packedGroup 6 0x14d607685349fff03dca044ecb9d963ffa7f5c439277d3f5e07e82fe87db0b5c1f645fb89da17ea361c0f70d853a563358e949e27010c7894fd384da5062112c03d044911b6271846c9f7f03c49374fa785ca4dba7d2c1cd26ed15c628085709f4703c4955473381f21cca411c4df1045206e01c881a9cb3083c72c487580ba21d224dc4d9093516360e9858c9f17074c142470d80821c327c2c1c902d13e060ec920a9efb041c03f480381d6200a529c1d314a51c962f387249edf074c9674f6d8c3644ba7adc2e921dd3d4e2ec86b89e9b022c04692fa9c6313bc17680e69c1b38c4706826b200538c613182671c613cf611182b09e33081412c47fba5ee088c97f87fa8e970ac478c874a9e6f0c5c1bc4f338d0a3cae2ab869c9e331f8c2df4ee987b24faa770c2e304bd04f628b813c9d4f00bc00e823c9d2b0f241e6912e9cbb0b8c6eac1031ba90dfe080837e9cb30d6412e4e25840a0972711c0f50d7137b6336837c85f30a8c17c46b9a3161ae26f2c1fb04ca09326f1c1ff27bd36ee02c815280e701cc7538f809b6f1a3c23a4a5d887a10ec58a483d807220f2529c12d27cd292e246859509f123f607f92d49127013487f4875856a21be2e68865840e08ea0aac1d302a92186337842510bb16cc01a449b883212f424d48598bd64fe242bc20d2255211e16d834522fd20f6075934f00e920e67f5826b1e6d20be0828082905b07048c2918e905303cc03a458d89ce15dc2c644a98b6a12a43104811902220a4525822114a520a610e821f14b920465168a43044628ba393c109251d1c96331866922be1bde171825a845307ec12682290e4a1cb2377c05701650806041808101a60084238405f8bb24ff200cc06b0032017c10086ef090a120c7b746ef80d601a46f284811bc5118e0cd8858869b1b7c39382268033017c37b806b00d208043778019069a375a00cc06b00be01a437b80190d36118c6ed806d1bb2098c41946f780321a6c02f820100d6120c00c86f708c63d6a37bc05f00d60804241806d282e3d4a377c06b1e5611fc2418f688bb7069405a405f80321bdc02f453989fe146229ac04121c9119e0fd882c88c70374066830508c30f441d344358aca1622142c5770315092611b85ce848747843a2937c81bf0d0c99b40db8a2219ba02fd4230402017c241848500da03742cd80db212220cc89e82c128b5036e036941720bd01ce0cd81951d29017e02f94610401017e02f941d0b36218202fc20101be01a472d847b09b63944124807301b6017c0e2824280bf043c034805f02ba466437f8089011e000c3b78db91cb2132c41740db80d203c407e8db91dd238d2039c0690402396ca0d84db00da387c06e80db019a0d0c1a78e4b07f6100c34f920b00e64b4c6f7808b086a07041428e34886b03740668353879a0c12142c0fd0ddd01ce06f80691cb601cc100424980da01a470f82cf05ba38d43288e5c8487392c0e08dcd1bdd07de332866d070101ce0c984db00da01a470f810f01ba036c02f80250366069c1ea83cf1b7237bc14b8089008203c40e08e2705aa07fc8c4846724da392a00cc019108e23f200cc01900d238fc10084db01be01ac6ee810f00da385406e80db019a017c6fb8829037a03eca0e886100e6467c96488111c6e0d0c0fb80c90e4207940c9819508064b4c6f541f780d201b470a8243106501ce034806b1bba06f40368e1500be008c38f91b103ca0b6c16a8193032a38dc7998e22804f02642694019803201cc41940198402120c037806d0032514c82291a9069a404200cc6d1050a092447e84350b32037c100848300d63d84087876f237a00ec013801903ee0d4c22a41f78976132c76c81f7014110d606f8201090601ac7b0810f00da4114368876f0d9e00ec02f8027003242b4047841b26ea224c80890712412173428984570276064c6f684d086a7144c09d81f7832607da124c0df00d620a436786fd0da20804241803b00da017c7e78f61208a20440de810f02be118423186bb04921f72142c20108fe120c8504201886a211c142806f0a6a10d4142806f0a72215c100908d091a422a100c8570bb610d406f8285007601bc0668027003203d442e810f10720d4c13582cf237e1b4436b876f0e4a1d64432820103f620f422c85bb044e0a841bf483d819a0064289813b032620f2417c0cd004e006405a8455032620ba41cc85d021e03d401d806f06a609ac8df86cf0da21bf48de876f0e4a219410088391dc21234771483983f6009c00c8839055212ec11385bb08ad20e603780250142028c0cc8f1305420a9441c8f85266a3fda432c019004a48242e6823d0a260c8c09e485d80de01ac7b6848d1ed52166154809e90af10d4423c599283520e6037806b1e9a406408792c88bb70a1403785db0def1a6c29945db8bb6123424590c68bb7432424490d08a73037406d80cd251d10d614280df00de14e441c8fc51dd201bc01d8ea301d610d437b86df013e0a842ed46f7886a01bc75180eb00d63d0c087806d1f6e00ec36986f7235204ec7d7851324123f5c2448fdc886b01bc75180eb00d63d0c087806d1f6e00ec06e80db019a008c0c98e8f03120ea44238fd3038a0b6c90682671f5e0c1415082b5086a3efa423c02301b606241d480dd019a01bc9b88fbf23e610d6036806f1f6e07fc16a80eb0112)))) (q (q (ReplayFast.packedGroup 6 0x4ee2a40c4fd29013d7634d8f5ca7af0fd432286a89adf13fc2808d6ea1db4f5c876485daa5a0c9a2d8c5b110b9550e222852caa83017422b953f806608eaa9ec4991565170e3f18761065a0c9c098865d0b8614b2a9dc05d0a5954e62498568aa6f1ad45c65377a6ee5482121c2cd048554d607e82d3237554ce3158614aa633ce428e552fa9ee1d72561c223158554562809514a8c3088c21c9460aa5b4e9c9b05461a8c21d8c3f29444aa5710f4a955515aa2a15aaa95c43b1a254ec6342869d07064ec2a94c7e90e76436a3d5d2fb26c113163d584c48d9b1b343ef55018d065402a93d1490b11481604b9204a94313eca5054b1844252c2a92c3090d061ff23d0c7a10fcd2b0e5618b6caa47167c40545c38866170aa69d4d3070a0e4449e55218b421852a8fc7510fd1547610f893aaa37088c9d95519848e177aa8bc01f005e0542a8ac7c70a75544e2738588aa2313a49f184b8aa1f4f5c309550d80661442a85c51d25f64f1aa84c22328d9541e2168478aa0b4bec2e250cb8d6632f276fc437219a432c25f8edea7370c2427f939aaa0719fca80c4fd101d53cea7989d0a9eb53d44eb54ff81a6163aa7ec68b0d5153ee31583d922954bbe24992eea9f3124c21984cca9ef44fc2b554f58a822802a79c54513dd521e184821d290d53c610e82f7200953be27384b2a9db199c35454eb89fe15aa8a0c499228153a600f803308a932ee656843719754cf62d3933ca9cf539c1c68976a9cf2b141cb8bc0a9cb33342a88ca8a9c70e4c1ca8940a9c30e444aa520ba41625cc4bb838d131543fe1c98391169535ce273858e90a300644284d6b9ad643fc2a389fa9ad735aca7194e09ad735ac6b985491a39538e2a1854f1a51482e8df94d1241553866a085411afd537e0b48376a9bb139c25a54db8ac214a2a6cc4ef2209151e2a3855113a5535e4eb85491401535618e831f0069534e4c88387128153461c983851345482e9058c32a99f281424c89e4a99b0b8414c54cb873e1a72a64c0e50b11531e7b6866e827704ec8bc81e4a357018c8d554c5843a0c9aa61c20b046d530621184b68f8f1f1c3e954bf80a602caa2bc22328ad52f658886b5169552ee6c586b519d952e60188021029552de34794b58b6619baa59c053020602caa57c6690cca52ba057c0af089a1352a58c223157152be12b8602a9431d843f1832b2942170aa56c131033d52ae2838529263a108ca54c05b08ad2a7e35a8a9ea94f331c04e8b8ea94b1ad450b54a38d6625daa50c433026214b2a4fc1312639527629e852aa937141c02e80590a59526618b86890cdd51e6a3c938ca92f0bd43295495862e0f22a49c7e51ee9524633383c8a75b10ec9e493ad0fcd523e27e8d7ca91b088c1108aaea917366435a8cfea9131ac43598cf0a90f0e1c19354859b461abc67f548380ba116298cc43d2631520621e945ba8b61ef428c547f8d66331aa3ec0d301ca0c12a3dc393161551e69d39460a72b4e5428f547788ce399aa0fd41f0fcd2b0e1108ac2a8eb10f42de54738ec61f94997547186121a04362546f8d5e27f2a36c309064d51ae347837ca8d3042494c8304a8cf1abc515546583c2260aa31d3a928c30c241c28326a8b71f949e344c7898e4ef49e3545980aa02ea9f1c42f27c5515e1108abaa3931aac8e45453849250c6a1884b2849300cc0108248a86303940699430a89702742635431860a4ada124c43108460922a16c4550b9d5076a0e8a778d621acc53b542b95524b4e35992d2a84f1f9c3f487670f7e508c195542584422c4aa11c65f0a39507e3df851ea4170e1c58850c5a18a1ac4905541d953e1ad453f4d61998a1ad46b04aa995521abc53f541b998a1abc6b45419a56e12caa0bc221265d3fae2788feaa81f10f489154098852139425953fd8d6a1ab44764715a6021c547a653e783c228429efc09721ce14a42958423028200d29dfc0e308054e0e0f08932a613113498453778fee1f8c9e35235823e052a677ccef0d5e1aac6764cef99de1acc6ca51a9a2860eca6bdcd7b0d5e46a26bdccd70d6635ea8d6d1ad246936866d08cf98d621acc3558cf89b434ddc35786b51b414dde68686ad19ed431668486b51b3d2f7e5ef8c138d6643125efcc130d5e2f7a9b7d36f26eb1ac43598bd8a6df303435a8bdea6a300c40108150a69f008411e5345805e0ffa97fd2150ca54bee3df87e6a5ef1a2c30152df90321d7c3dc83290cbe146a6e4c3911b92146a96ac69b1bed24de09b8936a28313fc97791410a314b4e3558a80a59f04dc49252c98bd21bb295bc4e90ca5366e95b86af0d6a366a95bcd010d5a33c2955d2fb22a24732947c2b70ca54a0618593aaa4ff1ff43fb8616a4ef10ec892526f88e2180a06ec0dd006949b6185867f0b3e4ada934c3852749490622782330b9d48de0e380e6a46b35cc3598ccca4171acc67a5209937e11944e351bf87120e5449e51ad8d6a1ac466a4d6d9ada151468f51a98d5633528c5c6ab1a0146262a5853f1955461610682e9053d45ee06880cf053e00bc0c4512f8d6a26f2895c11f02a543fe2a5854d0a7e34ba877c54b0a7e274a872c6b1131543163558be083df071c0f7471185a21c4283bc05d248141c6076927ea06f070c8c4473f83861cfa80cc26d246904f6024813c949703dc525482d81e620b2231c0f908c5) (ReplayFast.packedGroup 6 0x11aab3ac03900ed59b600e966c875f0c341d7567383a60622b38c1d702d959be046808b1d0d45b6169916d1fad59b60188456a2df00cc018832108493d1604682cd054645ba17fc2cd05fd3a067a483451e8939fe73f83451d0159aeb359041069e425ab35c349068e4132b34c78f0dc9499607d9264953b298c52082471539599e10682e904b1475608e91d502dd57ae09295ea904b003c00a8824accb1c949c285cea51b12049465663884653bab30c4ab0af1597e08e816aacbb0bc412f4393acba30941c98bc2acbb0e341c48bd0acb704dc9d2565989b213d2b2bc6690af210c4a77565589ce12c2b29d2b70c7a1882b28c05d1d9d450e8a1856a9c470b3c71141c7834a071c0c4802325d1593e07e84f4835306a40c5520380c2480ab26d15f04b9221604a809105922212b25c5f30b15592611b83cb2259581e01d8111032a03cc0be960700ed591e72c84792a0e00cc1b2825ca803136c2989400ac8b04142cd5643812a0ba4073564189be106c234563f822206ec0be421585360a5c10a8620ac7b04947c546f580761bd2b1dc41708fa145c21f56398b52188ab1bc63b0c451e763dc879cac6b0d3c84d453b8b5e4bf2282c10f0a0a14ea8e2c61d096544ce0b9913283c703cc0f191c500ed58ce18586c4ac6338542ec8e3aac5f4cac2f0562d861a0f6c1aa562b8c764c32b14cfd90b9d589e35086ecac4b17fcad044638082118a7ebc2d31fad0fb60e183ec9e2703bc789545f823a3e129b1c03326c550d603294348233018c08c519980c646621f4c1bf07d14b5e031945e9fff122401f8076901b3ffc2419115101a004c00292d6ac47013c8a9562180b644840a6561f8fc21712326c68b0c9a1aa2b0ec4652151586e09b91d0ac33016c22a53058c864c12b0bc2e726d958563118f5b0c05464e84190131db6464c82356138122025c26956118126025c2bc560f8cca199c097560d81fe02daac5d58b210a103c7ea471181de1c42b05ccb30c5a32d206ec0d701b9582635586b311dd581e38586d0ac0b17f4337498f87ba263ab01c1d90801343602d815098c7318c68655cba07a099c71b55858b5a576aa70d4e129c7572ca719584ac0325041c78990abff0d9c33755fd8c7e57bc32955fb85060ab2afcc6ab2b6957de2838579035614b2aefc2832b6253c69e98614a68b12d4a3e95bca0d32f4421b8bcea0cb1124284852ca0c718e43114ffb89e253c27fad0631fe60aa47604ecba68a0a5a761cecb20ca3b0c1548ff49d9f025caef4ec79d8e41a476782a7200d3b1e7fd82a305523b1a7fdceb7054a3feaafac0cb01ae0c12af9c2e1053557c612484b2abdf0b841738622abdb0b8414b55eb839e05a2af4d07b1da20aa4804518181c24602608cc1125653efe0228fbeabcf081c14e55e58b52578e3288622abc307441ff52e7805e4b9aaa9cd7d2aa63612aefc4230069577625b85ab0846173aaedc01f006650b2aecc15f00161f72aebc10f02bd2f3608195a696d72f345b555d58c220a1aae9c42f096157461be83792b9f07540b455459c82420c1359046a30f033caa242818502461aae6c2ef04b5572ea7189769ae735cc2bc55c985e6193a631cca507b6318aae3c5a9261a189c10395aaab8b129c26655c3872e255a86dc397071a2bc2845c2f721b54226719908908fe422a281c5031bed570628781812b7f53bc2bc548f9ade523c6b855bda56e12d2addcb25169613c4599559d8d1e5694337557baaf65672adcc3dd182d56deadb86ab0d5e272aadbca2b2b6b1acc4e655a3837a4672a6bcc790506342a57ecaf115fa0f6c5894adbab462b6c56e4e2b9c56381c7e98fe68a8f151ca6b55b3843a09daad8c21d239956be1be95ad825219ba608c0d1019e10025e6cbcd05063042ad5c6270c7e0a5aad4c313062a00d2ad2c3192b49569e329959781a2034c3274e2bab2e38aaad2c31b0069568e1ef83e315e55686178825a92170194485559f8a0e15e40d4931cab3b31dc1f18c32ab37411c80982671c81566685990af208e426c8548e41216e3e7c16e85d903861b0aab5c1d5080143fe87f956aab2f09c41318e14ab2b558c4e555938a024562ac8c0b109a1563e336837898370f741ef8c1aa9cb539465b8cd50a9633daa72d4e50a9e1534657558da136420c2058fd0ab17101c2048fc6a9e70f6c4db50efa1de53ca715d0331fa638aaac4c3210cdd561e348866ea9c3262ca7089caab0b0e5c49d5583939656064d1838b12a955fe1c68397127955f663483e3184d55ee1ef83dd184155e6a69893aaaef1a24ab955758242048c337557386360de2ab8c1cd0b1d55be1c889ccaadb07d40db50ffa1fe33dc1ca8b08aad73034568839717b11cfe0ff873ea9cf13c4a7355699696091c6ce5567874e537aab2cbc107c62f2aa73c4370a9643328dfd1bf29cd558e4de8543137d3da67b489fa8943134497084a1221955862a0897e9ed3277c2a08a069ecf37041934ddf9ed2377c2418f66aabf16849e2555d81a2033c201555b8b3615fc0f455599fe64054308900eaaaf108423a55558b42184a403ce071e923f9c7fe9009100e3eb2aa9c4991ab1554627e8b38aa9f206434a554d87e64faa66cc4ff09fa3362aa5c221156955266a995478d5e32da3d5c7ab0a712d5e10f8b56aa3f547c159554581a61642a96cf752a3e)) (q (ReplayFast.packedGroup 6 0x17cca3b572589b21ebc9fd8e7126ba11ec279568385960b3416782d31cd2399cb418e7aae4739ac13880fd05a64e2417d82a31cd15c86082935b1b521ffc138803d00f15c260b78e5e83970b940e5872680f303dc03c47ff890611ec6d4924f1ce11d6e151826305f50bfeb8a8e67040a03f43c1875b0ffe1e543ed84e300ce16342e8938926f639a4177937d1cde071472f82ff04ba0d8c73642ff84ea101c17f458d8906201490397090b1a39d2941c2d925055c7e27396ac9b8702346e1571d86865c6e73493371cc15c6613197179cca39dcb8ad713238e36a2b89c0fd05ba09acb88c4831ea54ae626d8e76a50b15dc88f520d8c6212ec30784b2a0ef483472f4de7897606e483b8e6f038607147308e5f0aee58f40928de6a0ef139c05e80c303721a9cae484010c1e18741d484f51cd24ae43d8458d89b616343ff87a30f2a1ebc235964f082a005420b84bb20ee39c22c6c1b905a603f426d86310c6a183c34f928508d61e543d9964f09f212ec2c994ef0b1a00c473081c3038239bcb87ce5f06de05ba942c1b9082a44342bb8e61038607047378e5f05de0dbc201507785a6136cb4394ef0aee183c7309077038607047328e6f1cbe5c3c73385d904c64a12b87c36f2d415c36b338e68ae13105c738800f082a0b4c07e84db00ce1bc48e986e70f061d1425d97090c6217442ec8e6720ee399499d970ba71239a2b84c4bb083639d420a860f29dd5c1e0ea816cad4306e40b653978bd24e5a866d3050ca53946b508e5109064332b50c47b08fe396ab16ca172af71ad44e555378d625a82a45d48929153a6ea9b8bb699432ddc74d4c9d924a1acc49a4c5fac5a32841ed8c5e98b7316c68083db1939307660e8c2f07c631c260ec3df07ba307260fd62d07be0f7460f54f3931e53cc4e6498f931e2692631d57b18c55c162cf85e0ade75bcc4fe496392c6247409b8958ae07140477e57018b3e3bf2b12d58b2b19494e07b92532cb1576e01982112bb6116a951c4db254513b627696250bfe00cc23c56ff89b6165424084f8adfb008423c4eeb811a3baa0d7c1af02a54e3e075938eadf71064b7d415380a6054ab7dc4bd2cb218443d887a509395be602d8152acb312f4b2c56f79276251c09b891aa54f03dc9534d4799621acc6a356f5a3be13d29a6c2d9269946768ce92d7002611a24c7c98f13215bce49b898cade325344a081e1123558260958188ab731abc5a64cd784b60e02648c3df2b71312e6258c9107b6335a672cc9518a20f6c672550f958e523458549e193c21abc4dc4ef7803e00cc22c4e878d5e255a46ec6b311b92316141809701220254049809d1d8a3a1c24c8173118901ce0398ef691cf1accb048f0511cd4e8622596129ee3006c015823c9dfb1264a8785689dd70b5c8cc4e99a7423baa74bce971ee2066477e4e89ab62491cafd4db383323a626d8ce8f1d1136be6d896f11b5e0a8c6d956f1854a0a9c70256ef81ae03541fd56ed812a024cb75c3f329295ba604b80950c4d5b9e0cb81e49c43149c22c4e0391362214141888a9b6336c470182a91c415b9631d928f2c6d5b8e99184d0adc300cc0188320aa4b140424c95250fee184a7ecc44b1fb24c42a5ac68b29695b7e018850d2ce759cc2bc56dd812a025c93c56db8b5a08b498856d9a7121c9431156d78d6a315ab6ad1e310055b4e4b98997026e24825e3c6b1178d5b46358894c981715dc8824161821e05825b3cad11816087c5b3526780ba499c22c5457a8ae2ecc10e8b468fe3197419346cb8d961fc2b67c6b3137d45de8bb85bcad9b347409b8a868f131e443c455d7838a575ab65c0f71ffd1f3e2cf87cead931accab154e58d665392b63c98b044628722a6c54d14255b1662b96c38d6a30cab60c6af1b115afe35a8d7e93df25fc495813713dd58ee024963aa2db03f48b656bd8b5e188ab5dc291052a08eaa8cc6812a31475e8eb95b2ad730c243408247070e53142ef87eb0eb95ade2d796b58c8e188ab59c221070e0c249d956b18c065ac41b4866ead630bbc8ee56af87f205a2b56c42f0ae612e2b55d57500695aa61bc837d03aa56bc0b456a782aa15e2b52ce0f090a408a92ec01f24b95a8e02980baad431acc4e1569f889614a2b0bc4ef2c2d0d56123830d06a940ae815902709ba408a815c4db09c640aa2b1c69b0ac504ee08781bd02755836025960c8d9b13fc2d0843d0b7a1264366569b80b614a2831c3e3061a0eb2817c501205d3dde2d7906296ef5a6c5bb81991eed5a7631c92daad37066c5bb4e8583360654742558f8cca563ab16cd0718e60f8c6184f5389c63d4a7bdc1bf01f61bc277fc2ed053d3a8634082472c593a367468199032a3a82746ce8d03363dea744ce891ce52f265e48e669df7008487b4ef79cf23bec0cb8f0c9ddb3bd40cb8f069d133c240cb8ef697933bb40cb8efe96ef3a740ca8e8896b32d645e4821d16ed2d66110821f16b123d630888f4869b010c154834d1e255a6639486e2acf300f4b3c5697807a01dab4ac25f04b60d948af5693805a115ab48c039013d5a3e08b815ead1b55d40a5568ba6fe0a5ab44c4e70aee4fba8adc5490cee0e5434a915b29895a1e27393eead0b14ac2858168ad07083490f5681884e115ab3fd37f225959f62f3866eacf7115c018814aacf309c403a45558a621552b3bc41b09be) (q (ReplayFast.packedGroup 6 0x39a48c282df2ec1581618d812506de5d7a90fd30b059600bc90f45f78bee5812bafc3cd10ae0f22985c2cb004600a401781591cce0b3c16a8e6b1cd25d7c985921505314c2e73382d51cd20b6c737930b078a5d7c16e8e7b02b21a9cb9b850f0b214c2e733815905b639bc16a8e6905ba39ec353930aaebf5d7c7335761876e39babafc2dd2e9713bc73d574982b205a2b93c03308e95c2e3088e68a95f0c64a5794b6ad5b0714369806305f25ca473486cf00161f7416d84ed9cce17b49c44013838a018c17c87072c861b3c36987910dfa057400580132bfe39ec2768e7309b62014b9485d12e15590e17c8fff1ce2109403b84831ce617cc23a4707838a018c17c80030012001401e815d1cca1c1c8cf93850f3617444028e730bfe39ecaffc4dd05be46c2885ce6f038a397c0e18e61037e398c0d3910aabab09cc7325597863604a4aff553581e601da9a4d38904b639a40fc91bb85b257527a2c82f1cc65c9473a84e7012e05647a28e6b020e484c3288e670bb239ea7a2c5d11e8a471c73282631cce020c04080d12e953d164178e632e4e4d24b4185d1105e398cb928e7509b60be403380691e8a46ec73495351cf617649c48e66aa6b0344273861d2b2e5ab43509477a6fe500a7a2c4e7012e136c17c806702b2039ca3b8e670bb239ec88482ed1cde39a42058f44a8ef0564b2182f11cd239ec04682a32a6946ee04682a323754b5e96b84689efb49d40108f7d1cd610a473a808f1cee13644178e6301f25c9ca3b9349a38e39920acd76d02b239dc9a48e73049712249628e708373137426c8e7b2ed239d20acce7702b2136473a9349221e39ca0acd7491cee0be4125976b02b2399c0328e7705f25d7c0dc82db23621cbc1a7825300224662bafc08b2ebd5d763da84f2ac8f39ac375c6511cf50be607b80fb0dd5092e2e8824b1b524d2473980e3019e3bec23c424bac8e056473382db04960914737975d05f1591e2e893491ce6038cb23858b1ce1591e73b81591cce01940dc803f1ffe591c36782470dfa1f74045800b1cc205740e78e5ea6934d24bb5528b88f64a2a9a4ce7709b6056473381b9039a398c07d81d903a639bc730934905b60d3cbb0576daeda36a2bb4c42910b15d768be807aac8f05647338065037245ac0458e61039e0744b235755a6fe0a7ab23d0771cdd437607c80f50dd7398c4178da885f307540e8975d1cbd05660eb976d02b1057e2f9825a82b3397c0ac81cd1cc505666d4964701e6056473d9769040a08347328e69007a01d436786d70dfa1d640af82f91cdd057e0dc81d12eaa4d240af41599b5203ccb2381b92eca4374bb78003000a00f48cc8e6505a60b643758e6b02b239a2bb7d64721ba03cc0dc976f00ea002c9c3576f80c2591c0dc80f321ba47948b58e6105be07447375647ac8e5db60678082ac8f591cbb5c1d71cbd591e0ec81cd2c8e398abb4c0e1243d5d260ec8e6e85f30be4ba45767885614b2bb2c4e309c239ccbb1d10f1ce943761a196671cd20b6404680e104b20814732801f04be033c87b8da921ba138c2f98e72ac8f36a40798e6f03720384030964706863c64b33825f1cca39a42f985ed1ce639ec27197290da65a5c2418e76ac8f36a40798e6f01c61bac732827104e639ac73686511cf65d8c73985f32c8d5d8e0dc82df09c6074c73093492ec3022c8cc46eb9b5203cc73780e1040a4fdc9bd8e730bda39ec16f84e30dd65d7e0e98e60aebb463c730575bacce023473446eb822e022c0dc80e10dd55d4e1a1825882b3459c1f89366804b0834734808d040a399472f975305de07640fc85d100e25d54012975b1cea056473b575b81a6095c106820f05de07642d99759296a100abacc6232d5900967328e5f03f200ac012801f01ce139c73b8e7502b25d5e87b8da882b3106c033803d240e1b0c3c981590d755d562f6820d1cd208147328033005600949fc8e730a6239e427791090d4e47d47d2810aaea7083473482051cca00ac01282d91cf64424ba8c2d91cf60b3473585ed23e95d3e0ea816eae9b136420c849cae97007c12d57498ca239aaba3c5d12e875d0c73b57458816079aba1c2e91cd202341718e6b05e239ec03182cb01ca038407e84dd0de21ba43c1870b0c6218d4308869f1cea16442b285771cc24d24ba0c3ab02fd05960e28063069e05948d891c30e5e00441294165801600340b2511b81fa0b2c17782eb1cce39a4b8a97191cca36fc88d875aae7f06f40df97399cbe0dbc73755ad824e56b28face772e7a03a40838da91cee042473197391cce03448fa8e732e7e096a8fac1091cc6041c6d481bd011a018473b80e901a6033c24196970d9e1b6436987dd0f6a5ca416c8e6f1cf61a9c8fa858eae7f00cc0698478ae7b136426d973b9cea4c8c7395739811a06f416a82671b7a4374a2e834309ba39bc8fccf811cf5478616682a323f247820b1c6fd2e720d0c1b781631cbd5ce62f690e2ae6f0764353861d0af21642aecc7b30f5e467caec57358be601f423c57338036032c87b573180d2041c073572f83260622b96c1bf05a21f72b95c3cd1dfd5ca604682d723614d062129340ae4b4b0473597252e4f06f40dd8e5f2bd63982b92d68300ce023c26c80fb0dd21e943ee84d9011e471c73294771ce65c942c993fb010639c406780d3086a126aa3bd27b0ba2) (ReplayFast.packedGroup 6 0x39e403186e90e164a4c1d5819307d248e4731435383825d0a0bfc3ed1ce639ec27180651cbe07040458063017e0434018802f02b20d0c1a98e6b21ba0964b3386e923a60394734870b0fb60eac0bf85650c4612e473a8611257e18da204c03f05f2494c27a8e7509764f82203c3c51cd10fb6275976c86a70b8c01797528193470c03fc34304b90196018807f1cf60fb403293f91ce50196064807f1cf60bc4733806505da39a400e80d105ce39ac1a591710686487a1a5c26b2ead0196064807f1cf60bc47338065024a39841798e6f05da39a41d581ff05ce39ac86e834b01ca022c05f810d00621cb439791b50e1646c4145817f09be183c1a943ed80fe39ec0948127272d01fe1a580c9024a39840458129024e02fc03f8e6b05c60fb42038409222639ca204ce6700ca138cbb086e8880f032403f8e6b05c6399c0928e6105ca39bc1708e690756049c1e484071ce617644d9440781920394018847887db049473080c900fe39ac1728e6f05c239a41d582e31cce07fc1a580e5017e043401891b50e160a2c0bf860f0c220d4e2b284b91ce901fe0928e61019201fc73382ef1cde0ba473483ab06a636a4017812702520fb41e484091cda101c579440986c6487a1f6c2751cda0d8c12e85f12cf90d4e06480d1254101fe06480d1003a0d4c13597191b5201fc739435fa1ba1764233971686a75d9486e834b024a398404580bf01920394018815908e239cc2ec917f068605b21a5c0c901ca03440928e610252049c0188023005206ec0e18e631cde44244178fa705de39ec6d48e6b1cce11cc73981a1ae2639da064c129024e00c41a5835f06a639ec0648029004605641a580e701d2068473784091cce049473080bf0bb2138c1f68e63037610321f6c0e9105e4d6c1f5c7ff1ea636a21a9c0c90052008c0ac834b01ce03a40d08e6f0812399c03281251cc2022c0948127017e00c41f685f90c1e186473a856706a6211c337861b080639a41a181ff22e21cb439791b50f4a46c4145817707d50d4e0ac81a106a639ba2b3c159024e04a40d08e6f0bf2186473a85d10bea159c73946198c320d4c33745f987da0d2c0d08e6f0252049c9cb95c88acf0324014802302b20d2c07380e9034239bc2048e67024a398405f84df081a06ec731882f26b61ffc35c8da8881b022c8bf83432e0d0fb60d086a71cdd0fae30785af093e4fe420d8e7281930d2c0948127006203241afc4731ce50326014802302b20d2c07380e9034239bc2048e6700ca0494730808b017e043401883eb1cf61764b8c84e31cd65cc47d38da91cc639dc13681bb1cda03248e986c306be4a7c38787db1cea0ea4aae817f0d3e159431b860f09710fae2048e67034239bc3538159080619441af8e6b04d239b21a9c6a306e6100a1a5c1a11cde102473380d3069613ac739974b2e3239ac9608da904da39b41a9929e86970d2c1a8c4eb1ce50d2e73b84091cce5d841a58e692e9607fc00e805f0bb21cd43cd835108360d9e2738e748697135c0d08e6f0812399c0928e61017e0d2c0dd8e6309de13ac4178e7b1ce639dc6d485d90ffe1ae41368e6d06be5a821a5c4d7034239bc2048e6700ca0494730808b017e474c3ed84ef1cf60d2c2728e730bb20d9c307863086cf00bc1db829e86a3034c402975686970494730808b017e135c2048e6700ca13bc73d91b10f2a034c00e8e7509d639cc73b85d9240e5d5a0d0c36709de0d9c0948127272e17e438783672ec2049473081c30812399c0868031005e211c0d08e751bca500c8868e690aca5d020d0c03106ce4fe47399761024a398404580bf038610247338065024e04a442386f10f5217e43bf870f021a00bc20d873f2806193c734869f0d420eac81b83ed0cde05fc1f58351069616742b387fd0e2e10340d0473f80ca0564307849f0aca447c337861b0e7d447e35085909bcb0194307861d0e7f1cfc7344847a7f21d0e95c8e728bf30d9cbb081251cc2070c2048e6700ca022c0948127017e032473b84db09b239cc73a85f526450d9ebb08e7b0bf210247338065024a398404580bf03861d0c8e99175006211d473985d906ce39b41a288471bca5c641368e651cd61e063808da886cf59c42048e670bb201940928e61011602fc0e191d322ea04a4093801d005e0d0c1b38de304a645fc3378e6903f65c64a018e651cd616a4b5d93668e87138c270973a8bf305642fc868f02d917e673d81251cc2070c2048e6700ca022c0948127017e0434018802f0cde16bca018e6903fe0eac2fc828b0c2239d4bb280c90e1e05fc2b2910c8bf3022c05f810d0e8646d438786e902fe138c27085651ce6447c73a4409824a39840458129024e02fc0ac976b06860dd41b783630cde39bc73681c30bf239cc033930b0bee16bc73d9605230a138c734976123a61e049288407081239ac3938e62aec30be473b45f9aed6049c09483750cde00bc2fc825a8c0317e4300866ea43f05640b640bf817e487c73d530b805e096a05fd30b059600bc12c82d91cd20b4c73582df1cde5d84739930b018e030c05f82cb021a00bc1a1836f1cbe096c2e8976f258236a2bb7d2d902ba39c488a88750daa39dc73284832d2d5d86bb08e7509ca5db60188470aec35d8498582cb005e124cbb692db04b55db601885ff27f15dae0178258aec34c2c90f8e7b05b2))))) (q (q (q (ReplayFast.packedGroup 6 0x3df473983e91cf25bfc29895d887d339cc73b83eb1cce5c641f444678902119a236c0232e91119e0de853125ad0fb626d847b24590fae4178e632e4a39d426d92c101064fec04083eb1cd603440698e71003e00843cc879505a611ec12d87db0f66593c2e8920c87d339cc169882f1cc6136c17c83e91cce5c542ec8e6527fe1cd439787830eae18c417d87330eb6183c1508e6f1cd20edc11f43e987d21d5c3ca83eb89b6020c9fd808101a239c400f847b082e096c2e8846a87d320bc7318fd70e66103c7378e6d06ba49aa1a5ce7301a6399c2778e7b2e26020c6d442e9ae4e057a128c2731cca17b49c241ef9dc24e14732803d0212398c73b806101d25cfc0d08e6d04e601d436993892e7a39a4b9491f52e7106861a1836306ba0d941ac8e5f002639ba0c0c02302b214c4b87417f84d64374369807a82f7397c0e2907682cb16a42e7412d837e5d12064c42110b102fe17885ed279901fe171807f1ce6096c2e885ed1cf65d94bb092d880ff0b8c0af4065804600ac00d802d012e39d426f8e730bd64442011c3ed1ce64ae473b80230302398a011c1a12ec20fb4739882f0ffe36a4011879b0db201ea011c3ed1ce6032473387ff0052008c0bd8e7b2c2e39ac0d0882f1b52388c2e880651cbe02fc031812d02ca5d840bf925909de01fc73080312c8211a473a80150aee379c25841a182f639ec0648e67004600a40c08e63105e585c6d4826b1cd506060b2817b1cf605fcbb0812d00ca397c05f810d2b4505eebb0812d07da39cc0328e5f003a06047358e7702f6398c40690f91b5105ee0bd8165004606047358e77025a032473380bf07da39cc2ec8029105e4db43ff8da909ce51f423682671cea1e6473287db056a5c2c318417b9cee0fb473980c91cce1764bb0812d00ca397c05f817b037a398c41783ea83030fb473980c91cce1764bb0812d00ca397c05f971902f606f4731882f034236a20b2c12d0192399c1f68e7300ca397c05f9761030239ec2ec81651cde0b94735911b1ced060609680c91cce019472f80bf021a0bcc1768e6f1cd207141a7921c825b5d841f68e7300ca397c2988e790192399c03f8e61004600a409681bd038a398c737882f0b3210346d48e7b030239dcb898e6b27ea4db20c0c59901a20394882818103dd04b60648e6707da39cc1748e6f025a0b9417582f31cd639a473d808d03fe1764b8c9406825b04b40bf82511cf504b60328e5f0192399c096834305d239bc1f68e7300c602fc0ac86f10f060d2c7c083e91cf50d2e1a185d923f104b60328e5f017e043409642e980ca397c0648e67017e04341a7812d825a0ba473d817f23310ba609680c91cce0fb473980651cbe018c05f85d904a246c48bf87950e5e5c641298e6b002a07ec2358e651cee120c3c0425187da39cc0648e670bb218ac03f8e610062008c0148159011a023c4358e691cea139c2bb84b901ce461c30f92f6825b0324733807f1cc20fb4739803102b20394096808d011e39a473a82ed0aee12e473d85910c3e176497b886a825b04b473580d10192399c0328e5f00c602fc00e91b10e5e094473d82ed1cd20d2c8b8425187da39cc05f85d92e320942096c0c91cce0fb473980651cbe018c05f82e705c239ec73485d9011a45cc6f140c98192019472f812d05de39bc0e29746819304b41748e6905e239ec04680bf05c639ac86e80651cbe018c1778e6f038a1bc43d484670fba1c6c07281590192398c20581c50b12164c0f3446780fe39841f68e730aca15dc4118e74819304b41748e69011a02fc1718e6b21ba019472f806305de39bc0e286f10f520bc473d80e500fe39841f68e73019214c473c85990806441473a85651045032609682e31cd643740328e5f05de39bc0e282e91cd2023405f810d005e0322096c07f1cc204b4018801d004600a4017825904b6179cace440d89de1a9c7d2440389ce302a1afc5d104b505fe03f8e61006200bc046808f1cd239d4274861d053e061c25c417ba5da2094237407f82f639ec03f8e6700ca397c0e0808b07da39cc05f810d2ec239dc26d919906860d3c7c08e6e82f701fc73380651cbe070404583ed1ce6138c0bd835f1cd505ee0bd807f1cce019472f82e51cde0d3cbb0817e82f75d840328e5f00fe399c0bf834f1cde0fb473984e3038202fc045806323a61f6c0bd85d902b20fa6201869f0c6905fe1f68e7309c605fa0bdc3ed1ce6138c0328e5f0382022c05f810d06865d848cc407f805e05ec03f90dd0dee39aa03fc17b07d200bc23382e905de0b8c7348e6f1cd601fc206446782f64c2a1f4c3ed0e8505ee0b883ed1ce601940118029005e05640bd82ef2ec209641a1831b025e143c0bf84d709c6039c73d83538d4e461a0bfc0651cbe070404580bf021a46620bdd7610ba239bc2f385ed02fe0fb47398e7b09c601940b8960f1cbe070404580bf021a00c400e8023005200bc8e185311cf205ec73591d9063656741bd90e70d36157a0bdc0651cbe174473785ed1cf6179c0bf806307da39cc27181c1017e022c8e983530fb600bc2068e6902f60ea414b91850542183c31b83ed1ce6138c0328e5f0382022c03180bf07ba465a0bdc3ed1ce6019472f808b0382043405f91c30a6239e403186e90e160fa40bd8e63032648e2206c3ed1ce6019472f808b0382043405f91c30a62) (ReplayFast.packedGroup 6 0x56e1a7824c80f3019406883e91b5209ac12c8e6680df019407483e900ea36a2009c00b08da397c73783e91b5209c40098e67069e2222009d75b001739bc0378e67002601e47388e7700460234734820d011e39d403280cd2ca23994005834308da397c0e280e907d236a40ad81ff1cd5094e2cc840283ff05748be967882b70fa46d481a11cda09cc41a40798026002c001834308da397c0e2806501d20fa46d48e7709124e1c03b401388da397c0e2806501d203441f48da900c21f748d886cf0f2a39dc009815b1cd639c403c82711cca4fdc9bd8e730ba20fb20adc46d1cbe07141f48da900c2019407487dd0d9e0d0c06980cd0196008c0098e6b02161afc736835906ca02fc73297212c9639ca05fc2052681004e03280e907d236a4030846d1cbe07148d8919f0686008c0ac810903de398c34781a1231e004c7368e61062e5cbc8c1406f868611b472f8e6f038a019407480d307d236a4030945d1b7a09ac7328e6b1cee004603587dd23624664367872f000a00447ff807704a639c424185d10b1639ca035c0651cee11b472f80e907d236a4046800b1cd2057443a91151ce21b547ff406580d639cc275806b1ce60fa46d480bf05d2399c135806508da397c0e28e6f02b201bc9a58e6903fe1b3c8c6917102b625220ffce7700d639cc1f48da9017e0ba4733826b00f24b9473840659cee01940358e7300de02fc1748e67059e0fa46d4826b21ba008c0ac81ff1cd20bec738803f091201e490186cf011e00348c68e75049a13941a1934b0c310bee0358e73084201ac739847100d60d420ffce7700ca01ac73980bf05d2399c16783e91b5209ac86e806102b202340ff8dc326fa46c42e887450fb61b4c03c8e7108424c8c9fc84791cea39ec072861122da0a2c31983dd23fe39ba03cc03f091201e20bdc1bd1cc501960358e7300ca39ec270976280cb02fc1748e67059e43741f48da904d611b40bd8e6f00d639cc0378065221105fe2f5936880d739dc22f80bf05d2399c16783e91b5209ac86e81592e260d2c24184db1cf605fc734809505da039c0358e5f05f620ac17f42fb838a0d9c737417f85d2399c1f48da9017e09ac16784db21ba120c35c85d12e2639ec22f834b03fe0bec73782f306c60d9c72f92af0126025c7308e7508361a9cae4817f0c1e1d043d3828b02ee127a1b3c2f302b207040de8e611cc6024c6e680e686c70ba4733808d09b60fa46d48483017e0b3c13590dd05ff01843ee86cf00f50bee1748e6703fe023426d83e91b5202fc167826b21ba0184011815905f646c4397861b04990bee0118159038a05a472f42e9817e0ba4178949685f301742e6926326810ba673b80bf07d236a40ac82e91ce6136c17c85d10bda17c42f38e7b05a60bec1b3827104ea399473682ff23223c641b186311cde0d6472f860f0cde07143618e7509ce15cc9024367a1ba0fa46d48567006e002401f803d100a39c473287990b9a08143ac91f704750bee1f48da90d9e1e442c642f985d239cc05f82f507d236a40ac937b1cca00f413885670dae1d64b91974b279905d616682fa817f39ac05f81751cce0b8c174c5f305d105d673b8e6b017e01bc0ac836702ea137426c8e7b1cea0b9c04b80e682eb39ac3758e6b02ea135c73482d51cee0be41f48da900c217e404691b10e5e378c1a18367017e01bc01181590bea39d404b80e705ca186630c8e6e8beb39ac0ba84d71cd20b5473b82f907d236a403085f50bf30d9c26b8e6903fe39ac05f806f02ea0564062910b05ca039c3288305012e39ec1508e750c224a0a1b3c3671cd517d6308808d2745135e1f48da909ae099c73285f51cd5135e73580bf00de056426b84eb242d135e73b8e6b017e01bc0ba81591cd236fc39785f909ae13ac07344d79cd2025c44c84d71ce917e6734808d05f20fa46d4806105ce0b9473d8e6f221657fa26bc5e50bd618a473d8611113502fe1b38e7302ea0fa46d481591cee0be424184db0bf239d490387950f6602fc73480952426399c32884f51cf64d7416e84d710ea099c73240bf84fa17e473a8e7307d236a473b848306ce056430f8e670e4a02fc909862911ea39ea30fc17507d236a49038793236a07fc16a86c30ca239ec88591bb05ca47ca30dc3430c330d3cb8445f986ce056404b92131cce39cc1f48da90ca239ec73b82dd09ae09b473682671cca17d416083390472458cb1c85cd09aa53ba2fac2e12841135e1f48da905f25c421b3d47d054205d426b86511cf60adc1608e691cca07f4941861106cd159e241807882eb39dc0ba82e1056e0c120bac2f90ca239ec0ba8e670bb239cc2e893231cea0fa46d48e690ace555c738456789c21224b7d44ed8e521b5a0bace770ba24e2473481590ca239ec16c808d05c64f342768e7307d236a49c28e65007a096c0fc84d700c2008c17c84e71cea106ca3e82a126920f341ea87410e8e46d40c486bd0f521ba47308175104513b617182e888df457c12d42fb85460bea03ed0f700fa5bf2233c2d323610fa61f48e7b08ce39cc42c80210101119e1f48e7b258239acb418e7705f220bc731846d1cbe06f403184db27f6471c7388e6508f6119c8d887951e8a0fb2233c08d112239a413184ec87d7136c0de84810a62119c007919c87d34b0473596831cee0be44178e6308da397c0de806309ba)) (q (ReplayFast.packedGroup 6 0x1962d4806f02ca4f041038055057a01922c6c5ed2cb905d6273817489af135c2c68b2c8c37016c9a884588c3302641528ff48c03264c1c589b88bff10b423845fd803e00bc0a645f985de4a522fac0d12531163659484d7086e2c7a2a6c05b24f9139619e935889af297459444c585520a947f1449f926227dc09b898688db040405c4467820a4f0a22fc1d505de0fea206c3db07c632e2204d26522f21be2203c1110de9100e06580d503e50fa621e950a86d30d54365951886cf047c0c5436580a602d21b1c42d08e90d7e280902f0f8e45621a8c50f0a1a43ca1a5cc1b18510606110818106590bfe34586850c190bee255929c85d316dc037425984b20ba46fa82671f650ba613882631be509667d58df104d63ea2128c04501da065c9ab817c849f0f14529424d805e007411d424baa3e16fa106c58703b21db20ffcc05159e2d947ba8c0683df18ec35441b98c7214ea0d4c63f25110686334823508a2173a0c0d3a70b8105ee11093b282eb108c25c41638a9a27da0adc09709ce4daa0acc1d32a25037e0e983fe819b1994336837a818f038412d40c39ca2122472a40c18932131481740bfa61a5a04310406d80da02fa03fc2ab248e0c9a03dc28320c501e60ec858e80eb00d42db829500df12ac3134065816603448938298804b19ac33183788047047c0d4401381f2119a008c98f29e60f7c1f189a6801b015c767400b801a0d0c0098e6708da397c00580650022459c73297512e1900461f48079002100361f4807900ca042c0098e67001611b472f8065019a032c1f48da9004607bc0378e6f001a39a4ba882d91cca39ec8b382050bfa0da4012400d80de39bc0098e67001a11b472f83e91b5201940748023041a01ac73091e5006e00f473282b52c9101be0328e770026399c006846d1cbe0fa46d4800b018e030c07482df0e0e39ec03a86cf2d5a513a009c01300150036005800d1cce004e16782dd2c8d003600580c707d236a40068e6f05a20b7c7358e771cf601bc0d082511cd9003600580c707d236a4009835d001a575473640798016031c03283e91b52042473582cf05a2399c7378079002609c40068e6480f3002c03281091cd60b4473782cd1cd20b4c73d82cf1cce030c03c8e7300f61b3c0b18181081a39e203dc07b00c901e600582d11cde0b3473482d31cf60b3c733806501a617fc875836906e2541a008c10b00c9002e00592b91ce606e473b400d80ca0344102825b0d1e033406583e91b52008c1ae83691cda4d0413a8e7100fe39aa005c065019a032c1f48da90046002c0068e670022004c1ae836906e239b413a82731cd639941028025817e01fc738401388da397c03280e901a20fa46d4825904be45a473282711cd604242f98e771cc639cc012880c802311b472f801302f6004c06f86d70eb21b3c3c8846d1cbe0704730800b001a399c06080111cd6008c0ac836906e2056c73981ff1cca05d403c8e6882eb0194074817483ff01949ad80d1019a032c0118205017e39c41af83ec82b701942368e5f0382398493d92dd0c010566032801301be1b3c39e846d1cbe0704730800b001a399c06080111cd603440ac93371cd2056c8b48e6482b707f48f040138016003473380c108da397c03280e907d236a4030916b000a00f48cc8e650686004a060c023011a022c7348e6100f30834035d37107aa4cd2006c3e91b5205640608e6503f6019407480d1001600340ad86cf231a09341a1873d00d639ac8f08e69049e11b472f8079266e50d40e08e6082b7030473283e91b5200f4006806501d201d2060c06b1cd60034005846d1cbe019406883e91b52056403c80c1038206f47308e6326b6037c36786d9231a1ed40ad8e732e2639ec7c086a7068610048b8840682b701942368e5f037a398c9ad81c11cc2003406980cd01960fa46d4802302b607fc2048e7083ff0174210803503f2093c2e8858a82b701942368e5f037a398c9ad83e9049636a206fc06508da397c0de8e6300f74d6c07483e91b523ffc03d8e710ffe4b1473940c180d639ac006846d1cbe019407480d307d236a403087dd236245ac48586cf0e5e001c03d824f08ca174423b8e7280f311b472f806501d20fa46d4808d011603047348e6101be1c12035c00d001611b472f806501d20fa46d481091cc606f4382834300220234045971a802311b472f80650212398c0de8e7701d2034c1f48da900c21f748b586cf007e004403d400d801611b472f806501d2034c1f48da900c209ac1338e6b1cca042473b8e63037a01ac3ee91b10d9e1e547ff80791ce200240029199048e2014006406b88da397c03281091cc606f4046808b2e3a01aa03cc06501d2034c1f48da91ffe01dc008ce71090600369728e72801711b472f806501d2034c1f48da900c239bc0e2800d1cd639dc0058e67069e36f40088e6480170034735800b1cde01be1f48da922ce399401e806503de11b472f8e77038a03a403091d92cce083c73485f12e521b4cb21400d80160fa46d4800d04e209ac03c8e65040a399a006c06501d20fa46d4846d1cbe39bc0e2800d28ba399a006c00b07d236a4006803d1cca004e102806501a20962006c46d1cbe39bc0e283e91b52018403280e922d6002c737846d1cbe0194068808d0006003473480131cca081c03c806f0d9e46340ad8f191ccd) (q (ReplayFast.packedGroup 6 0x5b742d4806500de113c14a83bb23c949a62e3866ea4c725e411189d880eb006422b9661030e01d2188c31f0622052a92cc1e113ad492600c92488a77191c29d43f587ea192c35452538b6a59528d1c0190122054c01a90e7088a14a2731d1a31cc50e361c689929e9704740b44e81ab5a05a256cc47f20a91a8e3518ad91d023d2a7a9c2dd1ea5494620b843ea43f0c2c98f4f4f8bb242da70dce0d1fda40e41388e1a915f11fc7ee488f813a0aca428c49309a11c9e393859a909b099c7a74533822e15940be4329a8460ca200cc0190a6520ce3de859f272500664268833282a0064457888f07222142420d21f20190066a0980189067213442088330716214291cc2691c0948de343869ca45b40347f3921f8bb2405290ec64725ed484e1388e1ea41b19bc1e3968aa40f188431382ed2d1539961758e64a40b3ff434d90068923167c2484f0b87e607ba74cc6b116392d9ea2b8b669d2f3a5c74c4ea59d4a06640cb8f0a9d4b002c0ca8ea4a407024c91b4e979d2e066c0ca8e82a3ff1d44afd51f985463ab2051c0a309ed4676ab18ce30a8233523c4c4c3008a11ec20b83ed0f121102007d19d001e4b5a748c089011e3a428d5c08b235547de2b984e72ba547d606a83cb080119ce33b8672a3bf136425f84f30147477c05151f3a1ce14b2572cae523e6338c1c78b04a3e70e341c58b3e95cb2b946278397185147be2808ccaa3cb19bc8f0c50f0a1a00d28ecd1d918b22bac1cb8c2ea3b347645a8838b19fd47661c7838d1615474e8e991d914be0e3c53f51d987160e5c53251d3946229241c68a34a38b1acc58051c38d52164283cc08d011e41e2867c4db09ba136486751bb89ba13e2775c1c51dd520a613988288f3f07342cd44918fca1e7c3f785c10922099c2f051b586ba4faa79fc4651b613cee79d81bb03823cfa79dd4551e75467e2db828f0c45466610183c8a32f13a48e24e318a1e04ba03ed7350be600cc03e80d104b50f0e04a8e3083a307441e196089ea703ac7a951938b3e08842e04fe9a3de1a525b6d1f107012b661a48fe880d301a402696aa95872b0c56c821f04422db28c8c08d059a46c28c6c54713bd460e17b821f049545fe26886ef099945f611094731b591e76280870782e61c1a247c541224a1e74247517981a6038c0f651758b3e4f128b9c4ab25b519361fb864ca2e317fc301516d87aa24d28b5d69f0cd24c428b4c5450a02502a6d6c3911b59454e0b994eaa2a32f5c52c81731795450e4bb911f8d6a260a88dcf451ef33de47285111815a4f52885d26922a23d12877c6b5193143ae15f82c70b9e4c8431350dd84422c2286cc6b10d6631ba643cc91190d432632392daa18f074c0c6507780365a4a831d0132106098c823503787b6242a7ffc0910591242e0b984ff22860eba177c0cd05de242a7f1c05d0b9a47a27d9d1212df13eae07593989f5317942c54f7d8d5e24927b4d4f70f6d3d9e4fd8935026e262a7a2c3db075d3ce6335872c9e331abc50c4ea1ac1244d40c44e7b861605ea73cc73127f6135262dcc5b138939de2e781652cad39d61c2965a9ce71ad467d4e71853e0b22737c5e706f939b6b36852c85b70b6c16b902c8d733e7c76d81970d7139ae8bd82c89113222450a4e69a1c6098417896388657147c79c832a98b7253c1c88984983b307462d4e67820a030a732c6670cda5d52628c1272e9d19ce33c867318a1369e6d38d088d93140436440ed837603b2731c2cf268539860dd960687d703ec1f54e5f89c24d3272ac0fb2dfd394e25396de9ca30e2c7504e4d89ba593a388c1c30e21388e26f94469c4312f4ba6446780d2119a22fc4db25150dbe1b7845e9beb03acb3a4df3832a58fa0e7c0892cdd06460e781909be300b49b14ded80d2588a6f3c31b2b5d3796343926e823306f408c46dd81de1b72561c3231585378eb648f689b9b55fcac04dc3863252da6dfc4212ecd36ee88784d09b53040497145db8202176a0acc57702b1302e02c915281db03b4b734c058296053c02d9326965b0704b474375806205ac1b6837508592ca6152969094bb015c21184cb08ad27de2bb910c931f0bb430e92f8921719946f640c381863944242848108fa393a061c0c31216122c2438e529217431c2468e4c8187030c86448f5a886429a44dc6630cd60d8a44cc145028216c2448c2ef04bd1ffe2cf85430ffd22269c189c88f431e8486c43558d020d523ffc7ff224521d612b8216908f155c295482b8aae05a408e81290a55209688784cc9047182c229480d80ae0dfa405c3f727d520167b796948fff4e4c3de47f1815a1282061c0c321a11f6e283949b24b51f1e09b851e8f37114c22c805709a11e66253844709a51e062c180e68eff1a341bc96af06f91d6eb9582c88eaf43bca7a89f28e8f06c40f847458a4e186a3a1c05b1c411cfe9738dba8e6b5b84216432b86160caa397c22128e60cb2396c37b06fa0bbc237472985de0982392c6650a460cec34e470f97021ad45ca4707893243b430947058b3e51d237bc30d10151bd626d84f48dd7011421f966901411ba611187e10ebe1fc42df46cb80de19a4b3046c38a7e503a35fd2490c4d1ae6ac691928d473f9c804834f1e9119861c589768c7f0bcc0ec86a7253518d60de81e48c6352e42dc9131003e052a30fc59f0cfe198215ec30b1ecd) (ReplayFast.packedGroup 6 0x29440138809079e053c4ec8453139e1e04342843d08220fcc3b681ef0af614fc4ed84fd10661472208c7810d0a532c29e851f0f7a1d342cc83cd1e0e257c208809d24c60aca528c027079e249a4edcd350d9a352a4ebc7f50fd920264dc86b313bd1ff61e580268f0304dc4bc470fa4422c8a361c43d139d14fe6888d2d0d9a349a195d5eb06f5055e00c955a804f009c6548b9302ad009e4ec87fd1012055c528832b0af61c3c3c086090d8614fc27e86b5196a2bfc65985a10cfe516c21989d717020a0c10f8f750fbe1fa43f987510c2e0ac4249802693af0f444ed9281179d1e060ab87fd14a22764195857b17321c3e6578d3f1a5213f43048d3d163a31fc8ff89d6865727643fe880902ae29442bd87810c122e5419586c38d6a32aa195c32b0e1e1ad46538aff19661b0c97d8f74865714fc1e886b5194e2bfc5368bcf087a04dc110832a972b32bc6948d132a5634f427e943d255e31fc3f38c3717d21efc999853d281d20260ab880919522e4e2bd8a5a901329440ab83d50ffa15ec9458b93172a0f4c38786b5195632d45e7860909fa1684141830b196649b433f83d91012452c3fc953297331ad46538cab196a4624a404b9582ae1ff4528857b25162e4c1ea83d316e2182435a8ca7179e32ac6599189087a0c2c27e867f0b3e203a5c9ccaf07a618246948be909fa31fa3c0c0190c763c143c08b710b0a4bfa5b8c63b09560beca2682150cc62a2e17581ee950b02e4081865294c3443c30147818032039406980e30f0129460ab857b0f55276e53683d1179e04dc9968caa93af2e541e88be893ab4c64aa747fd82ae31942bd8bec82af27440ab929a8fe31ad44eb419d8b3e06723bbc39115bd12a635a8b1c833b0c3434092551e89055e4ea81570afe06741eb824b80323c042c092150ca618ec3f89304833b00644d48157033a3c0430486850afe27541e889d9049632b45c98a851a6a2c6c2cf91ff043e460c69b80990c7612a47b481ef09aa194c0ec84590a9a3e9c0c6805d1d2d092e1e886090eee4ccc29e89b909fe257c4a189db0b3e092a3bbc4ff0c121ddc6598c230f9e29b23bbca510eee30ec81b8a8a8eef13fc2cf8a61061a1a0437b87fd0ed21ddc7288f4502e628da530c59f14c22b7c0b98f7523061f7c04c913f25de1342528ca5117322ac45b892a182e6446a4eac19d02ae275494d4c7f861634f458e8c7f1a514a6e4eb86b5137131fe6d6861f8ece187a5f6c6b518fd27564d489d9253214f45f689d4a5330064342857f1e020f4ca65859b036607a425083f703dd2fb630483d517da257c4dc89db128636b4941d3a71ee92fb627f860907aa0f4c5e78b5d17da167c564824b843e0bdc7ba824b0fce02643df932909a93da6333866b062607bc89696369a8f168c9d54cb78c8218320cecd25033a1eaa3ddc29f1dfe0bac35447ab86fe32dc35a8d4086ff1acc3588cae833b1eec0ab8f69253206746a392a11bc61eac3598bcf196a0dfc5c047ab97de2e746a7837f84460a0c3d5843309aa133404c84931e7a4c4c978419da532067495042af8b361284080837f22fe0084886419d87a64a0c4dc817309fe1acc5ce8d4f050612842b580990faa06743a68411055d4a6631d84a90afe11c430682ff252716bcb0a4f698f760f441ea8de3254213fc949928302e604dc7b4914ea5074a0c546529397de1acc5e747bba52632121d7c7bb075d347668e938ca5174b5c658415782ae273a8ffcf75043e0bdc68ed1ff0fd131f600c857f25fd23ce175821523ee59fa0abd29911e6346c68f81571a4631f46548d1d25161824690528b89322c5c2b487d30ec21f8c6d68f7517ca0f445c8415798fa346c342929b03de34840ec925305d64e241fd81571a3b140468c41578b3e1a140f783d91a3a0c1c32c830b17ca4ccc1ce853d06fa055c68c951502e60f4c5414d1da57219fc68c4a5b8d6a3472479d29911e6296c4ea86cd13b9296e21e86850c764a6c0f783d903b2494c13e82eb07f626a494587df0fce296c3aa87bf24e22f9c1d693330cbe14f428c528b887a51d4a1e85c50b3a2c84110862125162fb252dc4ff04fa1f7c3f3913f0eaa1efc2b4856b24e214e424981730a7a085499983d514b523ce3048019190232c469984ff11e6350c95f8d450932168c96e914b03b215a435a87d51a761fe42bf861705064bfc5cb52dd8c563bf295fcd431a66494c13e9389257e19fc69552d78d6a34ea95fc63b0d0a07bc0ec83d9190213fc95f92d725720eb42ce877b0c421f5ca9c52d7860e0c2c5f59333073a14f41be81571a5654540b983d31511494e94e92532c6d4afe1ec8c8118720fec18682eb25721674b1b5299a532329c3598d14a5371db4320868b0b5e4a6cb4e52b98ffa4ad43bb8493075a09f494e52af8b3e0c343409176a5334a64950cd390d6632b294ccd472532349427f843d254232dc65a956328b54a8636686b31a9d4a7e24c845ca5334a64692cd250d6632a294cc63b25321a2c2d7969d0eda4a6e87a91f72d614a666a3843d253232dc65987ff19554a6621e86b31a9a50f43f387bf1bc614e2949c6b318c94a2e18791f70cdd4a26017950ca4db31945e78cb324da32aa941c6b314d90196941866500c94a0e25585a90c4e0efcb304075888a113403a526f814e1342935c45127ba14b2032c019079e)))) (q (q (ReplayFast.packedGroup 6 0x43a604e8eaca1cf027475b4d3b861a34ea626c6770cf23132856c1372729427e5e7931c80f72e2467e807b18e1315635a8c54a04f2e2467e828318e1400e02d814c9dfb04748f84c8381c253222e5c5cb19052ffe33b867517fd3b4e33b86750d66337a6a5c6b30d622e1a6a2d63924f219242584d43aaea053269bc12906f534ce1fb864527d52df62248b7c9a3f048c6864c918b5616b451b472d8cc619ac334872d023a05a407081d5192132ce07092f896fb169c2288b7c995b1acca5392d2992316b412d8024990f24c40f08a12990714843374c8199f6333c66e8cfd197e339c27e8c658b463bf261fc16906f530e6359918a95a751ec5694c178d6a2c325f5c033004208ea066c0cd08dd2f9e2738bce842b08543124bcf8a0e5a9a5cdd4b1159d2e6606794fe972f141c3374b7d8a7e34fa5aec3f701cd2c8e126851096430fbc1f880e6963f00845cc432b862e0caa58dc6ab0d662c4a58cc6ab162528de0a48a36962b163c0e9857895eb19a444c852a95bf0c5c79b832b86565d7a564d69b0a552a2689e859a94c3347c8e84a37828600d24d4c31707e60e042c095eb02d20f24017940292bf04741be42818d6a2c2a13fc27f050123ce657866e871b0e34611838f15fd214627f953123a1201601387772a911fde355870e8fe3087c68e47cf895e18823bbc6ab004e1c3e3598cb8881b1c3c611870f081a3192387cc8707b6324461f456f94c24b6a254c30d053b0a0c2b7419da6fe0a72013c8090d0a009c0ce93d709520fcc3b681ef079e1c3c39c831707e61a14a938507293244c40b483812d2a0dea39cc31703ae074cbaf83808e1f0c5c1f986850aae160487d882b07022014baf44a98e1e06744048685004e1ce411c94cb0aae0f3c4ec895f137207c41cf87770952087c7d69259124d1ce61e5819c8e1f0f340ce45d5872225e20cec9b90fe2175456f802710121a142ab857b0c1243ec1c1819d266626a439c85d70e1e2f9c6558bcf1966329c65a8b8110a20c2c33f87f68e7315ec2ab929907ad1c3e40490fb0706182434285d717ce1ce43e7821f05ee34744c48d4b06161c3a3e7cb5d1cf62e6a39ccac91561175e31d88f2833b202401385570d0a532c56f85d51012009c30485d70af628dc1e98739033a29b46568cb30f9e308a51bc5810af6155c1e982af0b36277631d93030ca51ce64048adf0baa18242eb857b1a6e0f4c0ce895f043e0bdc68e89dc833b28dc58d81730339175e6328c1715ea2df46e48c828bab32c496b8cb115be2e5c58f82f71902202401385570af6182487d8d2b1a66350c93d83830a0219fc544839d04722fac591830b2b621d8c3ae87390e9a1b14ad995fb0baa175c6a2863b204d2a2640480270aae32c43428c3915120f4ca654adf804e20244ec8b1525351f3e0b9911b0f9e1404655419d95fe2b7c58c8b210a02067269bc68503de07641fd82eb24a52c562ab857b07a243ec1c189a91f4e2f9c1258b1497cf2c6c5f38e7b1a6d2c562bd85570c123e9c4d490fb07063b4c185870f164205ec6a5470f8b3e4ec41108b19162a19fc280870f25693e9e3428ed783de07647364ed387a225e2736c63b1e0a31f23fbc2830b424e7424c87f7294249fa69ed0e903160d9c7364d3b850649fa690c5011a4134a6184931e8adf12642808173235215ba691c4eb0bfd092e2bf824a9a4343b49ce48f383de23cc9294d1f82e654ba68dc7df0fe6548261cc57b190234ac61c8d33061a0f6c28081732289346629f852a8eef1ddc4bc4d0f83b232a6a6483fa97d319bca88852109992f962f685e32d512c8e10e821f17d52b2658f8ac915ea2c8c185951a97232e445f284bf097a3b4a5f2d09f09863b5a5c8ced9215a13048504b1d8b020ffa58bd4d90d51296e63f866e8eef0e143bb4851a91a2f3a3fece8107011e06334866d22e110463c08926804f10446548a5b0ffa10446548d1f004e0f3c1e58b17163a18241e68d190af634845c88d1b0b3e3dd43ef9183227e026442890e0963b15ec20880271a3e2a0c58e8d231a1e2f9458b8221195215fc68d84b509322fa45c88239013a0bdc75a90031a4b040c05c4be9879a009a58ecd0f195215ec14886091722348458b859f150f02748c147fd9a4a104620889b88e5f4e9c8c944118822009c7d38d290a7a43ec3048383079e1ff435a8d3b1a7a2c745438be9026e1cba6e4c21f1eea0bdca944d298822009c3fe83cf0d6a34ec5f496cd1a522c7427e82211b914336a3e8df09f4f10443d54019803247ca1e1c01907853d1600c92029d9f00648f24e7580324782605c0191815226600c88988d7f006435f435180320d420adc01902b516c600c85b0835300640d4400d8032003217cc01905f1394600c96509be300648664d3f8032567269ac019260d34b600c93049a4f0064b0b4d1380323b3a688c0192b5132be00c95a498ff0064a6a4c3b80324f7a430c01910c130de00c93c297db006490b4b99803237c25cac01926d92e4e00c934a94a300647d349db803248524e9c01925d107a600c81e89067006488447c1803243ca073c01901cd00d600c80348a7f006487342918522494a208c9b910121a1401384110af614fc18b83f3229607bca88879b899a10943cd453f90121ff45288685299614f44e9878109fa146c3e08767132639d44bc44118ffa) (ReplayFast.packedGroup 6 0x194c33195ed2c6d4e1e8c39086a70b11149f184cc915f3b9c45745df8b3e177a9c1c6692c214df6323868b0bf21aa29b8c507028e5a9a6fcc6b3134d22be9248b96883f37e420f8489115d4d8e6a78d15093234e290bd323248a188285ec4ef0b21180e33486650f0213ac30150b98b5e15ba772d371126936e67728db887c74c8c9b1803307c51b0e4e886c313b1421e3cf81ed0b35339685c8ce5210d42e685c8e45090a42f26f0c451242d3396245847d1c8d306e3598c248b7f03949df45b58b3e177499585be87c716d49ae434b99ca0d2c1f18c1b18d51c3e38786ab2a8d352647a8de115b1312ea1586af171a02746624c19989655f41ee83df183132c66a486af19614dc650b81e113954db68618e4b090643029b5d4671395496692c89b8a6c711e49fc932301ca0852387c70f1aa54d76ad58620a6b758941a28990a6af00c42579672990f321c4e350879c9611fc8604d8d8022421a6bacd8d1ae94d362e6860c979332846d5826d17914bb623f902293cf279c35889ea9dcb4bb4772534b8a4e5882998c2e323b94cb69988daaa5d34ba45aa530780ba4c1a843d087265a11fc24490bea10f42ec722848321713c1e12389309deb36c46d5847f1d1a002c78381971de93c262448483210d3c1e783847f1e114d265248b51168a2b045998b55098f027424c84c6a68700c422c522fada2255271ace352122120c846422b80860aa491796990455336611785cd19b14a4e31c9292a683163432953358b5a173a998ce9704ce2f22996ce4708f63922276c11b09d94bb624684831dc53daeb33858d2c713ca69968e149bc30d246efcddf1ed63ca46f0518da31a151c9765057a0b6415c23d905e90cb219490949019fe23b1c49c44eda1522404720422589da0892996d04109064112994d10f0bd64c32909c6230c4a025c9244ff19fe250bc708826b200d3fc681d92131fe140c602d8d429d7f384481484832049389e75f82671b720a9c7134ebf9fe23afc1539030a6273b1c48e530b80b6116282cd00d090640427b1cb271eab1aac5924e298b9a4c1a70fc2d505ba38a270ece1f1c3a120470c4e1f890a123482c4e17aa8a385c134826d1c69385e70f827520750d1670b83452c6a3d8a1a2c349068a3d9270bcf5520a135e670f905b0906417a56ccad91c2d242e5538d791946242c6c95307aa7e1162982c0310042053297fc5ef0bfd345e3558d16a5f711c406152f1974e2edca738ba49fcb09d4139826d1fc938267058e0f08f6382270bce171c39414e9dd938c9c2f385c23d8e1895b32b64244848320a52b6656c9058a5df11dc0614e2d9c5a11ec71752db81e6079a7b5c48908fe3daa47ac8f525b6514471f52ed942e1514503411b823638fc2408e3a8237121408d52e9966612645a252d5a5aa428a96ec43b283e4f226c6caa3193631644858d8ca5b750e423d8e389a8f4cb427e8683061a351a96bc4eb08e2394c2c452d59c8211fc85452bf8876541493b52b9a02238fc133904490b71cdc13d448f886e123a42ad2d51bfd152642d854910a905162288145262d4abe88684cc9fb33f649d0844b20ca135402a80192db602cc06984b922514a6e2cd84a124c31e7c9304ccf999e150c66e52998fc21fd49e394f92aa916c699f85b11a7d333633a867719bd2fc60138bf0997b32f421e8ccca51b0bc4354528b85ee347232dc559208d147632d851c93ab150c4ea4eff8cce3bfc1e086a899b308d400c4cc999b23322940c44b262d49fe2bb81d3235d01ee359807b1ee73dcc4dc49e593ca15244e7407b80f6498e35989c8a4ab111cae251d9844251b203dc07b0d66264233cc3270cb21a5203dc6b300f619e48ec8695103a1fbc4a089b90c0a271c2d182470bc211944df52218d622c2290bc4491a21485696789bca407007c04051d98d26373490b5027828a050469a4d019dc2597432943b3848e2f7203dc6790d26485490191d90d2a20643ba922124aa498c1e586b314f231c4813807b061a0ecc68081730af6339a936c26b20f5498ea4492038d66495433c92170d2a20643f0938d0d260e949e384330eee480c26a84cd0e62443c47a847b08fe38fa901c7772406557c10f8b82a4ab0f4490a522187a6485290bc38f1281485635989c50cf246fc34a88190fc24e344bb82211281480e580955f15fd47d6a46950f043e2d6a8f9c28318dd47be3558cc6827703ec09d51e587a60f2c53351e1a8ca247a648d311274232447ec51bb925e4f9c4e2442b885614a239cc3f10e71092e2bd824aa28b03f48dd4b2981d62ca2102c2052289450627397589d2303ec8a04d1f8a4a347a414c03d1051399601895c09a93009c6a44c5181163a421e0c3c11cc90dae1b58c50a3531424aa143698d020da28c4c4ef2e6d45c610396488c330bd430c40f981f25cb28a2c01f2bb5450626d928c995b1aac656513b8d662f42898c6650f012f9e5e78be70965278e21d843913c542b633784250a4a58627b9c549137d3a1606b91f4999347bc66442c385864cc26d9c16b2cbe142c2954c8d861242b262fc6b32b290a061408b46983f004484d4b31983e317a55fca47157e02745984bc997923a146d98f72989b19d46264c47988e331c1ed8c8ca237535c5c751098d5a273286dd0db16260e3c61a50f382e645024cad13b132943b635986ab1869)) (q (ReplayFast.packedGroup 6 0xb0e02a82c2855f0f4c1574a918d02091cb178f7494ff4dfc3dd490b87a2175a157c3d1055d0cc61988a910a022a4a1d7d28d00f50abe53f82af0d162a2c7bb8605075e46b403d948b1ad6201421d90c5278e16849d687df0cbe13f43aa9089189e2eac6e78ce2875f1db43458a8b1eee01ec30283d90af63164552890b291e201454d83af043e0bdc9c68d1d0fce324c64787bf24ed0ebe5d3843b075d2a6e66a919d2759242e48589a0952b19a41a885ce94ff0abc345876d03b20fec17280e501a217e4b7786050c8229fc1d295830f02020c4aa8e2b17d609341058c0b2a7600d253fc07b055e1a2c5458f76855f0f4415747078b461c1a532c4ff2aa1277603d96c4932b1ac4574433189fe13f454a4315862a313c33f8c5c862b1a043418d82855f18341578315066a0cc2432d2811fb10cc633585cf089e111c7808d10862b0abc19a8331055e0c54335866d1ed221942e789952ce6108ca18499580f62bec9ee486580f619ac2e78de11dce2202198c2af062a15ec0c7886506620cdca2c899500f6220425493dd0f8227748328dcd061a378c2af938a932b3da41574865855e15ec335886500f6220425493dd13ba173c6f08a650619219633593b102c914deb6e8de102c90abe4328995055e14dcb16807b16e232f24cac8650a6e0abc6ae8bc90262264c03d8cd914fe265472984751b3215646b58a7f00f642a435a87ab1b3a11946bf4a7f80f633dc6198d0519c631dc66a8d471a11265603d8cd91b3201ecb518cd9153e265417b8d610d6a027462b8d9d1d92091c7708eba932b01ec74d499396e2327a432c2af2c5a2f246ae82af0a6e4dc44c9965f0292050c03d863b1ae222bc43286a50d661ac4a448b09170e30b410f86a293274c8cb2f8ee70292050c69a833f172e32442e7934b231a4f2cb518449286235c43528345132626546dc45378c1a14dc1578bc902622a6c03d8d6b297646b48a787b7227e2bec53f915318ed2a6e2d496372bfa17f414b4537855e2f2429b833f1922183229bcc4900f639f2157c2af0c190e363598cc915361f1440c869515ca0e3c1c68d770a6d2a6e3dc87d10a3e15a466549dd96f22e32157cbc915360cfc64889dd0af6157c15749dd9922157c2cd879f13b92a6e6ae8bc92d4636942bd807b2b0627ac9ee84a912de4d1451382f71c623b84af98a9b050630845354a9b9d822a6c8374e31a0fe3b2454dc499153536965e4857b1ade5a1c19f81649abb0cec5e44a9b953602746ae4c6198c23a6a6ccc38b2dad12a62548ac09aef11946184aa5954a2c42630c6b5193231846cf4d7184ba599c10896369adf18ec94e86210cc62a2a69dc0c30f55327e31d85a92c7257f464f4cd980f652f264fd3652b0a0a5a57dc07b15f531866ce91ff1b31312631d85d70cc658dc31084e72caa162401980e1052d2bee5528a9f21de1ad46c58c5725423672254cb4516aa292459f8aef15f612a45994aa5968a2cdc5248aef206e2bea532d5852bba097414e430d95362a3c54b8a6b154a29945538d6f093219fc69d429d96fe0bdc6248c2118c20c3464f8dcf1ef20a72630cc3d188a313c6298c61086e15048794c9f9b264a846d24c21993e308464b8c8b1946091c24c809d2072349475e4b7f95822de65bc8bbb16fe295c9508bb0989335c46248d77166e4a846474bc9979233641d283410af638c49c9824d03e2389431d8b7128b216140c48865293615746b5917100e6474a432c24d10c938c61a0857b045e08d49c995c70c761f3cb3881591c6145c60f88edb208e3c9c7e896f103363c1e78389209793024c015801b0122032c06a825d03da43dc1d28837179220c269dc5a31a7533661d2834119b245c49c9c07b2c5945c630685a9277533661d2834119b22fac832917100f6560c8e385cd0abe378c4ef927b25a945c666c83a506822fac832803102d616ac0108e252c6e45c49b293670abe378c2fa935a99b34e4c66c860d00f6560c1d28341046a157c6f191c708ea0abc22a92d513bd336666c860ca7270e941a093c90b5216dc11d805d00aa13549c953c9874a0d049ddd6372bfa4d9266cc3a519b20d02946c6472d7a53f414693c8a113324ca808c209e1307b40848da90591107e2078d491321103e716841f081e23d2716d0891e1238b2892c46513bd35d69dd85ce98b333fc62c8d74875f2de45bf8a57171a2e745d38bab17620f6c8928173075d49e622785ce951708fc5458c9a9ddb007c05942f385e6580a746d4ef2d4d16d623285b49cef506c21c95489acb39dc2e780931a690a7614e8c9e99374a540f74c5999360f6c62c429d954a360c6c88d65053a2eea687cd0f22952f3e5f393e3179d231634691f106f5220648b8881119222a447d88c5120939f6a5293dc908b351421192788e5321144188e7d1095002e7468eed00150986130872925194f765c68a7f186633146718c7719da12a468453c98b020fea11fd0f1047e1aa29e2c297225a0384072864b23854f0e33793d92ce54f0635989c4a77f14943374567807a159a9ddc42501b54ec63368667240e15ecb4353ab87a615ec15753a3979a02ca9d0cef5106132f634986b10d6646b4a458cdb197a1ffc6795399826243148d692dd29154e0e01684592c25484e9c196e8895f00d425786be8f9f484c04a92490f9e00d29c9c63b0bae) (q (ReplayFast.packedGroup 6 0xa74186450f829234d49df85ce89a70e941a044c7929e0e5c4e2436f8122032cab641a187a606821afc5a91ae90b560488ff105a90d46944915e867f34d476742d59d8e2212151c6b5157506861e581a1067e0abc69981a10d1a0c3c1a893050bfa0a8c12d83d1052e3ddc2f3866f1bc6441c2bd86052732009a151c3d106de06841a885fd055e1a3418782d5055e15740d0868d061e4f2c151918106bd0dbe0d082af0d1a0c3c2c0835f9e960cec1be4351855e0684187814302920d44648833b0efe0abc187868d270a3c0401a82570c190d460d082af1a660c3c1a88641163e0d7c12b8a3701960f44182865286a30684157830f0d1a0d445e781431a660d7c12d803322be148c29283d1266a0dbc26383f9161d131e187833b11890dbe2bf93cb18b10d7e157830f0d1a06840a1833b2ba10d460a48143115e242a16ac297225a0b541c042ef8b5240c40b242d581c23d2a0d0c3cb07a20684263836f0cd215bc157868d061e34ccb1b93ab05aa1db4320835f2e3e0fe412b87f1161e2e5c72986050476520c02a84d285ab068416a836f0cd215bcb1b84c7275654dca5e8c6113950b56157836f0cd234cc346830f05aa0dbc334856f2c6e068426393ab10ca173c21995371ad6288c4ef89fb226e281a115c4d113a6166a0d0c3d106de06842638669055e1a34187822b0c823dbc177835103e235ac1af87f128b201cca0e435f8c82348c97b435186de15ec313860285df068411584c70a5e5504301422b8c0a06861e8860d04560dbc0d082ef06a2237443942ef855e34cc115836f0cd20c3c34681a1172e35ac286850f03e2131c2b79585285a173c12d8051276e0a8c8c08189154506861b78669055e1a3418781a11a660d7c16ad37b06725aa20d0c22b03e2131c1b7856f0a12142c0d08d45031e02ec8c6807305aa22043e042d5834219a404085bb055e0c3c1a182ef042e0b547f895f50a7d0bbe3f88651262508ae306822b055e1a341b786690b023a042bd830f06be08bc17782af061e1a341b786690af608ac19c835f9aea44842e7422b8c1a0abc346836f0cd21604740822b045e0ce4177422b86de068404085bb098e14bc21982af0b0211b4346830f0afe541c699856f0bfe15ec86384fb0e4e08ac1af896f1b5e277c4f58a07141a289c24680c086bf194c31586b30e0d08ae763822b173a2ef45dd8ba517620d7c5d5422b8646264c3fe8ff104b607e411547fd8d662e02115ce351d7e36e4138822b1ba606646f7462797d62c8a2ffc66923ee189a263c56107a21ff4263836f15622fac12685ff14d62fac334856f0a0e1484b5a92ae8bff131c558824d17d60dbc53584c728b20abc2c08ab1049a0624346836f0cd21ff42bf82190ade0c3c29096b5238e17fc01385991dea246c491891d126624bc9458924956318143fe47079376272449289c713821c1c4d34a6b8af614423fec36f098e1ff42af42ef8cd20c3cb5482ef04b51ff6157868d061e142c306822f1a66096c55844c7898e180e157836f262a0abc3b6864106ba180a2fbc3f916b9131e1b78c330c190dbe1e882af0ffa29ac263833906dd131e157830f14d652d434684c7184214ac3fe856f07a217dc56081f11ad634cc3b6864107f22c3c01392d70b065844073879b0ca615dcb98810300e63afc48e8e27123517de157830f0bee1fc2151cd6b03e23fc4b788a571f623f041518fc686df0c3c126877f18920dbc4624c59a5f6009a624c30f0d1a19bc19c8e6e98430abc1878a6b267e1a3433785af098e1ff41e8852b158234cc3b6943107f22c3c2c19673003a48ac0138471174f02040614b0fa232162418280d91be12b0626382af14d6160432687270c82194a558c3392ba12a8e0398c9c94d71ff430644c7898e157a52bcaaf0d662b023f8c2af236a4c52263c5610ffa0abc346830f0a5a1fc498a84c706ba457c9f585f78bee56823f8c20b00ba5032263d3fb0ffa0f44157868d061e1094219860d272e42e4326857b0b324434863865305ea0c1408184d1098e4cb43f886b31546295c5d38a6b1a3a2a9a3f8c3d1149e479453e87f114f1131e9a486b316162abc51a8b01160e131c58747fd95620abc187868d0ffa4cf461083631a761cc4041808109aa033c06981070ca600749e1858885ab07c419196f11e1a3ec47dd82d51f813086157830f0d1a49a2558c7fd055e0c3c346866f0b5a4cf42958ab12b4257343544ab18b920abc2c0857b0b5616a41e8856f221a34cc94d846d0b8e378c3938ab1156720bc2cd4ab19fe22ac2236c46d0b352ac67638ab3156a3b7c55842d585aa011c114488191ba22024c9c6b3155d1ff6157830f0d1a19bc2e385c92c52157a2b7c3d1079615bc157868d047d15be7ad82af0d1a0c3c61086690ade081c9b2912d01c21ff22b7c993055e15bc6104993855e308462485071325312633482af0d1a0c3c9e2802f1aea4c442eb456f8cd23d6c157868d0ade1832619c6690b9e14842af4c218d1a59fcb45864b27d52f26abf9600855f0f2c1574ba794ae087c5514b79907238641318e2e96e318ec34590b8926307c48238fd11db642dc8548f9f032e176449847cf8c761f3a323c5a90d1615be323856e95f7087c67f4ae59a364e32552c6a718f92a7e6628d09093233b254dc20b2579005e20d80171c451926325864901cd) (ReplayFast.packedGroup 6 0xa56699868d07e626a41d3832a851f017cafc868d0e5a5b740b285a908a21124657866f172e14fc4228295051e175a3fec6b121950bbe1d382ee8fe30e9c32347cf89fa58ca3c0c5012c651cb60a4869329c20524349872d1ad61e02396c69318be052435987c1199a15ec34a88190f72332439689bc8f831a4c5ef8d7b0c4e4b4a3c0d36f14ee189c8d6472d8a32146c834813714da10dc53747278d1a07ba383d1f70c411b7607291608d231194339c83916f2382a32bc669204e14b2323c6691e7118de84f931d264e108c5f3406f80de4c5a287c31910e906763478857053643c40ce80e50f010bbe2e7872d2c51028eab991f106ed017e177814900be028c5e383951329028e0a4805f05de0e241c780a285df017c17796d080bf017c34983d500f60594adb84ad8af6143a177c05f02921a4c30286372b6e0f541e7807b07425b740b285a90c760cc46b784510a1e12b42bd858502b2194caf7913d2e624dcc0db85270a8e0bba31bc05f07aa017c349807b2b6e0f3c64f4627826e195c96f86948aa315fc864857b27dd0cc631d963881471ac4568406fa9722f9a02fc07b0d26059402f84470b520cc4920844b2dba154403796c9014501be255944d00de0a3c01a8e750af204ac76793970d21028e0a48693241601ec0b2833100be1544339869510321ee41d0844b08660f341fe8627213615642c9900902ca112c15085a921d636ec84b8ed1008612ec84c84db01e2028a313cc190a7233ba2a8c5a92dc9089e113969910051036b6a8faa86970d2c20684651661017e03d81490d26482c7b583a102ca0cc402f93fb0aa24a3cb1c45518ca2189a271c73125960b221c6d0972132120c71b405f80be154434987fd0719017e19883cd00f616a402f932926fa487202fc07b0aa20594a748e690b52485c890838d0d3e183c0a486930c7615ec3e783a1241615640289013208e42a485b82ef03f6138c02f82dd0bb24a1c31b438d80f6059403d863b071a108c986455180f605942a8870708920e3403d4551866201ec1e6855126fa191a2a8c07b066216a41e685510dba05940a48693242e0e849058f6b2c6e18ec2bd82bf02b21f0236ec5070b52161439385792c122e5a2a8c07b02ca11241c6c63b2caa4c32198c60500f605242a8833100ca0f5a198c07b0d260cc46d085a90c76194cafe911906090cc6198807b029216a40b295fd1ed61a4c90583a1071a1fc431ed18706090e3658d833180f605942a8814907ae16a4afe844b0d26482c1d084332c6e18ec1df930d0ca6124c2658c4d227a1ffc29e869510321d7c3dc87d10c7a0cc40988693189a0e32198cca1066214642b48a928c7b18f45bb851f15c64e94565463d947e14e451d455180f616a40b28f6b02921a4c90583a12dba18f429e85512b0a448436e87fd163653941eb87ff10ca014471547ffabde2a223fec57b1ad51b7603d81650a1e20140a48f6b0d26482c1d087fc8aa318f403d85a902ca052434996dd089211442a886dd0e0f15ec2a3455180f6059431e8f6b02921a4c90583a1100a143c38387f10d263d8c355855116991c1e03d81650292143c402863d0a7a3dac349920b0742166c8438b1b020a38aa287c63b0a1d18f60a4869300f6482c1d081650c7a56147d991210e0e1ffc58d920b07420594b6e83d710ca01442af82ee90cb12bc6898e75077e15e2402c6510a1d1ffe03d81650d2605241d0920b0c7a3ecc3838f6b0a1e19443fecb1b0fe34fec7154707a76e3dac31d850f0af615648b8463d82921a4c03d81650b525b7422484510fe218f436ec50707ae1a4452d463d82921a4c03d87f102ca114422493b71ed6482c1d085a92dba0f5c2878c7f0c7a194438393ef2106404c76d9047216642bc16782630db91fc603d8165276e16a490b8f6b02921a4c90583a12c6e18ec287857b07ae0efc3e0c56112611c9e350930c8e0f1484ac346279c562c6a301c1a12b6d17fe96595a7010915bea3e86528a6f1a4c0d08b1a82931aac0a4450fa61a194ca3e93ee89531a4c0d0835fab862732177ce412026099c138904721061944b6c41498d260684ada40bb81760d7c0a481a105de312c35784a91cee33fa269d5ed2bc902ee0a480bb03420ff41d2958318c6157c6f1909a817702ec3358de10b9d12a61fe8c631d5e4edc80b435f82920684515433fab964022189d10f2525052603d814901760c4c335935d0cce443c949860c829302ec0d083fd00f62f241d285370abe378c60f40bb82920cfc0d09583074a0ff46318a2b003a02ec6258ed0867f0d7c0a484d300f612a4915860d27960cfa254d62102c90d7e0a4814309a50cfe1d2807b17920594b4e855f1bc6201488792d4829305240d083fd074a57e4631958312de2874804821f12a90526302814885df0bbc3578b1115f62e32177cda316ae2efa14ed0f52d39052626981a10d220a740a482ef07fa5a8c0a685fd074a013412e833f18c6560c804903d1c6e099c4aa433f979209741d283fd06be402481e8ed11c6e099c52b95e9054e57b483542ef83421a4414e84d302920bbcac2833f0042016c54a8e8c85df0684348829d09a60bbc0a4c149172e49245e7435f983a30641af86ab087a311a1afcc1d16620d2c3ff8c18861b06846d0429d8c1a134c0d086910a1e0d7c03d93dd095256145bf95dd04ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a72445c5bb23e921464a88395130d1ff639884d48bcf0c3c01480d51d0a30fa012ce850bce00923e0c0e101c6193a3cec3f31e6d1c1e04a8ffe8c7b151c03a83cf00f616ec34995f906561832157cc0b037300cc9a7407583721aac03a8693055e436a0dcd1bf00eb1a4c03a82af00f606e41e887070c7216bca26863c8e0f1a4c2dd860c8c7b16bc31c95fd0c7a194a108c25d2712084235fc27d2d6d01d603a854780f61a4c29dc5bb0c1a129631c928f1eed060e78084ab224e134402b80ad058a0afc32986cb0d7e060c0d4407580ea01ec34985bb111501d60dc807b0a760f5c78085bb00ea1aac2a386392d3a194c252854fa302164203ac50700ea449a29dc7f70d2635ec2a787c0872718ac94c42ef8f0e48420dcc5bb03720f4434981b9034202eca2c86ab195a436c1e5833907fa004476841b983721ff40dc839300f60bbc05d821918360c24359931f198208e4355853b198d0bbe89d81b98d6646fc03d86ab0f3a02ec10c88510d6208e40dc82ef185a0c2498f888519e50bbe03d82390a76086431d919f0e0e08f402c805d0a5a2374184931f19a20bbc66f48dd984e0bbc61441b980f643b4498830903724c7c683485180f61aac05d869317c22f049b7857b04723a9c1d08ac7110a0a445ee8e2522a2063c74f479d94b21e7452c86ab0176086452f8a8106124c7c53d8a7700f614ec11c479d87122482393c6930e4d1c1e334870681771acc05d4727834230e205dc05f01762712254c6ab0951170e04e8eb287d3160432493eb0afe2d7205dc6ab01761a4c25494e0875f1aaca3f40bb81761acc4dd419f8b0239b205dc69301760684afc40bb81761a4c1d783172bf21a341f983e90d661ac49f584ef0e4e1ce43ce936f14ee1db42c48507172e0f34b2b8b8702e2027437482231032170c39687170a7a527c0cf479d81761a342bd873907e64fac18b805f1a7a5254baf82ed13511c9e05d855187e61c9a1f4c3af017657e41f9868d00be154435993eb0c561db40f78cbd0af63324666879d07d23344669970119950fa609b89d507d233823ceca7113aa29ca2a8c3af017657e41f986b317a61db45ea8ccd13a90ebe359879d0aa20ebc4e485a100be269c46e93c70fbe1fa43f28767103a474409888510cee26fa428d6330d2a13eca4e479d8d661e742a883af0d26242c18588512766088451a8993278e1fa43b3961b1605264e21e8b0290a343146698a7d0af610f409b885119d5242e63a8a6718d2168421e813703022bca3cec6b3075e15443558c791a160c2ca1293b28aa31acc1d789890b421a4c4568a5917961aac5f0855116b64dbc2c0857b0afe276c5ea8bd70f3a23be31586528aa32f2c3558be10d264dbc2bd8bd517ae454469043af8d66183c02f869311de0f5c35588e70aa20884498890b075d24c63558c791217237415e43af8c1e239c35883af18dd23be30780bb07ae1ac44738b190d1a18ec0f783f918fa2c222a8cbe126de0ebe2c0863b18f902ee34983af017646fc1c782af21d902ee35980bb075e47bc612807b0d2606845e8822106124c7c4428cc081771acc05d453b8a764a3205dc551075e017c05d82210fe21d8c3f285c511bb10e43bb40bb80f6017c34980bb11171834442cf772cce2dc205dc6930d562f8447783cb07a202ea2a8c3af00f6017c34986ab186a06841d08bc104421ac46168c23087218342a8900a875f0ebc8df8693055e2c6a1d7d1c50d661a4c4428323074201ec02f86ab16261ac4584863b11160ebc30648af856e494a445ca352a1e2abc54290e8910b1acc3498ac7055e2c621d7c3cd075d151e34986b321da2f7c6838547171d2206184917690eb088c04e8eb0886f27a44fa843713b1219649d89871eea2562361c9e30d8521162958ac92cf614a2418c59f1521201628393569007084c77f47f1870e4762287c5b30a1d1dd633491408d832e5c5f446b98d723f4233ac68f17c9195e02991a28c4307048d54251837609422a4c2832701151e1118d288a87168cb81432b96e23d6c7bb42ef8a86189a147ce0708fe4032108c2110c450516b7093e280bf181414a828f07aa0bbc147862100be173c46e865680bf152402f828f06561a3431081452bba0bbc1e78d330536151c3498149074e114404084490656555c28982ef051e0f3c02f868d03262374657856120f2404c72090af20e642a42e38061007a07f420d866f215a294c7938f9f02221b020a2ce651dce051469a8d65172e1124657462185de0a3c1e781490d2635ac34986b10d664dbc6a5922119e631bc10e86751fd11526147832b00be16a43468d33066218ec0f7862107e647dc1ea968a86571a4c6d082efabf2017c1478d3305de14f42a4815685df0cac14795f900be1a4c0a487f10e5a20643ba82ef1a660f3c1ea858127f60e9c401802b005257d412d877f2ace38ac18383d91116380c1d64803889211443468d3302ae32bc29092688fe3017cafc85810d1a0a3c0a486931a6615fc2af8157003600b4065942d279e1fc2396ced30d2912b607891de86570a3c0b295f907aa12b2147c28f052b0524a71428faa6e052402f872d2bf20a3c34985810af60bbc2288295218e0f5c1d3832b012a00a40488f0902963284418432b889211442bf85811a66039c4ed8caf0656194c285835311890cae3468caf24d1) (ReplayFast.packedGroup 6 0x28fc5168a391eae28c2434c47708ea034c77d47db94d611d23bfcdeb1f3a120c7cc45e79daa36d42418ed88b9711d4854428f851e402a2e0c31b2269131eb63896e895319942e0426f9e4a3c8423d8f228287050c4eb84a904de06841c1868f0bcd09be254860704dd12a60a1826f01b2035c06a80cb00520e0c9e694df1d0a182c0d0426f828609bc43443978c16180a0a1c1430c0a09bc4eb81430c1206841cb43258d6a2d1a0a1c9d707a6050a11ac47726d215ba0a1c14313ae12a42ea89d6845f51f49774143864a275c11783830d12050c1878378845f1a2419289d7061e0e0c1a085c90efe5aa48b28a70828726e40a18689061e0d0411782350032172c34e4397898e0e5c0d09484872f0e5c8c544c796a61aac5a8432593ae09bc1c180c7098e2872063c30f0d120c94063830f06820f443ed49d793ae2a22005c00b1b6211ec54acea51efe3a947498ef895235734ad0914a8b5b16b411685ce951309bc62d467d8d1a171c33e4a719a6e19ba532d18128fa16424ebc60b29c10816b32820504b523768c388dc93ab4c8caab84cc93771e741eb49b98d123caa4c9c68d0c7607bc198930d07f20fccb3f84e70ae715cc2c4439595a60e5c1ca8bda91e7275c30a48058b5251323f5c54b1ad91f3e28385a9172e20149358cae8f8f096c944846e8f6f111c2278cae8cfb1144290844911e509ce68984d084df0a5413782730bab06849b544ff9dde0a0c3ef8ae506df1d543158ee924e109d67b7915e84e75384137c26f0052006c01585bb070609cc13a940d13a909d63448f2b09fd09ce13780cb003643dc06c80d701aa024401680290056024c34485bb07063dc413a827302d21a742ab847108b205442ea860904b6033413281cb036e4e82139c2750b7609bc7b880cb003643dc06a80910052024c33e815103ea0dbc5388e9704e636aa33ec26f09ff3b9c06c80d50b1109d641b826f8d1216ec1c182750d3a155c1378609064909be27f827507061a2434e85570a7a182454a85d5087609bc1ea867d12fe26ec4c3467d84420e443f592cf284d09be27f827507061a2434e8557152a175421d860904de14f454493af0fbe19f453883cf0f6e15ec54847b78f6e1f0e35789768f6f0e444e389bf134e167c33d87ce8cfb10ec9d787e70f7e087c3e392bf12fd13fe1c1868904ea1a742ab86090a7a251c4a18951087650f43ef87c328762522137c3830d1209d434e85570b761824192826f0cfa13fc2eac5d5137113fe27f853d087614643de87b70fca1f0c54987eb12fe564c4c347eb8722464c4e3467d870616ec34482750d3a155c3048325152a09ba192c3d10fd509be1c1868904ea182434e85570a7a16ec5588a65064a009c21d85190f7a1f9433e8fa707aa09ba33ec993265e2ad2192c38304ea1a243048ab114ca1a7429e8a9312862544548843b0b3e19f428c83250f6e2b343e19592956b2b54a228abc95630e0c344869d1547155c4a344ff89fe13f44ff4a9592fa0e444de4a9392962604542c39113812a06538891a94e7009c65c49bba4ee119433f8a808bfb1ad45ee440d8d6a2c0a13ac5fd07a217f45428a73079a34cc1ea860903e249ec20689bb12fe0f540f88a730b76009c4bb898723c211943d0897b1cf237ec13982751f5e0b047e249bb8c1216ec0138391138e269c4df859f0f420c2c4dd91691cf227042c2858313b6039c056810a881b29cc20686b5158d10361ea96f10c1207c4539894924f616ec01382a112a224fc536859f08ca1e841858e7922d237ec4a5840d0b0a160c75180ad01cd19f633d867d16792a464ab956f13192a0624887bc9327264c10f8223159a2b2c52b8ad49327264c1108b6116d2295c5b14993956e2af452b8ab492bf2e6ca58821f16c91fae18783d306f20d043edc24d0eff57448b2937b06f603840b445fd8fd617f42dd83830efe3c644e145fd870617f4344855b0d3917f635a85fc8eff18241878d3312be09349bd877e8bfb17f43f5886507a61a2430485bb221226fc4928993079649ec3ef89a7152244fc89987db13812196392894c8fd717f43048a730b7608e45408a89150a009c93d8a9307220bdc4bf898710ca19fc2cf84650fbe40043f592c128821782549c5bb04722a462dd8027137e264c4e3867f0fbe167c3d084650fd626ec2f0826d1cf2382a544c95d07222562542ca730d6a4422540c72514e725344e18391130529c64928391123d17f61c182190c1217f44afc14326291c9635a894082870c3c344869d0ab6031e06381430e4a457cae845fd8b7629c21bcc5fd018f031cae6895f2ba1031e1bd8379018e3d2a538c88b14df1ad45b34a6d929a25244a889430f422512066c689019a0dda137c93b128e246c4a18953026e4b72132c26504dd10f64a2843d128d09be7f292391c010996137826504e6384a4cac995127208844ac4a6ba97236fa462c02f06322312407d4b9235112de9f184b68b6b088c2da45c18cd219b4b5445398fc24cba192c4ff101e14e419287bd0fca1702533c0ab07ad296e24c92b506162f7a52bc43b226d1e8621c87a122e928ee2a0950293f75b0467149f5a03a407c2418e088f3b1a343ce49e9a80a14a24ecc68d1e16175a4ead2bb26292656111951c932725744a08f75138d24c634683f315bd242e05584a091bb46bc8bf43138626)) (q (ReplayFast.packedGroup 6 0x19a4335812e96af149c6864b51803e4ab25a6c08d252d2d1e5a38b4d1bfa12046ff4b4d890612147f04b479fba37ec2468fde967b123424290be964738746bc4b1fa16a390c24190aa963715942c34b19848e0e14a4382f723ad2c4e1ce818e95ff2bfc6554b03850653c48e84afd85ee2bf257fcb0315fe182c6954b0f903208649cf4b038d6634ba57fc5bb004e34c43578caa95fb08747444afb87e61aa257aca6f096d2b9675f8ae3ad4a12342408e0a8cc325cc330893a95b7381455fd001090a401a326c57f0b0219340734ab782e6476a15ac3a711e908ce32882b52c7108b6119822d00692ab61cf8689074d2a760a194d2868f39fc1a3834f1d7510be63f83c8840f10bc0f7868503420cc43b6868d21c6139c31d85a9012e2a7410391ed0ca657f415a8b9525ce458c11b89431f16595402c949b0b0a15ec2ac8d6b074205bc039834512412a7621785a90c76222c0f7868503421db434684e72646173c02f93ef0af6482c1d0856109da277a44ccb3f0a8a2d2a445c88b0b9e4b2c329488b8e02194a217c76d012e53bc0198031084610c421785cf0c16139ca6e81a12be216141e689db111634cc9bd956691170684190866f0d42194a416c60b2b6d1dde6a68d530c5a353a2f8c3d307a251a22decee10be24cc229fc2f10bda5a5227fc1431792560a25bc88b2a1e2f6c10e8b88888b020c04080cf045300740b741d58b1a08a20cec2651c55051e1ce9314815f2a7403d868f07a60f5422283cf0d262a7403d81430b7608e41d3819d1fe602bc35886b31a9647cc86240af953a01ec2dd80af028e08e434983a7079e06740ea86ab0d66050c7f9911b0c8215ecb4395591391075603d81430b7614b498b900b0cda12dc33a95590d661ddc21c8cc2828f2a7403d8143068616ec0c98693028e0f541e781ab036a06c411c83a7279606742228e071fe63ab47c18fad09fe164c4168f491e9607548c090090e223ff227fc07b0d261ac43598da11a964dbc8628b0909fe31ba222c6b3111507560ea8f4a85370f3c14d40af953a02bc2838ee7261201ec29f8d3f088a5712057c0af0a7f19a42ce8f0115ea2264296843307aa14f454e807b02860f4c2de87e90fca1d9c40e86950d66196433b888b064e2f52057cf01015e4c2431e8d3f088a46a40da84d4815f2a742dd866d015e3c0431e853f04ae2ab4a88921a955b02bc780853f2b220f3c0ce92c70a1d2a761e7863d0d1e0f54189496d9b22314c1238b44928725b44a18a9d0c7656da54ec3cf26ce194a545d095209609b47224a89a8fa594a4ead2ff08f125b61e795e69287182c963472f8e5e36b2495d27b189e317461e846515de0f441d0920b12561834622896d13aa40344a18a4d84ce098c71d92cb20f927566278c5d08ca0f4490583a115de25b480685ad04ba410413382631c764b0483e496d858e173476a909d0986429a495caef18ba30f4627846507a20e84905860d12560b0471285cd20fa41043fe826b1c7524ae61e8c4f07a20e849058aef0c0a317423289d50c0a403449589439a024102495c26704c638ec83e92cb0ff90e4e1c9865285f341dcb36925d05f1240606880cf07f52376346859090cb136425e88268f130fb43c991bd2586087c3c446f588f61bd2426c03f00ee5b2c0798fb88e534a2410543db87b61ca4426826316f214c46ec484d9c1614c46eb4729907209c4135943287b70f6c2988f47109a376a226cadb15f90cbe35a8b12845f391c2408e48845317e48a5418f874a18241e9818f01aa0f2c06b83fb005205ac015825d019607b419d8728831f0ce41e9822f074a063c9e593fb0d3614ba0c7c3a50d3608a41178ae3074a2adc19d83cb0a5e4c7434c818f089a0f44295853f1a0250145458586831f14bcaab931d079607c4b36925d031e0974197886507a24edc5568ff112850cbe12e852f03e238741978a3307a24eda197c92b153908a61d2822f07a2155c6d9927b15c6030c3cf90870b3610cc06880d30202042434c825f06760f2c99283fb0b22194c5458ef30c564a6c1978db91fe208a47638abf08ba54f455c432f8186530470e832f127224fc49e894512963d5c4a9432f9c1a0cbc6d7848510710cbe4b38961093225b2117c3d315c60cec1e583d1045e1cc4041820101024fec06880cf020e041400f801d04be0a5c0c4800b065e1d5c2ad8ec720ae2934516824714a90cbe9fd83a50d362a22117c3d107962b8c55b88dd0eae156c1978235045e0e9434c927d003e015c12e886515162404556d1810ca24d4c8a5486587fa00449b6422f8ab61d5c1e583a5045e2ab451f886491bb0e9434d83d115c60e9455b832f15ca166c8bc85f528d20734558865313a6237431d857b09412b9693d8453018523762cd91790bea2034a3484d10f3e194c46e84ab0c9d2b8e55b89e1804e278256fcaff0d5e2c9a569d6671dc20b22565c01d26852b0606880cf07f6549a55bc60b07492ad6357894084533fc41144aad87fa2ab2558c0c30d320d8a556c01119c92a262cd908724f6399a538cee3204a0aa48464a6b85ca452a432cff110c9291e2408e3287b72de48004229864635e471a8ebf1b724db416782a9008608a455783db155924ae2a2892a9287250c4a489511e7e246a51fc8912cba452a51cc6b5129928ce6d58a95090636c24ebca471466) (q (ReplayFast.packedGroup 6 0x126c8214009a41a40b2002c23d066e3c5a001c0bf207e001482380091c2a00e475d81011f6a41142ca81032066018403180e9019e032c086904109b601e482482d3228a0fac95387af1ea2000c01d803d01f21f740b68f171fce40f40dd811d06e63e242128c0b0aea008a03cd045021a410426d80391d76001482380091c2a04047da81032066018c08f9535000604b403c903c825b018407c8a4a823f411401c8ebb000a411c0808fb50b2a040c81980e90daa1c8403c812d207901e606986a70b3601e2086cbe5017f001482380091c2a00e475d81011f6a41142ca81032066018c5cd884d0db21ed48a2886520925da48214039821a40fc01c80cb01a6034405f8fb5172a40cc0048e15000a411c03190451bea4e3c36786d905420aa415287870f6a3f9c81691b325f24124307861d1c42410a086c0390196034c06880bf1f6a2e5481980091c2a0316031886f271d00e606580d301a202fc7da8b952066002470a8039000a411c0319045097612fc2619043207e598c30780c5209213741698df50d9e1e8c31986ad254d031625d9045097e410c261903f08462d847c496630c1e47dc06580d301a202fc7da8b952066002470a806318364f64816866f059a0a9435080c505122fa43a040c587520eac179903c817f002470a8039000a411c03190450b2a54d436886d50db246f439087b501da3e2405f903f018a12ec25f8a72818b018c82280e9019e1c3405084f31e2e136439540bf8012385400290470072018ca9a86d90f6a1b448de90450b2a033c2618fbf10ca1c345e74045823e3c5a004c005208e018c82280e9019e03fc0828ebb1f6a1654004903f098601140c9819b032e3c5c7c4811f06ce410c2b284d905de126a022c0ff1d764114004903f0986001482381051f6a165403180e91f7e1b8437287210f6a13cc06292648013002482080d308422752004c0ff1d7604147da8005208e4114022903f001212ec25f904308465a1c5b085651f12065c0dd80bf02fa043408b91f11ea102fe38987b51ca9002682284db020a3ed407f8ebb000a411c03180cf1d221ecc3d887950f4a46f43868f17017e00242348531177502fe07f8ebb020a3ed43868f1701d2033c05081df0326065c2b283671f1101160828fb501fe3aec031904501d2130c0228e910f661ec43ca878d237a5004928963b01423d442898f170326224a002cc1f208202fc75d83ed0bbe40fc82284c3020e40cc0318005209239343d891bd08c50016033904509b6130c0a6903d000a0d4a0a6c1051f6a041c819808901f21b6c2314005808a4114261841709b6019c0318565029a3e242bb904309361e9c3c68005177e11020a6c045208a130c0828fb5020e40cc03180e9032e447412886eb05a204340888513207a3c5c31f804d0299177e9fd83ec800b04147da904509b6018c07480cf1732461c2c9856509e61ec438587a5237a077c711870d000a410c78b8577023e3bf47c48f3b02f90fb605f8ebb208a307c820806301a603440658e150dae3ed45ca8b7118420fb45f5903e87db086406580d301a23ed45ca9033208a00e40318417184e1b7c37287950f1a1ed422f83ed0882393433f85df26564cba613c599007203a4050819303e1308ea1b86d8984340cc7f3856723c63c4a5f5c5cd004e3e925b8c4bb017e3aec82284bf2086130c81f96630196034c0688c1f20821b5c7da8b951de63e9236bcebb1c2a411426d806301d22fac38f87b3254640fc36b84f301da12ec25f8f8914e75a2482146d78b2e41120efc0e9019e1c340508e23179d02fe60f904100c6411407480ff020638545cd903f00ae02fc2b3807700763c5c2938b71015a38a205fd045183e41045cd903f09b6018c07486cf0dae1b643ac87b509ea13e425d859300ae04047da8103206603fc82284db00ce018c07488cb207a308482480bf208629742e6805f0c16067459240bf85a61e4403384932cee4bac05f85d103be3f5cb058a730b9a0672610c6a71731232e20588cb01f12e6e07f8e152082018c074803f00ee1b3c36c86d30f6a41140808fb5020640cc26d806700c603a4b2c84f92086164c0ac8f89011606ec07c8013232240f48248b9b2059307e06992ff24f521be15082a9054a3f9c816805d10dd306e25d84c3232e108c81f4beb80c62fa63698df497cf082c72845679c2a06742b38fe697cb40fc5e9c0d325c92f3e78b872b823e410a031cbcf02fe412482284dd179e03a406980cf258a443c81f904308e2122404784bd0062008470a9101020e03fc0b48fb520663aec7a8846305a6018c0de872a979f4114794904108f64fec81f4b9b8c3a0f04b8f939727e50a160288463097612fc8218423050a11542938f1688c73c4c8e38fe6850b2e6c23185cd1fcd047e0c981971f12047c1424bc79f163e224c7d38f1e260a841528fe7131e40b25dfc5bb004d2eee7a58f509737115c3a184bb0e1a3c5a5c7c685252a1aa2525c7af14952db63468b6c825f45e42fa8f45244a04ba00bc08f002d2e362bc94051ce92e065c983c323852dfe16284d0895f061c257451d8f7e14724ccc143133225241c589be96f303cc92b4b3d8c16009a117d36d167a08ba3fbc69303421fda5bbd05f212209ac72d4411882227425b8c5cd08a50f6e1ed8ff096d32ccc5fc821d17492d862bb965496bb) (ReplayFast.packedGroup 6 0x40fc07b803d001a164c00092e32c323aec2118df520861b6425f975c824300f4006859300c65b2c8fd8826807b00f409081ab1f1105368168b29206504860d88fb527963854090903f001a164c076871f0da637d4096d2c51e5104ae0e086fd0e121f748c7935505960f841a183a907f640f2090c001234a064c70a8fa3208903166fa80eb2551027e0868e148027000400982d1209220cc81e4063800212ec26183651d7500f60da8eba801b003401e8fb4801b003481f8063013e4112031c06324b2249a031c001234a3854006903f032641140da8fa31d750036006806300b6031207fc5c72ae90036031811d1ea203fc820805b001a156c823400d800214c457f8485001903fe02d806323d203fc80195570b4e55d43438d6b0cb503fe07f806300b647a42e384212aea17bc23a40ff80c6016c38140c58e06400a031c0ff20824b140868e15208a018c82380ff208240fc99380c5023f5b2c36c87b510ca02a2086c001234903fe0319047208a02fe24080bf15fd03162ca8fb509d6441205fc5311dfa3d42031c0bf0976018a05fd0450a4e40fc04f85130002469470a803f2d961b443c59251087e410420c80a9a21e410a04fc001091201ae8d28e1480c7149c81f90450a2600040319041234a443c70a9043091200fcb6584bd083201aa031c527207e411423d806280d750a436840638002273c2618ebb00a60d941ea80b6808b533c4ff403d800207340fa4039829e052c0918528804706cc7da400da1ee3852004cf71055d001e07896f50141001626e8d272091000e04180018006018c82280e900723ed403c8001207e001c70a884d007e1b3c36886d50e1246f4390800d1f1200147df81e303ca3aec2c98103223240cc2b2840b02fa40f408b806a800b000481f80630072001c70a884d0db21ed436a872100063ed403c904501d2002475d81032066001488c8593228a079c824840b06a640f2002c0091d7600e47da800d1f12065478b805300060484000903f000e2e6c0318e15109a1b3c3c38005208a032c2b2849b208610a4688814a801b000481f80630072001c70a884d0d9e1e1c0028003208a033c095818b1f16008a004c001207e018c01c80071c2a21343678787000a3ed40019045019e065c0068f89208604ac0c585650935001e00280391f6a000c06780ff1d76001c0cb819b1f123c5cb04804d0621001e000903f208a03fc75d84c3020e40cc002800300723ed403c80631f7e1b6c37287090f6a3934824800706d607441a98f510a663e22003d04501fe3aec000903f1f7e1b8439081072066000c01c8fb500f203a4911903c800b000481f80391f6a018c8228193000a041c07f90331d76130c7df915d0dca1ed472690490c7e40f42058ca6800b00147c48193000240fc00180391f6a01e4031904501d23854426803f1f461b3c36a81e31d761c24390810303ca40cc2c9840b223240f42b2836b02fa045c7a840058326000481f800300723ed403c866b0cce19b4031904501d203440028e1500c221347d186d31d76040c5cd80a9015640cc90693e1205a410c26c9190800b064c000903f00723ed4031904501d2041c07f90331d76130c7df80090dc61b943ac87b51c9a412431f903d08160bf2000c00300723ed403c8063208a03a40028e15020e03fc02890331d7602240009047258a410403384db000e00f49e58f17036e0104004809f0db6232c3ee903d05a618fc824403d80723ed40028e1500a203fc75d8001208e001c08390330006018c82280cf01a200f41b581d11ea23e249008284807b40cc7da920f2079001e00180cf0326065c0cd8f891e2e4b34293912a8003001470a80ff1d76041c819800300723ed403c8063208a03a40678595007a064c0cb800d1f12410c004960909b212b41d483c70002001c121902c807b001470a80ff1d76000c01c8fb500f2411493287230f6a00f402284210846410482184bf1d2100f682280391f6a000c03c92650e3a46f42ca80051c2a03fc75d8107206603a483880a1007a12fc211904280f306fc0de903d00d70dac7a8404581fe3aec00186670cda032c02180411fce3c5c0908dec801b066c022400580723ed403c8f51037a01c40308003208a03a4962904109b61b5c0818057206600143699191205a084c035808f0116410c7c4812b001901ae001807100723ed496290410dae040c819806100f23d440de904509b603a402b80050da6464481682130cda02fc81e801320920f048c4812b00d50016038800300c6411407480770ace00ec10485cd000902fe03880391f6a4b1482086d7020640cc82284db00f23d440de806100c6102c07c86cf0e36159c96d85cd0b26009c5cc40798006049c8f84039807240fc06580d301a22e5481980cf13a63aec0828e150006199c3368063208a37d4367873d018a12ec25f904308462d84a778f890c1e00f440d81991e2e048402d80351816084c7f3933b205900f600180d101960a8415482a51fce40b4104805d18fe0a5a01cc0cb01a603445ca9033019e274c75d81051c2a000c333866d00c6411407484c300723e247d1938f03320a841548f171fce048402c8c0b24b610542dd943e8073033c06880d313a63aec82284c301962e5481981051c2a018c004938e804715940114009800619ac333866d01a20a8415280088047)))) (q (q (ReplayFast.packedGroup 6 0x1b643da86d300ce14f4047800103ae004c0dd8079037e3e2481e8125267220cc1b99049084a174c01a81f90d6e044c08a87cb0a09004e048800f2086137c033808f00021f74165801301ce40cc2779049169a40b405484f480c3018c025c00f208600f4820841b207e018402587b1208a03ecb2c4061a07e003c821803d2082137c0028f170b26411407d84bd001a13cc70a87b1237a1c34020404b800a3c5c024800f2086411401fc78b0f4a12f424d84410aca16ec0138586807b00f493d86090ac1005658a8586801f005475d800f1f6a008e002806b1e2d0056062800f1f6a008c82284bb002a40fc01f8f89011606ec025806109ce025c00082cb01ce076481e82df05b60b4482490330c3a0ae4776829880c3003c7da803f1f1206ec04584e70046411425d8015207e025c0009449079e012c16580e703b240f416f82db2092014e30e90f0809711ec26d806701f61b9a01fc1ad000215dc7c5809f218d008e27380c5007e008c70a403fa08a136c00a903f082e019c025800f1f6a03ec0028f170092124cb6592d90d9e1e44384845f0cfe00fc2c981591f12022c08881bb032a20840be924b0d6e4384280830b0b4a44e201fd045002a40fcb6586d50e42136c033800f1f6a03ec04b80051e2e000401f80e70596014c7c4857716c2164425a8031004210c432480df25fa02da029c08b037606545bc404b802a40fc23d80c4804723f41ea960c801f41140628015207e014c70a96cb0db21ed436980f700c2012c75d800f000202847a88f85004607240b6801d1f12022c05881c3207a139c0ad83f71f4902c626d8015207e025c00091b10596039c2749049169a0b4c81686f5206602a625d93728143136c0078015207e014c70a96cb0da603dc03080010b3205640ad8f890596022c0e091b080a70104025c0051e2e014c129800e802b003c0028f17002a3aec003819b03323ed41298f88804704947c2401580ae000426580b507aa2cd2007c0a1001e3aec01180b1000a3c5c82384cb207e145c82284870a5e00547c48a83000a3c5c000819524863ed2011c0051e2e003c75d80a1099640fc822852f097600547c481110002012c05981930152008a025c0051e2e411c28b8049090e012c02a8e151fce5b2c368878b0ede110c09e82232a95028627380051e2e00547c48111001e3aec8238001014240fc05f80b9016e58340c980211c2a1be420384b10de602f42b29272817f001478b80a1207e012427380151f120444045800f1d76411c00082a1017e00840258055096253bc70a8fe70aca183c030848b1cc23ed40ad82cb051a40b40fe82870e821af420b80c5a21e410205fc00f1d7600049bc40a9800a3c5c82380151f1204440dd8409208902860078ebb00022cd41ea92e2802b003c75d80010aee074c00a81931f16063404fc01d079a02ca00ad045208e003c75d84e70aee4fc481f8487000a3c5c28b804903a6000404b80e7013e3d4408786f90de61bec39e87910f1e500482090f5250a12ec21f80150142431c0d28fb50b2a04ea050c60f05960ea4149828b2059027e0e9857709ce025c0008125032205ac59094de801f001478b800f1f6a01ae0cd8006801f001478b800f00a73e240cc8006801f000c70a9047221e410424280eb208a001c0c9963d1ea214c426d80010aee056c86382cb001e07141dc903c80831cc475d4007a08a03c40028f170082001c820910f208612fc26c80a10db61b943c387b509ee4b142c9910f2086411481f849b0aca49ec275820d0b11001e82280051e2e010426d8053207e130c23d800680a7018c82280f1000a3c5c0208e151f4640fc0358df5018a1b3c36c84bb097e1c243da9043012e443c82084db09f2164c0ac96871f1215946f980531f6901ae8228e151f4604b481f406380020212029c0051e2e066408886cf0da21c248de817d000a3c5c0cc8001038640f42738c3714a2053201ed2c5007900fe0028f1703ae07340e98f511f6a3e240ca8634807b40fc2c990450006047c70a400dad9647ec4324005a08a043470a80050246410405f903f024213742fd9048800b02fc81f80a9208e0004002848b00d500160a98f89000a027c7da80bf207e00f40068593000200fc36a872101da3aec02994bf07a2052a002c0bf207e02a401e8001039a411403191a11c2a00140908ebb09ba52fc1b2904907a20b1c1e181af13d2195a0a9c0bf015200f47b781550a520f2c0a7403f807e54d2091c0bf207e02a4823803d001a164c23e81530a2614a409181ab1ea214c42aa87cd0f221bf4b208b2d178e410a0d5c153017e02a4294812323e1054e01e800103563aeca5f81d11ea204741e8815283a302a482380bf207e11f42988afe835741140549047017e40fc23e803d001a164c00084db00c603c409084f31c2a1ecc400879528023d4205fd045258a410405480bf208d00160549047091a37d436c87b50daa1c8436891bd01d600f4006859309e6137426c904920863e2c04b898f1f1240cc07680051f6902a60d581d1015240fc29384211b765862054d045035600048d28e150242136405441d1800200f41b281ab03a2149c41241d1800200f4a5f83d1029d06ae000800d007a469470a85932082411479484db01ee048481f8527035612ec27987b30da637d4b4b8ebb1fce0b1ca5f41ab8242) (ReplayFast.packedGroup 6 0x3ab2034cca1019201a440340f99f923eb47de8f411f863a741a782631cc5005e07680168027265400940f3902203265b381e1096d005e05f83cd079e13448bf80d10206194c0798641002e340412d820f07e61a3413a83c8802f0f3405f80f1079e0f2c268917f0202040c07986530c8215ec31584cd019203a402b84330d8e02642b284bb171a05c40c38f6f0d421a9c1de84250cde00d42ce81f901f203f408682590ce6019c8dd801713124ddc22e808d09be388c3d4810f0de20b3412282d72069043e0ed81dd17b1005e03382650442060409a8133002e38347f6410d8502043438b87e3287904360868ac725e62b42086c10f25e62aec0868b3a821f2abc0868b0481fb03f45168a43147a28bc086c67f0b6a009a07ec25901fa29e453e8a592d662db452f40fda376460c48e40f981f2291453d8aa12306295207cc0f504b203e467d8bdd1a065acc5b68c3081f307845da91831b2d03d660b8b4881e713442668057017e0f3407883cf22fe040c32980eb0bda2e340c385e91ede0ef443040f18956484c36582e90c4a12bc0c2926f035103b600d8ee7270503ae2688bcd22fd03167638e9a817f0f3c1db83bb017e12ac1df971f079a215c25384a3012a0f2c06280eb05c253345ca918123ce00bc9bf84d505fe163c2cd87430aae13fc1d39567194201ec49a40eb8956128cb8f86531eda4e5c33782ff0dd903161db83bb017e12acb8f83cd10ae129c25183cb018a0384067857d03ae07348c0829926fe007c239845921ee03b43068dc301d503b634486970d321d5c9ad40c5817e12acb8f83cd094e128c06282e105da194a075d4e100f60e84263819d051e2c92062c0950532007c9bf80c50d424b22062c0e70ca6040c22c84d4817f0efc2bc85070cca0eec3cd40bd86e211ba05ccd6b1e4d02c60a18062815302a477989890ca618ac3208987016a25e43058985016225fa05bc3f3062e4662058c5a30cfe11942ee92990fd902a605480b112e602dc3048987127628fc123839f000502de05889730152262c31e89850c0a24ec77083a3130e091c00140b5a946262a058d1431a6620fc2c0857f01ce276c0818109127625dc26884d50b3615ec97084330a7a25fc4c085510a020cac3598979130e262c8ac867f08ca182c3e48491130902a60a18660814b25f44c3897f12f2558452b40a18d6a27ca04fca9708ca2a3203cd125140d01aea3e918117d901361c1804d013e01e4035813f127a05ac1a2406b813e01e41c1806b0796013422680a11c9647541a2893c8143027c03c838300d60f2c026844d20a2029484280a12b162502052c38300d6013404f8079014a49341a28add0d5e2bc2052cbc9009a0e0c03583cb089a027c191807920a23f540528edd1f561b543b880a9068a0e6a054c38300d6113404f8edd25a24e4441e82a12302059a052d1b72966406c15082251051028607a82cf249a068c7b290191f41013603c809f009a02941e5838300d60042026c04d21f202a41c1809f00f247541a288bb00d630d445c83cb182a468419180b107ca0f9c05a903b20be03f41cc84d909b6137482e80a120b502d645d88b9064609a47e3909101f60e6426c84db09ba423c84680a1aed20282058d05104d24212054c09f00f20e0c0548e1723425892054d1cf0796027c03c838300d60044052d05104da392a04fc38300d6027a050d06104d2424a04fc07700c501e61c184ff268248dc770407787960ff2035d0fb0342482a031d4d30cc10186b188e42807f1234802403b959a087c5b1401392d2261410e894e801b53845a58cf71b3e2edc64c8afd1819001e5118851093e058c793400598c63f22001d045001e410c003903f0832001478b80031c2a00ec24496cb001a1b442c9803e800f4b1400380131f6a008c00280011f0a00a40948127025d001e0c980131f6a001c0354023a082004c7da80011ea200f40118531208e48f40c98731000e3aea020c4ef0d4e5722011d041001e410c20d8f510046018402086ff0ede46f4b20803d000a3c5c087806700263ed40478001234e3f9c02386bb00c6064c09c821b014a01ae0d98eba80c7004c7da81cd000207cc2cc90450902411a020c00f208641047a880230836137c01e80051e2e043c033808f0002058459695d706863e2481e91a71fce011c020849d0f4e1af40fe93372059010600080931066003c307804080c3001478b800f2086106c26f80010f261e5c3d29115093a058459695d70c1e0d0c7c4903d012620cc020d3b5049e10141e286a514fd00f670a80231e52001478b803b001e410c82084df208a03dc611807680473d4482284bb001e410c0098fb5097e12f475d903f00ae36a42ed81931f12008c07b924f1c29008e0028f17001e410c82084df00ce004c7da808f039a493c70a8f29007601dc09586ce8027003c821801309be4104270817f2091004e0099047000a3c5c82285950046385401d92a68047008c0204013807a004c01180411e51012e39980f90ea5004e0028f1700c2385401d80f300ee1b643da86cf0e121bf4369804b001e410c01e904109be019c047904500463aec02b80631ea2043c0de815d0fba004c0e981d91f1240f41f0924a80c7012c0118ebb00ae02448228aff007a4104007904309be106c0028f1700c2385401d80f300ee1b3c3c8846b0cfe)) (q (ReplayFast.packedGroup 6 0x3ae053810901d603b492140f18bce1dfc0cc8dc481db029c0848083039613fc30280652b6e0f540d881b3034e1aa49f5947d0b3249ec2bd86651dc24b842958de32b3103ae32880a7814e194a064c25f27125252053c0652b6e191432180a700be16044e980ea814f56dc3218645034213fc03280a7079e07a41ea88c9116a22a448b88eb15fa227a053c6052b6e19140d084ff014e040408283a70192173c99a84d527b2096c5c8819d16650326adb80a70202190c03280c901d715ec9ea40c980ca289c30295b7248a068405383a7020a288c31584ff0b4616642bd84ed15fe3454b818d38814f56dc2c081ec80cb019405340bda3361352032c0bd00ca16a4afe913c80cb029c2d495fd1baa019205ec5a9056e578a032c0650b3613542258078814f182c05340658c160194053cef32b6d027e0a1923080f3182c2af407189fe173447a8339074d0196038910f00f216a4af780a70c16181432896d929c258e49b980bd00be173c511842308aa0adc89e947d0ffe019429383a70aee06dc650800312aa027c5268840817b1944b1c823323d5029e03880a70c1616a432892fd0ffe47dc935855e814f007c32884d3056e58e203cc3cb0ca258e430581a126ce017c9b540718ca24c32032c5a909624fbc12482330b9d018e9368e368083029c26a401794462cfc2328b24801f005c1e683cb0472003c2e684cc801f018c00b83cd079608e40329163012e128c4fb971f0b921814305800f062e19bc3468b990b1e32cc020400fa9c201ec7128cd90742288c4ee8247001d018e1e68017079e0f2c11c80650af6173430284d500aa4e8a020cb212929005e00b8065002e0f3c1e583cd0082018c302807b0c16288c1d094e10aee01c466c89dd048e340400140718af603aa031c017008201ec1e786050796182ca7083a11446018c03886690cc616ac03c964d08ea000c05f895480e3181403d860b14460e84a7093110b9e10cc223844f08ea01c405e80bf0006438c12f889101ae10ba05fc267108102f62198aef16aa2c9456b8b370b460c2451d8b3e80e301c42c6865100063f4c5778b2514922b5c59b811b1919018e00b8605008201ec1e5860b14460e84a7083cd00c63c0492a84751a0202f42e7844f249e203463f80611f0210bc26884a32e3e589c33740bd80f2171c3fe806080c70f2c00b804100f60f3c30294e10742288c031927b017e005c3cc80410c0a02f42e7844f111617fc7c086450d423c04268842f2e3e51da05fcdf71bd636d471d8197013d02f62e384d480c7005c302807b00c6288a03ccf811d29018e1e68017079e1b1c302927b00f238ea020c017079e18141e583cd00c6010407592a50f39010600b80bd089e49547808063062e050c1a1860507960f3425d84a3264627dc265971f017e182c2e385ff0cde03241db804106c20dcc5908653000603a495880ed01e240ac7c18fad1d5a04647a440f184ce36f47b182dd163d03b671d8ddd1bd638fc70f84db0c41032621786ed0ca653348c0802f2acd02fe18b83f30d1a1aa4a63842e817b005c92a8f010c0a0f3426685cf266a135425189f70cc61ce405e80d1179a0a64b7540bd9642039c74a949505c2194a031c017079e18141e583cd2712018c05e86051ede02fc068917e817f11bc34680ea817b005c1e78605079a52541f980ea80c74e2412489f72e3e52541f780bc802f02fc0788017094e27dcb8f806301920c5ca4a837107de59f405e40c9ae3e16f49a0406996b22b14555822315d5018e1e583cd00c612dc034857b14dd01a61e68063079612dc3578ac316a62ee410e8c0e80c70f2c05f80f1079a0f3c00b84a713ee5c7c0348063292a0fcc07c84d501920c5c30693970ca64ac46d081430976164c2cd8743074e3eb47c18ead1e1e06ec29a40c9862e1a24a4c86090b72007c93e8d730c62211a031c0f9017e03c400b83cb094e27dc07684d500c63e041e4842f063e01443288f8102d60322031c0f909aa02fc07880170796129c4fb807b00d25c7c25183cd079e03b432992cb01ee15ec07e8109021a1a941da866f1f52043c03187431d2e02a4499892f12425acc48d4063a1f6018c8098a171f5a1654808410f87421a6c5728026821b53b41e440fd81ce4acca4893d681ef194c1e680f72aba4aca07bc0f909aa194c9658069017e03c400b83cb094e27dc24983cd079e03b41e4842f063e016c07e81091d2e0e7c0b58a8101ed03f6333830709aa194c965816b01fa0e0ca70869d24763a5c54040fd81ee0e8407e86090d365b8c5728cb081ef1a8c7c1901120123fcc80a8f491c0e045c07b84dd1dd503f61d086090d365b8c57280fc81f301a405f80f1002e129c4fb83cd021a03e40878653020608a49f2410f9f020f2418f816e821b005c05f80f1094e27dc25180ed062e52541f98b21179a029c081850f0d1e3b3c2f1865281f30f3405f80f1002e0f2c25389f701f2040c95983c9060e0e7c35189a1133a25cc05893b281fb03f4357960b20a632d207ecb9f17e2546c6a840f9879a0f3c36383cb0ca63e04064c39f0d46067449e4069817e03c400b83cb094e27dcb8f84a3079a0f3c07683a901c215f42c281d903ae07348c09495079201ec333866b063a4774329864f0c1253841d084c700d21b1c4034069801e03e403488111f0640247f98ffd0e22) (q (ReplayFast.packedGroup 6 0x15ec58e412982861802093c14329a1049604a82d482471604552412180ba38a208fc5490eb9046e56f8b3d164a3d54593802700023a6208cd56918ad045e1fc89da81df41647034049844616841858283239a4aac42e87630eba01243a687f90eaa3cf4afd86150c2e49c4077819909820b7c27081c323290456141814323a22c0c1b7875c821f3c9434d8f34821b088417b86e910b503ee21c82211b821fc207bd1c72796051a076c2210a7103660d083a081af06849b740a9a622017a052c0a70152035c4c280a72946262c052914281af00044c1860b21c902d6a4c83f3062e07dc0948b6c814f1f0c4c640a5814e25e405a80a512b2035c7d38988814b1a142e8897b22ea0a843f387ad0fbe1fcc21c857b130203644c489d92996155c05240d98d0a20fc9ce86cd093225d44be944b27ae155c0ab891e81af20fc054857f12f625e421c857b13024a7c3158653229607644ed40c189e213249de9174817b41d44c440a78c12261a04dc01f0eb50006416857b000101c6208849f08ca27ba032d46f137900f649389d10c4e25e2000c065007a035c04d860b0c0a49ec00085810f820f4432994e10182288caa4810f13f5000600090bd0136181407680d70182182c51183d101ed0006302860b0136035c053807100ca15fc0d089db0ca634b435086a700020e9c46295a1014500060d094e100f60e84b2e800112da288c18a892b0b36091c29e8b3316aa2cfc00b86c88137182c06c80d7007a029c03284ff01f618142c08a23021a04543228d2d0d421a9c0748a0d014e27ac03280a70342181451181170a0231944c4891512262d545de821d05ee0464870856b092a125c0b8811b0ec61d3444782ad05662a9c25f84c101360f3c05e817702f209fa08dc1a100ca262410e946d2b620c9c4d08ca3060e5d7c4d44119843a01943e987d50ec21d34ad8888f19460f3c5534117aaa635646be8b3f180236145d58c650b46197c30993d32989045606c80fb034213fc01e80a700ca537408a9553074e42c208ac065014e00f406c80fb0c0a288c08681a109fe04542d181172e062d145d88c0915fa5ae464b954d18a5045e2d181a116662fe45d28afd2d72322caa68c44822b03ec302927b00ca00f406c8a23034213fc6a7810f88ca0e9c855410d9a1233b46718543198903ee0328a650c0a03b43e0865281db42f432940d98d2656dc032807b0c0a029c02f869301ae15fc2c081a11a66039c9bd80d927e6030432940d9a5ce559a06bc0d901aa164430581a10c0a006c01580a701ae57d411b811481af036406a85910c160684a7080d70c0a029c038806501da04541e68219021d03b606c80d50b22068430280a700e20f3408d40d781b203542c8860b034200ac30280cb003603b4353823700e253841e680d70056096c06a802900ca045cab3807a807b182c07d80d70056036406a85910c0a096c016862b08e2032c00d90f70052025404980650342046408696ed2e9e0e8403d88bd29c200f44888247113d046607d81192bea03ec06c80d50b22068408c8605014e01c4a70811b8582017c08b411981f6036406a85910c0a006c015862b014e01c4032860b0342045410c8237079a043e1ea81a129c2045c03d93eb07b21acc0874117805a036423880910126244448288ff11ee22d48b688c90a0211947478a60822b035c015825b005a036423880cb003643dc02f891111fe227c34888f681f7045431588ef0182182c3028a23014e0194a6e807124f6045c34f857f0b0206844ed94e10b3603ec2ec80032cca3404171867d040903eea70862b0c0a288c053807100ca164c8538fcd214a433c07d808f153e04641e795f320da0b643088e5f16d6244c6c98b5519462ef43c1821d1ef647043784119811e03ec6928ed5097e359c47c8a8f0c5e076c91f41178c56181493d811511de03043058a23014e0194a6e877713f6119453283d1056e538483690a50c22369a08ac62b11de03043058605014e01c403292a503420f4c3bb927b25820f441e5833b1a4a2aa48638a328183029c02f82c1014e017c38082c300ca1a4c038947d00f6460446e86050b9a0304973916308ea04543548afb2bc2166c1eb81b71816148c288411580ca01ec0a180a70d2653741d38114818306842c840bd9946322c64980c1192d029e03880650b3620b4125857b0c16068405391290abd029e124910c80e3029c2e680bd00e104565c888f51a2d044e6428d4f173a2fbc59281118b46577a038c60b2b6e182c053807104620f340888653058e04541d3817f0c16538405391fd0b9a086447a8b9102262bfa08ac0650af656f2089cd1517c631ec4f286771fd101c605381110ca648a48fe85cd0c16019441681a10c861914a7091632be2466c42c83a700e22e4468a88f100f607a44dd41118222029c03285cd23fa194416182c128fa4ac4305882d03421aa49f594e122c62ab4238807b172223d468a4111814e01942e691fd05824ac43059409040e1664061870e821f230c43e88d7239622b2053c60b014d03f62d188f30bb903e603080bf000503de07b80650b2251f427383cd16fe369c2d189fb01f235a46ca8ca50a02296a07cc5a30c5a33bcb81941a81ef19ec33f8d8881db1814032862b1a5a3c0402f8a23122e23ec482854311fd03ae2d585ce814f03ac1d385f1014d) (ReplayFast.packedGroup 6 0x417a01cc0010c1900661ea81f10b3200641ea81f100720114297852b0cca19b4284850b210e4e1c8f880cb00da08b4078812303ed03c61ea83d100f60e7c0d180a5026a289c50e96b31345011600c83d503e20f440008814807300641ea83cd07a218dc98e93270896205200cc3d50bea45e40f883cd07a20064773857d172a16644e982c9263a0a7c0178c0480330f541e691790bea065c0f883d10332011425080bb0072155c27f916d02c205dc0848019004211c404182b4803304240f680d503e2155c27f9179220203c400c94b902e503c627f802f0066052c23883a701e105de0f8855709fe45e42fa82c9053e007c019910102e711c415a4039808a06641ea85f503e20f341e890870072042400f8e70808b0f549278199079a45e42fa819703e24b8425080bb0b26144c972817308c2155c0c8908702120b248c2813502ee0f6c59180451c1905ce1ea84a1079a068c27f916d034205ca0d1c5571e664e1a0d0c4ed0aae149c078916c82e74d8c6428d3902e63e6a0ccc3d50bea45e40e689d2832f3d140e381091cd506460e4945f2d09061e10e8ba882fb1acc7b941799a5a039c35482e50ca505de7f8867307b6154c3e687912c82386a0b1c2e714d5057620e8e3e82771a6c00140f783422c4c09d91c7034204ec304815d01ee0f2c0c18ef3088a1cc44178b3d27f64f2c040808307a60d0400e8021019e034c48083d11cf219b440192cd08f2506400589212ce61a8c4eb81790006098c7ac415d8342480c548413b87a60684305860903220f2c09d8a3f03060574799818702c505760d086850c1606441e590fb030605f429083d102ba05dc0ce417d832205f44f98187033a10320c8c3cb0342182487d8b3d032223d40a18a3f030659c420f859911ea050cb3881f1083d06460d0818d8c1249ea0c2d12f13e505f60d0860924f6144c0d0860b0c121a140be83cb030a060c0c38a3f02a5061e0d0860b07a24c1a0c2c30f0a9a4d7c0a341838ca2452c1728b8e82fb06843048b3d11ea050c51f860b21f614f4b388d491332267c52b899c82f30e2c492417780ba496a0b7d38d1311058e0ce815c827f00ac00d8236827b04fc0b789b1134e1ad435789af136e058409e8b130c1226b44d981631e6626aa09ec16f1362058409a80a5027a08844d592bf135904f609e89b102df05bc30589b482df1ac400089ae827b04f409fcdf9136904f60528177136e16ec42589a70d6a26bc2ab813f0c1249ec0b0813d002608e40b741778d5e269a01cc0390a5d05ae0b0816b064618244b58135132a05dc4b283230b7608e4304823508ca05bc34d900c82ef050c1c3895a82df2acc572416b864602c40b583d5027b16ec09e85570c120c8c0b088450fb61994336869d026a2acc110816d95ca0be4558413d8aae1824780859b04960f5409e416b87aa04d40b082210b7605b422989e30646053c0b58f211e221a6c8e38f2f1b961234796416b8c1205840b689e30646485424f872f079a05aa0b6c135079a08840b5830b276605b449489f9137a3e9c0c189fd156e27c20b6c22108760af20b5c9ab124610ec0b3c13704420cb40c0851d0ec905864f0860b1011055e110961e82ab1b0c9e84153833a04d20a6c05b2972052c07f94a8827f155c34281571a66532a09ac16702ee04d429e814d0d3a0e0c0b08155129e04fc21e8947128a057405288370b3e1c143ef87e70fd21efc3b383290a2a5bdca38893d12821abc35a8957129a34cc0ab414d82c205544a7813f087a251c0ae80a50ce21a1c3448951129224f42cf84fd110104fe0b38155129e18244a8859f02c22524536867f027e058409a853d0c1225440aa894f023629b44a48465128a057448d81790fb624e4009823908da170a09ac167026a05844a2815d02aa253c0b5891b2dee18244a88a6d02a6053449c8013047211b4873416b9292059c0aa894f02c218244a88a6d0b3e19fc09f4135826a05840aa894f02d610f44a3851f0f7a1f940ae80a526364e520b5c16b02ba0e9c0b5838302c225140ae815502de05e4009416b82d605840b6860902cf059c4aa416d82aa253c09a860d02a63c9a0b5c16b026b057409a416b82ce25540b0894502d605b40bcc155129e05340bbc60912a105be0ae80a5065a4e9c0aa894f0b8a10e408d416d82ba053c0aa881512362514052894f1272004cb51809d1d6e149c08d843910e905ae0b3895502c20574052815507aa004c19687630ff2250449c894502aa253c35a86af129a255c2bd83cf0d0a252c49f85d7273a254a0b3c6b3128105864a081610d6625520b0c9411d0e1c944a6824b02ba055411c80130e4a25344a4894f0c12254411a811b1cf22b8c52b8aa315c905761e981610c1205720b0c951023605844a38155129e25240b1c54114ad058629b894112aa2c4c0b089b9147105864aa893d1626250408d8609129225442328e871e6628fcb38927b03e25bc47a18fcd06923eda0aec53712a90556000860b245d054e2ab8a6c829b252425d85d1029a046c8ba8a6d0fbe15ec7d3913f129640bc4a9414d956a255a09fc3d500020f3c1e9893f014a004c4a08135239a1d74357963312ae14042bd894a827b17d48bc8fa5039a16445ca9087045612acad3413b8c1204e61ce80c6826b050cabc413387222bf2097ce2515a504b633186468257))))) (q (q (q (ReplayFast.packedGroup 6 0x2e20dfcc4f180203c459f415981ee02c20a3c68907e6154439c952681430284665412781ee0e7a024c0491395023605281350746084407840498d5e1ad45158a170092067c02486b5142e1abc515824b0d5e28ac35a8a170afe16043578a2b0d6a285c2bd89eb011a268c0008a1d144e16840248a0d0baa029443989db0ca618aca928a06811b289c02486b5142e000450e86af145615ec50688731a6616042bf80e713b6194c315911113d64a7c21c89de8093014c35a8a17000228743578a2b0baa0294093886d12de131c0468a270b4251e44d1808f009204f2047c3a71261023635a8a170baa00042638a1d0d5e28ac2bd8a0d014a023450385510a02268c184868323722214511408d8d5e28ac35a8a170af6283450385010baa00042638a1d014a049c09e832b0616473430f8a2281170f3c09e4089866258ac1db8206810f053c0f88ee5037d01fe68a8d392e06353a035cf4f2151014e02986b3028e021c43d808f0002237c03f88ab00d622ec0ac8089011a3cf4923950880d7014c03581cf00fe22ac0a3808f0002237c045808d0aa2067c46081e71145073e03f88ab011e000446f808710f623940fa815987aa228a0a3c053028622ec1c7888c811f023c029408780a6022c046807f1156021c0ac81cf255623040a388e50aa201aa0a3c1db114601fc455805303ea051a0edc07f11560234043808b039e4aac10241cf80fe22ac10988db0002237c110888c82b3064c0298075028f237c000808f8d62236a043c05302860e2445d407f80a603dc035c6ab11d9014e4278053039e20ea029c83500a601ac03f884280d7029407b815880a721c4305808700a601ac111821d112d021e029821910e21a2404380f7073a0c3c0a393330c16182404786b5112a155c1bc408f843e023a029c8710112023402980f70c161824435808f0b3e1d2a047c6af121d014e0298089011a221c17b806b055616ec3a7871903b501ae443808903fa21aca9688b080a721c40f986090646073c11c808b011e0224046886b00d63aac75a8e8327123aa40298eb90bb24c8c7594053877e014a035c323039e08e4043808f011a1b1c1048ff927123fb441a806b1c1908260e780870d8e297499181c710a507ce35a800110c501fe1c283090112023417b821d00fd073e0f9808b011e073c3ec856d10bd073e0e780f7079a1df409e8f4d0149073e43b81f30412022c04786af079a073c468877b0fae15c2104c6af11a908161e688c083e708940f9857b040a0f344d7420583e60f3410441f3840a021c42781f3110615ec35a887e83e708144278871042608a41168909264a04c410d808b03e6442c0a188be845b15ec43142298426022c044822501ee15ec4c1871513e50896102887684370f4445b42138d6a213a102c69f27fa21c4043808b01121abc43d88db079a0f4446088ab1e9a1dec38c9301119e52b499241db810e22ac0ed88b10002260a0fec60910e1073e4608f4d07a222aa043c087039e1d243aa81fd079e231a0e7c08707aa229c0e788e90112000448693b9113907f6474808b011a3d341d888b301ee24620e7c08711d21ad4483408783fa021a0acc6af10ed01ae081806a810f0f3c04393fd0409021e0ac821307aa1a14045808d0436073c112914b03de5c7c04381431f1e1cc46f4914b039e19148f3808d01163e347ca86092d2a4c8c7c38f9104d6120c08d408781ee05140e7808704521614a7780ab1a5908a6a8896e1221908960ac83d50426086c0e782250d4e0764273868501ee021c2c482292cae02ac0bc42298eea022c046866f0452050c1ab8f8e845302340458f972dc217e47c38de510d64c8c2ec8f90844b084c1ea815904361a9c046808b1f2e188c045808d0b5e16dc43593231f221764ae68f868437139c342823f0c3a452c0ec85732cfd05660ac821387aa084c0d6821b07aa1a14045808f011a3e4c11f82eb042a023c045808d1f260f54342863b047d086e1ea86850116023c046821b1f2607bc11f421b87aa06b4109c685011e02240468ec518a208fc109914b14a63db490342138d0a0224047808d1d8a3144127967e84131ad4460420591b61abc48441fd87aa0f4c0fe88ab1142022400088b10c1221ac2cf9183110d07f61e78089011a20ec4248f4d0ef21d3479e800110cd07d6044808d0ff507ce9878f4c83cf088c95541e58d6a357a0f1c3d10499077e03a811507aa352a08accf90d6218f407b898304461a4c87f81df0d1a1acc53b811503de15441ec89af239a0c2c3ae931f0eaa33cc35f83ac822b236446d80f713060f3c67a89af0b420126024811483bf0a842dd819300ea050c3588cf901ee260c5b386e9103205f40eec1430d2a19e432a93a883b74bd443c41d195ca2c8c13182671fe2291c339400587fa00120e5d4e10742288c5c88b3317f203c462241c793ea382424492ec838b23d40b041c1962229240f08b4a837f3d9c78141bb930647344d741afa0fa425c2058fcc817f0e9c2764061817e01820d5c0f707ad06a6133901e834b096c9bd933480e7120403941a386ba13b2089c113144506867b78ac9246a14aa0ccc68506c5065e812902108f640a20c8c5cd26bd061e225814c82ef4fec9e5852e807705dc01d8bfc82ef08840c341739d4e13920a5cea726b103c612383870005011686890d70bb2) (ReplayFast.packedGroup 6 0x2a631d80c70152201402f40b386621814000899321c658ac991863b0d2603dca7183a1000642a485b85d9000d02a6b1585a901ee031c02f8165016602a41e784cb1de657f489e84d3230200bc1ff8151036d031e4a18330816749e402f4097a2c64b9c288406d9912189c5344053a38e4fec2e7404b8d62012c0a186b319b619dc86f869480971acc0a180012bf203dc0be86950e5a19dc3b688d319ba2f540918b850446077201ac053009500960f08097004a03dcaa487f7004b01b419c806d073a0f441e983cb023a031c01281c7061e03dc000860d0d1e4a4c01a84d5025a194c6088e5d02060e04059801d23e104b62f186c10abd04760638ab3004a071c06140c780da0e74186406d804a050c0e3806d11e9025e304860b018d01b68e39315279600940e3814311e900d61e980bb0091009601286050271009609c868f00da071c18780f7006a025c98a805b023a1534292866f004a16c204bc139025a178c0e781c700da04e41ce830f0d1e109409685e30b5e4fec07b81e3012e297425984b9040a003c1e983d10ca64b44a348a332855078e0368139025a178c33495eb01ee194c1e885790a9d04b6036959723e100d619c805d0d1e0c3c212867503c652bc096803482730e5c09c860c80db078403642058b66109c51b854c81bb037412d412d80ba00aca06406d861e03dc096868f28d60dec12b8e8500da10941a083d300b628dc6a180350b4e2b2a036c2570d1e0c3c036819116fa078a096c30f025a08141bd412d8c0604b4187868906fa57348b283d3003e0d0499985271a85071e0e3830f085a08163448602838f071c0f0c39d0c05071e6db830f038e216423c81cf87a215ba0e3d1130bca17cc6f3958f2b9e51aa0c5c57f170104a60df8a22809b013467140b78c0a288c07b8c01167e01346c0917d2205013600096be8017002c1c7804901620134005838b0c1227140b089c7241220c41e8895c813700046d0404d80160e3c3058048801704a4005818b0d3e2a74053400b89fe002c1e5804c80170e0c0a18731010620bc9fd93cb238e080406783d3039e002c490404d87a202dc02682650316266434f814307fa51f430484770022267c23281c6809b062c04d804d0aae1a7c0f0860924f6050c1fe8d8c816f026c02685570d2e18240a183831c4a0974b26801f041e0f4c94493e9068101360c5869f02860ff41c1869d0cca1a1c02685292aae0044117404d87061a7434386671332050c05b8541009a0d040f081ffa4f6030a0f0c3d10241071e723826d2099062e0a1818b0161026e54e80a50136050c0c5c0f71349026e356809a816f050c4cb409b8286266a01fc6af141d009e2dd80f7013608e4304895f03162d0c04d818b15722c1c01f869f2bea4604a3e8027021a0bd434285bb0b3e02849978ae70fd2050c69987510ece5cc415691cd04fa2bdc93d8551016e071c565850b0b81062e01f869f013657d48c0947d004e0434342927b031605e40838a8501dd062e342869b02f2041c572410d81ee029201fc09b0d3e009c07b85bb0c1204345eb8b6503162f140a1823912be07fc56787e905ee1cec01f827a831703dc04d895f013603dc0868b6517ae062c99787e90e76422c567410d821a03dc04d895f0316078499787e90ece16ec11c8a93073e54247fe8c2b05ee2b9a0fac2f708ca4002086c1f50a7a1a7c013860901ee026c4af81e1028649ec2dd82391382252c17b8abf021907d607b809b12be07840a185bb047248144e082f71295078604d89668317182407b8c0701361a7c01380f70b7633a45d7822304722d0c1c8810d05ee00fe01f9204828f19fc2da40a18446518a04dc09b04961a141088147014207640f740a181360f54125818b01361a7c1258211028e07340678609004e0284aab8159010a0784281869b168d07864e081e11411028604d83d504960844050814701c603dc40784b90999028634f809b049608440a381cd004e03dc0ac80a1087607d44c18167168107d634f8027087603dc2a581f503c22f5c0b38b0683eb3f2c34d8fda83172a6435a8a74828f026c0a380d31be2139c5bf416d8d3623d20a3c24b0b11026e04d82a101ee05ac052409b8316549c34f802701ee026c1cf83570c12086c34f80f7073e051c3428a93004e16ec93d8213044207d41028ef30d364b040b6418b8d3e009c34280f7041a084c04d8a93073e062c10d8147044208140fac7e90ece47340fa8c6c84372fec4c18c070f422fca109cb3916822cac3d08b4284135d54944829e8137026c0ec869f004e1824342809b02b2082451f8003039a033c07b914b24f616040e981d70ca20f54041841f0a06053497196f114663c1a104c60907f207ca0c5c0e103de0a441fc8c9a8137026c4578ef2813716ec0ac94dd01361a7c01385bb08a6182493d88f50e622e446ab8d552822356a04dc69f004e1824342815921f603dc2ab83d524f607c410483030ca6062c47a8731238e026c040418bacda05349fd818b1b8a140c3bf81951259082604188f52cda0534971818b194224b2102d32f040a10e46ad4205a6c24cbc6c74027941e081410480268423235c35a89028413182c69c4205804e00041bf41fd84720f3c05d41f58d6a26ba0f9c685118a2a4405141e7800215820edcff50c320a9c7fe41cf86820f4c96640b98aba)) (q (ReplayFast.packedGroup 6 0xadc1628331094100161ea8005004a1814305805f1446000400b882d0d1a34cc9f583cd24f607bc315865100fe19fc0158983169635044d78d9f08ca0c2c2d180fd243209f427d82c908de1cc4339402b8c1600043d5860b00be20b403f8001005613c44f3407f816e338a015c60524f6182c02f8a23000211942a2856121a1005e000860b1b42005c305800500020fcc03f808900561eaa044c68d2dba58ac3e79686805701fc2e3800507e61a343028017011211d40a1802b0a4e14948568a7f06ae138c276402b8c0a182c02f8a2322da0134232807f002e022423a8005000200ac0548093012902a6228867d1a31025604884031b6100ae302860b00be288c8b6804d08ca01fc2e3800507f20fcc00b808908ea050c000802b005e0c6433e818901ba025427181a3042d02569c482bf056e36c40e8911708cd01fe03f8017800a0004305805f004a01aa002c60b074a181468080050c16017c51180a92596021492783cd1256194c04a817f1202000c1238b11002e06ba054c00100be182c3028005012a000c08c80a92b76555c00b90a68153000c5118247187a3114278815c812b182c000800b2979001630285ad04ba173c2d5860b07a253841d080050e6202543288859033a23d408d4095800a0b14329400587a20f5400085ad02ca173c2d5860504ba017c30594e103960e84aee84b30006160c88b8a23079a24ac00282470381021e35989bc80f300941e9807480ab167c34080ed0ed21fb402a94fb2a310156005914c808b0e84094403d87662f02006c60b015234cc000868d005203dc6b58605007a015403c80d500b2034c00685c90b9a4b9c8b1866f0a2201148f384d501290116014868d00aa00342e4866f01ee458c97385110c0a173410c80790082031411f927b0286194c0228086801b010434680c5047e00f402a80011a6600a46b5860500f20354075927b001a06940618ff10235003601e80011a6600a46b580f70c0a01e406a805901a600340628a67007a000469980291ad6181402a807901aa0164069800d0b8e0104346866f2e3e1342075c05901a634cc346865123ce003426884d50eea49a206ac0f7005604fc12d80d480f35ccc9fd8731007a010434680c5047e03dc0008605005235ac0a18059020e194c31580530b921354763805f25e2044a02ac66b00a60004302868d1a6619b4237803d005235ac075805901a604742e6807900aa135404a8588823b00f400080291ad619b433586050d1a34cc23780eb00b2034c2e787b7001903ae07b813f01ab57d409240599a664334073403d818a1a3400080f70c0a49ec0148d6b1a66050c02080d5019e0fe49f586510b0a07340e981d70f8e0e040fb866b01d604742e6807900b2030c0438055036e00f208ec66b00023fc42e7811b0f6e017c06e40eba34e02142e740c580021a3402096ed07e61ce49f58d2d0c864464007809481671ac40dd40a9800200a42ae4095812a16140bc40958c16181402080d1001a08642e492f9008a0122043c62b0186044a035d4e1074e021a022c0290002182c6b580f729c2010403d804b10321d7c022806b062e0fcc33785752929011632c832717fd003606780d1005200043058d6b0ab2181493d80412b0a017c12d829914460254006960d2e620312006cd6b0ab203dca708ff12b3619441d080452a9a00343d58ae509e22da204ac11b166e2cfc59995bb002e123a044c44901d500a630580010c0a08d401480890f56025400f8561174d025607b8237009e15840614089805201fe30580010b9e19a4a6d402981ee010405494530c1602cc0448001018e00a49db8b352b3e4462014c605046a1144224934d00be00a451185c729c2000404a888b0c560474089807f18fe2e5a08eca231d36037408e898319ee35fc10e81f4823b04746ac8c011ff6338a08ec4650a8a29c206ecb3f1696005cadd854521a1025602f8a23012a4e243d58e9b1d8e22647638daf1026121417b8ecd20ce0a9c800409580be1eac04a8c0117562cfc671821d05ee2b6a04ac4650ce652f2014ca23269a00ac04a80290122032c47b889f115223fc06e808508ca20e46d740c78c16079a059c60b01520224020800101ee1944a2995f528fa4604354858905ca141c2bc83b927b60feca6d867d0a5502a6305844b099a112c02080012e3e536a044c0010cca1a14044844b29b50226345823500821a3403d86850cca03dc0009453011215e499c86a51a020e84a708a23037e000c08c80a9002e11941238c3c81533d7cb3596c2811303dc02094530d16198c34686850cca1a8411a83a129c201ec000888b01121734a6d40899446022480790a5216238f400b85d904e2000c770907e8113288caa9936325d211948068e3b04ce09c40018ee120f901fe57f8d4f0b4601fa02cc05900f303dca61406ba6ea3fa486c404180d60004020844b13260cc4b15820705d6022494a404180d603dcb158249066216a42e78a89128647aca4d84b103560a4c02083051de501ae19885a901ee01e42e789430e7e01aa03cc63b0c1603dcb158605066200044c9932300f201ac871805b23d616a400094e107424c846b5888b0006390476d959b216e42a42768f5280d701e407b8001132618ec30583a10662181487194e1000658ac99180a9144635ac03540a98c1600040548d6b0165) (q (ReplayFast.packedGroup 6 0x1a1426884a10846192c1f4802301aa037200dc05d0aae3c042cc857f0b0215ec34280f701ce006c055915d079e13442508423004606dc06e934714a616a43374023a6162d5c2d495748037006c02e869b02c2006407b8e79031a08e405880ca8037037c02e92c50aae03dc0a7857b0d0a181c2e685c70036014c3e3802281bf01740b0801901ee135430386c724f603b2065c01301dd01ce54a80731b61017606f8115258a166c08b8119229643ec08a858100321a1407b81ed019601741ac85ed2b4214fc2129389003e3dbc21783d680bb04648a58651026a04549fd805d0235045e09a8119229604549fd858100ba166c32881eb022e046e0e88160822f452c8a485ed022d046687d835d022a4fec02e801902c2166c09a92b103a1045e54882552799045655986090229044e2bd81d3040604aa075c19701d6407c23e902281d71204243901c80bb006407b925e8033017407b801901d606e493a40eb8c0e49ea02ec0eb0032017487d868501fa173412582f881fb030c0b040eb803201748fe859a80bb00648e3805d24f6181c00c805d0afe03dc0dc847080bb006416380190af61a142ab872902c203dc07580ed08a60174565827281d703dc00c8161016217340b6401b8d0a1604740401980320c0c00d4023816205840b6869b1b8a03bc01196f700e2293200dc01901d6160430586090afe092c4ed907724f6058400d90f7018503ae00c857f02c2155c07b80eb003600b4b9984711e021154076c0b102d903ae0b1858101cd00660758685059200642bd85810315006607e964501fa03ac00c8113059203b408ac1ff02c1044e075801909a903f62ab80d101d60b242bd8685079a3e9c10440ed82c215fc2bd8685018617ac14e85e50be6452c89883c10cdd03ae07587310e0e03b41e680ad0afe1a6c07e864d0bee07ca07ec1d502a503b607b80eb0162058439885570c16114c304927b02d903ae1ea80ea81b7007c00e802101360c8406d40eba4c2166a00cc3cd27f615ec34285810afe0b245c0810b0afe15ec3428581170203447d380190411037e09390fa81bb06dc06f8a53108e2b2a06bc425295103562bf914b03b258e45c983b71201031e21c8160817f1acc63a409b803e00842dc40898d6630bc3938bdb0612058404d8b890112337204dc6b3185e0f5405f40418082026a05cc4752aae10aa01fc025031d009e01f80490172270401f80270091031621d8160807f1acc4e04027804e00fa05cc60b1415023e34980b90aa203dc04740bf868602e63598075138902de24381608153053c80581551e1d025e09d905a80db1a4c0368097218a01b404b80a900f6012c40c87e10d2603dc9c6936f0d621acc86e40a98152025c059c07b000a003204bc04100da522405980f729c6025c0368075009620643af85510d6227cc4d781bb2c36088452040b380da1a4c06b40a980da522204bc06d012e077c03d80412911025e1ea806d001a021e6a58115291101b6036857b0002021c025881d0ff20f5435980971e025bb447388c311c22294466939d11ad025e0368087009620641ea86b3137a207c3df8817227e20743fc8d330b0215fc000857b0d2607a4073817d1992146428d803913b204c41e78cbb0ad605c40db81030ca618ac3208c812632319c5c190751985021e34980b300f500e62bd890b0aa20cac01c406d810e0004054804b1032025c03680f7016e1acc53c8a4f0dd2296205bc09701ee05f431394a28167221401c40a9800201d404b80f70af61acc4de8c2f17b629e46738137199e4e6a04bc0f7028601d40008394812b473409e40938afe15ec888864c80db03dc000806d1e023dc405d406d812634cc2bf819f0002012c40c875f0fc216040a1857b01ee276c0738653222218ac32080bb04320f340be86b3137a025464091cd263201b204ac16f17b5024e0488ed700f5024603f800105fd023631e93c08113456c585407f8d1a01fc0ef8685291601fc346807b00830014020407f8d0a0122037c35104c101ae33696092dc256fa02fcff503b647e4764404d81ee4b9c39480972b1100f65b381ba802f271c35a8a12800b0f34000860b000a08c4a708219002e00f403d804b10321d7c059401787aa00f430586051446005c002823129c2173410c800126de43142d1804d0cfe55ec4d781bb06161d7436284fd0a0227cc0378d8a808715148ac403d800a182c00082bb0662368200bc0050b9a0b1c26a4007807a2b1a002c3cd0c16026c00b80050122001a002c60b000a031c8b58001002e35ac06c80f729c20f5425d86050b760a840978edb0086017c181810512023bcc164917b0d71017e15085bb000a12ec30580f729c2005c06c80c722d600046b58605025e3b6c021808509a9010e809800303f6010c720959b044d001e3058005018e45ac0008d6b01b203dca7083d50c0a02b4398800701c2038c12f84772b3613b408d400781b203dca708d2d00d6053c05c800700f60234b6940178c1600042b080051cf2181493d860b01ee538402f8017017e046a02fc0051e02182c000916b1ad61a34302927b097616ec2c1807f0056046c32880c315ca38d43db85c7089e3b3c0fc834d00be36e203fc5831e0200ac3288ff127120b2402fc0ad0b0a37c2015d3eb022e194a00bc60b000a00048b58d6b1a661a3430287c71fe2) (ReplayFast.packedGroup 6 0x1ec0f8816101ee050c002808724f604f40528135061639ec0498a11143601bc5014093a37605ecb78408d8286021c03d816124f607c44448049142a2884502806f88ca1514035cfcd0d363f7a023c1852246280a022c0490d0a01ec0228d0f0c8616240eb81cd01ee021c3058097011a036c0378ac10126058493d90f7008e030c34d806a808f03dc02340a38d6a26fa04fc1610c161a6c0588083011e23d204bc04500921a1403d8097162e0734654409780f601240228ac1011a049c04180490d0a024c0438a3f01ee02c400190fb008a182c09a819d0472025c1ea8523218e3c1c1638ca0812f06e47538a9b04160c82046c04500921a1403d808c811f08e4058816127f6032a023d16f08b101160248685008a03dca654045809201148a596ef0b0a1a142c1890102f101162c28049011e011402386850b06182c0438645012e141c773857901ce3a8432895f7034e06b49fd810a812f01ec2ad406b9c5a377c0b68ad9081e027a023c68501ee0514a7740458b0a03dc03583d70326012430580930472021c3428653014619147808161012e160c2b280e7008a03a48ae80ab02b213442bb94cb073e39e43a2838d1b8a1dfc2f3805f01de070c023923327d9024e0c1804880d701ac02480f70d0a025c04785830c163c0405486450ca2161407380ad09a21354164971f1d4e2f9a035c06b00921a1404380f70152028c049406b811e0124342860b010e03dc1ea85070b0a3a84b2b806b172d028e39a93f881270124305845302c2028c8e38092815301243298301171d024e0ac809281470124305845302c2025c07b80a30e6203b407e40a380920b241808651171d025e04780490d0a182c0438a7f047e200c3dd850d0a0e066400f971f057e134422d815902c20204049c16d0185023e02486850b0a07bc9a98ef2811b320c64d40899fee3acc1529000810f1824024407b80320122022c3fd07f6191432940018002011203cc001144501d60008c4480db00045d2405d80022fe2029c001198901360008b10809702740b084390181012600080488083141c013401b862e19ba000c0010d26006c306400180021a4c020401b8c0a006c044800100960c5c18c84a51eee18e4af686528097012c026868f0c0a00040a481fd0625012e00085af0d1e19bc27d804b10321f4431c969d22e6124c2b48026809b1294000c693009a3684000804d003630e2026c0f7003602cc02683d500f6012c40c875f052a0f3c3598bdb096e4734638404d816601ec34680f70d26023c02685810afe014c05d82391ee2276c65b865280a715fc2bd80f71e024f541eb80ad02f1013605994890037006c02681430a8d013600d8547009a014c02e80ba80a7012c40c87e100a6086406385c480af4c5c0134053809a0ebc359804d003603dc5e883d500ae014c6334057803616ec1ea808e80a7013403a80bb161e012a026c01b079a5b3c355804d0036014c15086b30d6226bc2bd90fc80a718f402588190f72058493b867700a61d7c3f088170616474409880570b424f1c35986c5086613ec29689bc80af01b4931404d80da014c31e804b10321f4440b801b004e015c1ea96cf009a1684359913314f9015e31e804b1032014c03687e1010e088403c8053010e08840368af90c7a012c40c80570035021e31e804b103201b43f0938d017d01e621993c715f101b6349853b0035014e03c869326de014c00d8693033e2f7a02ec3d50035015e26a82c50725014e00d863d009620643f08989278e10ccb0985bb0d26304c9ba80930c19013633b87808037014c00d91c907a6015c31e81430dd2304c00dc0f700363c04026401b8c7a16ec349805d0036021a02ec0f7009b18f40a180570b76021c359804d17061ba45e840578b762064025808c809b013434987f500ae03dc036857b015e13fc01389bf199a140402e8bcb16b62f749ce859f13121bdc4ec8bc080bb01343748b7b17160c2ca9140578ebe013402b86ab23920d7c7788c7880af0f4c6094053809a05241eb404d879e16ec04791c900ea1a4c27f804b10321ba40a48bde807311942a2927b012d00b63058d9680472e1c58494871859006e2c08d330afe00e4073401981ee01740b08023009a03b402e9275004200cc93d801b009a006434d86070be608ec0a9401b809a008c02e816102b205b400d802d24e9006e0b185810afe039c081804d004601742cc81610aae03dc0b6927500624d4408981b700ba155c07b8023009a05840b6927b0036006434d86070472015a026c57f0b025ccc02681632e61013602e87310046006c2cc85810aae00642bd80f70d36471c100804d0162020c04093cb00be034400f80530532059402bc0130151014e39881b7079e3b2a026c05d0d3604d402e8731004616640b08557003203dc0058081279609bc00e8963022606da011c05d0036155c411401b8032006c0688023009a1bbc268804d0046006c00c857b0d0a03dc0ba83f507ad008e011804d80ba058407b84cd09aa443c39880ec80471a1402e801b01a2155c780857f01ee0f3c0118057036a06b4026845922de17dc40582f10d36028a026c01b01a201742ab8f010afe006404281630af601342fb864d0d3607ca026c68501ee59c4303806f00a60e7c026815280a72d7469a402380ba166407b83cf003603442ab8f010af6)))) (q (q (ReplayFast.packedGroup 6 0x555c79080551e4902b69fd808301023c8479280d3004201bc23c8f22813f402c7038055202100a66e3805d1e45002e012802901ee027c356800b065d00a604f800b00522c2401480f72b71027e02486090152027c03b8e37015a555c0599094815b02a404f8e37212e017484c407781ee01da014c0290153009407b83cb002100a601280f700ee012401280a90052459c38080ad0aae02bc09a833500921a5c71b8191151602ce02a9098815b012434e8687015a02be0058134815b38dc84d805900a6425caab9094805302a409a8049001618247128003238e00a2054c0490c1202a2055cef7038902a601283cb01ee0ff404f80a9026a003477080a08153009407b80108143002c71b900904e241ea04fc081003a0f2c1e98083019e0624068801f258220bc9e591c70e62009407b83fd07a20a5c0088e8b1d86247204ec0490c1211da04dc60b009102660709154812f01647ee409390aa37f40368dfa8123024471c805d2139024603780551c75018e0318f20811300046cd400f801e10da031cdc700c63c8a03fced921020aa480840798d5e26fa03ac0410a5501ce3578a2480df11ec0b0406d89020582031c47f02c10176241816080b312140b0405589120582029c48b02c1013623e8160809712340b0404788ca0582022c5650b21009e255802680870cf40b9403d80160d5201cc00b04f100267538008805b2a740c0402b80160da2014c00b00c5008e03d95a6801f16ec361400d80160cfa002c00b20c5000600080050092182c000808700f603dc0a1800d079e0f545b3803d0ec61f94508932f1425003635a804900020f540b086850c160004043807b01ee08e400681431a66003c25b802300520f641fc802b0c763c1410a83e300b200b46388bdb19e247343ae87650eaa1efc938827d0eea11bc037922d08661a6c88c82fb29561fac023402d801a003c011860b01ee12dc0a1810d005a487c579402d801a003c01181430c1601ec07b802d007a4a0c5c3402d821a01ec04380010c160034699800f004600a4015863b042a139c24983f91e0a01641f183d901ee12dc0a1823902c23fac0168b7b17061dcc77980ab02e244f4b9884d5036e03bc2b18ae4805b1ba47ba87c50fd21d9ca6291cd0cbe010c635402b87b203dc25b814304720a6c015932f0fbe1fa43f98751005a2f2c5ad8989050641d468e8ff305620bd41ae8099098a49ec2ec8088805b03dc25b932f0fd21d9c0a18094805731c45ed8b8919fa0c2c08f91cc80530034007802302861a1430580f727d607bc315802918e22f6c5c48b0b022233f2014c00d001e182c34281ef27d618ac01180f7096e4cbc3ef87f300522f2c05e8b5a8053003400780f70286182c25b8023265e1fa43b393eb0c5605848e68b7b028e31aa011c00d001e050c342860b0002021c07b84b717ba238c67d8c7300460af40f78433018e0fe4660915d00b1008e5868bdd19f631cc73d8d02801f0f3c000400d800200161e780448003021c03d80f7000a003402581610046003c000860b147e00ac11c8cfb096e33c461784f1048e3fba000c1610096002c0068045000a021c03d80f700f2183406c802901224f5c12f800124f615646b5961c8057008c0b0804b000a0034043807b0c1628fc0158c5500721ad401640398016091c58c8bb300722ea2015c0f7223d003e011804b001a0114015800f000a021c07b804d00a601743058bf480a7014c305807900da2c6403a40539ac62e8458c8c42809b014c3058cbe8047012c00680450056003c002808701ee16ec3068023009a01fc0398cc100aa309203fcba300aa2dca039c04b01ee021c002800d008a00ac0078023009a0884005807b0dd20bdc39b827700e6091c0f240738d6a3102026cbd117ee2f0c6e48b5e80470584025800d000a03dc043807b0046260c0268a5916b601cc5ee404d82c203dc03d8087000a0034025911f004710e4005822101f617143f48767064e197401186b516ea2a1c53140239862008c5b7807314bd012e02580f700f6024c88f404b80fe0034022802b001e001403d804d0c162c2c5578a351612012c580409380f648bc03f800d008a00ac007800500f6182c0b0809314622aac5758ae900e62b82049c3250b3e0284151407f801a0114015800f000a021c07b80790c162cbc55e8aed169e2c3456a946102c100ae043807b00fe03d403f808700f603dc04b807b010e001403f89c7012601ec043802b07b20124305807f0136002c374878505ee321c209409b9ce600b204bc5fd1305024e35a8bb480ff00ac353807e811b058411c80b103e24fec07780f30a0501fe07b80b10092182c00280f700f62bd4043927b0092001430580f70472021c0068a3f073e48b2037d22d0d3603aa015c02b001a03dc03786850d36532a037c00d01b100ae03d807f0056033c002808701ee012493d809f21f500ae8a3807b0b110036002800d010e03dc1eb860d062e0fcc046802b000a0034699868d010e01ec93d806f0d361e74baf8f6f08dd023600293eb07e606aa039c439013a0302037c16101ee08e430681f100de4fec363808301024f2c07580cf003e007404d8811244e02d40c4807280df08e45a380f315c900ae00280f70aa20f5a002c00500de3c1431d8ef300560adc273929c800b0014037c3cd00890016024808d079a) (ReplayFast.packedGroup 6 0x142ad80c70286026400a802f00660c6423a95d1038a14842374015801a031c12d801506fa0c5c00f4015801a007400a85bb0286002c8f88031006e11d41e683cf011a071200fc00d22ae033200ec00d018e020c04080d1019e007c00e825b02d257440298376802b026c044400dace20032008c6af13210036043800d002a0084008804900a204d4356804e80a31ab40008c348093005400680210d6a004600889c3026a266c00580b10092284a008c1350022266a027c00b0162013c4e689c701ce03c2027c00b000e2f8407380028023002c0528001144a03c44488ee11c4a0f3c00880a08093091c1ef804f000500d60e293f90ca5008609a800b001a012404d8001002e1cc49fd80b10102007c010825d0106034caae83d508f200d4034900d00de402a024c09b07aa08e2006c0150092003404180b5019e034c21a400d810e002c002804901620034a5c852708ea0712006c09b0002021c00580b1002a07c409a805100063c1c006821904720f3400580a5027a00441fe87731e3e06547e4400d801601240588051002a04d404d8001010e067458d865100ae4b1404783cd07fa0032028c0150002021c04c825e806b000c12380050d4600d41a7834701be1e247af4049802a0122027c8911dc2389405040498ab6001200ac087001602c4002807d00160054024807b2de6029c35792148093002c002807d002a053c056800b000a01f400a814f00923c7c03d85bf08ee00a2024c00b000a01f400a814f00f6012403880ad1b8e02cc005807b000a01f400a8049029e01c405680298052005a024d6f32da60f7c90a80a4806b42540379096802b01ec00580b1002a20bc39892c101064fec8e38081279606dc26a80d107aa007c1e7927f052e2e4402f8960802b0f3c00580b1002e0054043807b07fa555c01a8e3b069638da01ac07b07fa01740089096802b001400b800b01620244065873524e9001600580b100090036001800d00c22cc2002c005002e005403680b7213a013c04e4015a7f6021c0248016800b0014061807e800b036c005809b00fe031c02a90830ca605fc2c680172152136c024806700de428c0428051249e0054aae823d1fa2426c002803480ab005c0248107259643dc851802100de172a029c3170801012602980492aae02f4854405380a602dc0258e3880a7428c02a8e40809f01b4275909c809301b402e8e408087166c843815b0366134201fc043007e012c0368e468087392485f8059218500fe725805d2181005600a80010b362e62013c09300960174024401581a600cc238809b010e041407e80010202042406980cf01a200cc00f845709a2194c3278045004d003e8148059204500260438017009e4f2c03b800901fa02e499180010136010c02984772a2e03940af8135001e03b2004c0bf009e016c219801701aa00fc03b93cb01de02e404d80090b3a19ac06b8747002a00ec8dd96f1005a029201dcdfd012e3f8200acf01000205041ea81b52492134400a8653256e1f042c74015a8fa46042c74009802e035401f8077009e03bc05c809b0002347c004839f00b619bcb4683191cb20d6c61d83d5007651f400a403b809e4f2c01d813481df03cc07f8d0c80ef028c00b403f802e028c0278087002e03549e58077017200fc07e80ef00460532077c1b10b3500ee00b803f16ee0f6c339803b01dd01de06a93cb01ea03f403b833306c501de9a8847480a700941e5807700a6004485d40f5813603ce30d83330a99014e01283cb00a500262e6800881df0164707405387fa03bc86180531c9103be60c80c5183903b672781a920a901ae00b80a32051012603580488127024c02440eb82d60122074c9b90091039e51f8048819b033402440df9eba012206ec82b0091036e87d804881b3526402440d58d320122065c6970091031e344804881871a1c02440a38d36012203fc69d009101f62ab8048809f012400b8383021e013c03e8f3100b24fec6e8407d8092013c00b869b00fa3744043807f017203947f18f15026a099c78d815f0c163bda03ecbd30109013e02480170706043c34d8f2d00a601346e88f3100fa1cc478d80a31e3a182c30493230172133c26b82631e2a013c02480170706043c796805301023742051c0491e5a005c1c1810f00a64b046e8407f8092005c1c1810f00a60164796858b1e61005e00b8071801602c201bc049063600bc344825b06fa55acabb4017802e42cc01b90a700b2013471f93fb214100de01b807110d238fa038c037002e42cc0299557214100de0249237002f005c03880c70146021c93d859301863c940e28731238e4b0403f803680e3012400b80c31e4a002c304807124f6429a063c3d50092002c09090110c16004a051c55b002f0124043927b214e155c0518047002d028e0518a0081870124063800b0186428406580872646182c00740cb809204d400580c727961a5c291927b0c0e17cc00492b8801f133400740c78016030c9e581c481872d5c3a280490d2e03fa01bc00b01621cc4417808101063b647e7801d006e033c0cd907102d206f47b040c1817e2ab40c340bf807e002a05ec04b1c7502d69fd93cb00ad008e024879f0b36182484380b52606008a05dc6af2ac901968bc81cd0089006689789f30092006403240b5839a01248bc85f500320114013822a8167)) (q (ReplayFast.packedGroup 5 0x13bc01f802f138e0f7409e402f808e001c86a90d30096395a008c0290022009c03280870012286403e879f03d6004c06e80450a56039436e84ef09ce19a40fb8241271218a4514807d144a19fc02385a30bc21fb43e8902f008627b2014c011004e01940438025137e00a403e879f00260374022852b0dba13bc273866903ee4e243148079026a32546018d8702660f545d64029801201e450c4027801e2c6a004c00b0052009c0bb804100ea14a409892c50012165c01140298b262c6a013c59327ea55c2009c08701724f2c00b8004802302fc00a400f80fa166a003c0070022174434f862b004a009c0178035013600c411c8033026a029c009800f0052382c1208047009a00e439b81571405003e01282390016012c0074035805e009c012800b0ba218ac04d8031002608e47088035204a00ce1f18317006500d602e806a80670074216865328fa11e2018d2c10ca500be15080250d3e029c04d86af0d5a271407589c2805338042ec8e0a804f18b435789c8800f02fc35780270c5a2624315809b17b60d0c33d85d10d3e2b1c003802916b6467c1e6825d07fa02ec5e5803d00161dac82887ef2e0a01b482740299062011c4df402786460d0c00a4023815e009a001c0c1000500860578166803f02bc8e6401d81aa000a00dc0af0659005e04d80170362008c3a34017817e14940d88844802b0e7c001400d815e0254052400b8146000a002c003014603f2001c001001a050c005801501d2026c043801d002e000c0028063029e052c1ea8013013d00160018017001a0014043801d0136050c00587450051000e0018134802f021c23b84751136007c1ba801a800700340a18087003a031c0108003002e00bc1b68363038900be0018017001a050c043801d0136002c0ce81b90069005e00a800d010e007404d80e90016499c0184003804200540068087003a026c07481430006460411a816915960712001c00d002a00840a18087003a026c07480c700160f54180849f00060db412d83630155000e00680170ca2050c043801d0006024423b889b0035000e006814300060054043801d013603a4005955724ce0182010c00d02860054043801d013603a4005801f00420f5424f802f0ca20c040e28ef724ce096c07c402f802a0034074800b0286021c00e801f013600bc0ce9267038900be006801501d2021c0a1801d005e0712018c02f0339007e0068087018e11dc00f8362805f026c77b92270ca50086005809b001a08e4043801d0286004c04f9557011d006e00680c70042006c07186dd1d020dda00ac08700290086254800c803f0c5c00680e50dba033200ac00d003a) (q (ReplayFast.packedGroup 4 0x21c002800101ee01ca002c13501361abc002800101ee00944d28dc907a225c2002c00101ee287a001c0070009000604d80870002000c00480728007021c005800d00060024052800b001e08844de83cf18e6007c3b187e5018a4ebc1ea8b8a801f021c0048b0c801b000c4de80c500120294586802114f5002e004808719f50026004800b0002026c50f400b8d5e026c4e280098012000400680a5001604d449b89cd22fa022a006c00f079e0044052813504420034357876329262572008c3d5001f029400581371ef9002e0528135282e029409a82210fd21d9c00d400980060062002c59f0055000e0028003000200240098b988013002c002800301a6033c000804500e9001600580870171000e00483cf001202fc00a8317003a005c5a88003010e4a440f685f50392335a001c017026202fc00a8011001600240118005001e10cc2928003014a5bc48dd80d90b3a00b2011c00b210d005e05f800b0342005c0eb8009017e00541f880e1062e00741c080870191005e0058075000207b42cd8b1a802701ec00580cf01a601140208529002e166a008c00b02ed003e011803a801300040048013001e28644d78011016a01040058529258a455c01f83dd1385004e008800b002601d2008c0110052009c4178087001602e40e680450dba) (ReplayFast.packedGroup 1 0x28001079603dc012809b010e001c09a89c5138e04f44e680031321001e0548000800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35197 : (runProg 6 (evenMask 217) (s35197,get4 s35197 0) p35197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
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
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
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
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h64 h76 h84 h94 h96 h100 h104 h107 h111 h116 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u47 := (R u111 Z2401 111)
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
  have good : Claims4 f s35197 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,Z7515,(R u1 Z3 1)⟩,⟨(R u1 Z825 1),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1603 u96 96),(R Z5388 u107 107),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2659,Z6793,Z2659,Z2659⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4116,(R Z7692 u104 104),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1028,(R Z4990 u96 96),Z1028,Z1028⟩,⟨Z1823,(R Z5526 u100 100),Z1823,Z1823⟩,⟨(R u57 Z3033 57),Z6907,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4618 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1212 120),(R (R Z5116 u84 84) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2095 57),(R Z5642 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,Z7070,Z3425,Z3425⟩⟩,⟨⟨Z632,(R (R Z4791 u12 12) u76 76),Z632,Z632⟩,⟨Z1393,(R (R Z5235 u96 96) u100 100),Z1393,Z1393⟩,⟨(R u111 Z2437 111),(R Z5805 u107 107),(R u111 Z2437 111),(R u111 Z2437 111)⟩,⟨Z3611,Z7303,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,Z7542,(R u65 Z23 65)⟩,⟨Z879,(R (R Z4894 u12 12) u76 76),Z879,Z879⟩,⟨(R u65 Z1689 65),Z5429,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6818,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z269,Z4191,(R Z7743 u104 104),Z269⟩,⟨Z1076,Z5042,Z1076,Z1076⟩,⟨Z1898,Z5580,Z1898,Z1898⟩,⟨(R u111 Z3254 111),Z6938,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4736 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,(R (R Z5133 u84 84) u100 100),Z1282,Z1282⟩,⟨Z2164,(R Z5667 u100 100),Z2164,Z2164⟩,⟨Z3472,Z7129,Z3472,Z3472⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4809 u12 12) u76 76),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1442 u84 84) u96 96),Z5262,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u57 Z2512 57),Z5852,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3658,Z7366,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z3990 u12 12) u76 76),Z7590,(R u1 Z40 1)⟩,⟨Z917,(R Z4914 u84 84),Z917,Z917⟩,⟨Z1735,Z5457,Z1735,Z1735⟩,⟨(R u120 Z2856 120),Z6844,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4371 u96 96),Z7778,(R u7 Z308 7)⟩,⟨(R u94 Z1113 94),(R Z5071 u84 84),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1931,(R Z5603 u96 96),Z1931,Z1931⟩,⟨Z3323,Z6972,Z3323,Z3323⟩⟩,⟨⟨Z473,(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96),Z473,Z473⟩,⟨(R Z1338 u122 122),(R Z5165 u84 84),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2244,(R Z5691 u100 100),Z2244,Z2244⟩,⟨Z3521,Z7192,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4830 u12 12) u76 76) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,(R Z5314 u96 96),Z1484,Z1484⟩,⟨(R (R Z2584 u52 52) u58 58),Z6734,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3715,Z7430,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4022 u12 12) u76 76),Z7629,(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,(R Z4954 u100 100),Z969,Z969⟩,⟨Z1767,Z5504,Z1767,Z1767⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6885,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4448 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R Z5091 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1993 7),(R (R Z5621 u96 96) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3376,(R Z7017 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4773 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1374,Z5198,Z1374,Z1374⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z5736,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3566,(R Z7252 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z774,(R (R (R Z4848 u12 12) u76 76) u100 100),Z774,Z774⟩,⟨Z1564,(R Z5351 u96 96),Z1564,Z1564⟩,⟨(R Z2637 u52 52),Z6757,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3776,(R Z7479 u104 104),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7522,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4876 u12 12) u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1612,Z5395,Z1612,Z1612⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6798,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4131 u84 84),(R Z7707 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z4996 u100 100),Z1047,Z1047⟩,⟨Z1831,Z5532,Z1831,Z1831⟩,⟨(R u121 Z3048 121),Z6922,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4671,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R (R Z5120 u84 84) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R Z5648 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3441,Z7075,Z3441,Z3441⟩⟩,⟨⟨Z646,(R (R Z4795 u12 12) u76 76),Z646,Z646⟩,⟨Z1398,(R Z5241 u96 96),Z1398,Z1398⟩,⟨(R u111 (R Z2449 u107 107) 111),(R Z5816 u107 107),(R u111 (R Z2449 u107 107) 111),(R u111 (R Z2449 u107 107) 111)⟩,⟨Z3632,Z7322,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3895 u12 12) u76 76),(R Z7557 u104 104),(R u65 Z28 65)⟩,⟨Z888,(R (R Z4900 u12 12) u76 76),Z888,Z888⟩,⟨(R u65 Z1698 65),(R (R Z5434 u96 96) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2771 u125 125),Z6828,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z287,Z4248,Z7750,Z287⟩,⟨Z1088,Z5056,Z1088,Z1088⟩,⟨Z1903,(R (R Z5588 u96 96) u100 100),Z1903,Z1903⟩,⟨(R (R Z3259 u125 125) u128 128),Z6946,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4741 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5138 u84 84),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2183 u110 110) u122 122),(R (R Z5673 u100 100) u107 107),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3495,(R Z7140 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z683,(R (R (R Z4814 u12 12) u76 76) u100 100),Z683,Z683⟩,⟨Z1447,(R Z5279 u107 107),Z1447,Z1447⟩,⟨(R u121 Z2538 121),Z6713,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,Z7398,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3995 u12 12) u76 76),Z7596,(R u1 Z44 1)⟩,⟨Z928,(R Z4919 u84 84),Z928,Z928⟩,⟨Z1746,Z5471,Z1746,Z1746⟩,⟨Z2865,(R Z6851 u104 104),Z2865,Z2865⟩⟩,⟨⟨(R u7 Z317 7),Z4416,Z7799,(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R (R Z5076 u84 84) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5608 u96 96) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3333,Z6982,Z3333,Z3333⟩⟩,⟨⟨Z486,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z486,Z486⟩,⟨Z1349,(R Z5173 u84 84),Z1349,Z1349⟩,⟨Z2250,(R Z5697 u100 100),Z2250,Z2250⟩,⟨Z3527,Z7205,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4834 u12 12) u76 76) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1499 u125 125),Z5321,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u116 Z2590 116),Z6739,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3721,Z7444,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4028 u12 12) u76 76),Z7639,(R u71 (R u65 Z115 65) 71)⟩,⟨Z975,Z4968,Z975,Z975⟩,⟨Z1787,(R Z5511 u96 96),Z1787,Z1787⟩,⟨(R u121 Z2961 121),Z6889,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4463 u96 96),Z334,Z334⟩,⟨(R u71 Z1167 71),(R Z5095 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),(R Z5627 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3384,(R Z7048 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4778 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1378,Z5203,Z1378,Z1378⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z5752,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3574,(R Z7267 u104 104),Z3574,Z3574⟩⟩,⟨⟨Z788,(R (R Z4853 u12 12) u76 76),Z788,Z788⟩,⟨Z1574,(R Z5356 u100 100),Z1574,Z1574⟩,⟨(R u116 Z2644 116),Z6767,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3783,Z7492,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R Z7526 u104 104),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R (R Z4883 u12 12) u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u64 Z1626 64),Z5413,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2735,Z6802,Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4143 u84 84) u100 100),(R Z7723 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1058,(R Z5012 u107 107),Z1058,Z1058⟩,⟨(R Z1842 u52 52),Z5550,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z3069 u107 107),Z6926,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u1 Z392 1),Z4704,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R Z5125 u84 84) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2131 u107 107),(R (R Z5654 u100 100) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3447,Z7087,Z3447,Z3447⟩⟩,⟨⟨Z651,(R (R (R Z4800 u12 12) u76 76) u96 96),Z651,Z651⟩,⟨Z1405,(R Z5248 u100 100),Z1405,Z1405⟩,⟨(R u111 (R Z2453 u107 107) 111),Z5830,(R u111 (R Z2453 u107 107) 111),(R u111 (R Z2453 u107 107) 111)⟩,⟨Z3642,Z7336,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3976 u12 12) u76 76),Z7574,(R u65 Z32 65)⟩,⟨Z908,(R Z4906 u84 84),Z908,Z908⟩,⟨(R u65 Z1704 65),(R Z5438 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2848 u56 56),Z6833,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z293,Z4291,Z7758,Z293⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5061 u84 84) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1919,(R (R Z5592 u96 96) u100 100),Z1919,Z1919⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6951,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z440,(R (R Z4746 u12 12) u76 76),Z440,Z440⟩,⟨Z1316,(R Z5144 u84 84),Z1316,Z1316⟩,⟨Z2198,(R (R Z5679 u100 100) u107 107),Z2198,Z2198⟩,⟨Z3503,(R Z7153 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4820 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5290,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z6719,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,Z7407,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4002 u12 12) u76 76) u100 100),Z7601,(R u65 Z65 65)⟩,⟨Z942,(R Z4925 u100 100),Z942,Z942⟩,⟨Z1758,(R Z5480 u107 107),Z1758,Z1758⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6859,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4435 u96 96) u107 107),(R Z7823 u104 104),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R Z5081 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5612 u96 96),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z3352,Z6992,Z3352,Z3352⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1359,(R Z5181 u84 84),Z1359,Z1359⟩,⟨Z2259,(R Z5704 u100 100),Z2259,Z2259⟩,⟨Z3534,Z7217,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4839 u12 12) u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5341 u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2613,(R Z6743 u104 104),Z2613,Z2613⟩,⟨Z3735,Z7449,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4043 u12 12) u76 76),(R Z7647 u104 104),Z141⟩,⟨Z982,(R Z4981 u96 96),Z982,Z982⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5515 u96 96),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z3018,Z6893,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4472 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z5101 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2041,(R Z5632 u96 96),Z2041,Z2041⟩,⟨Z3390,Z7058,Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z4783 u12 12) u76 76),Z599,Z599⟩,⟨Z1385,(R Z5210 u100 100),Z1385,Z1385⟩,⟨(R (R Z2321 u47 47) u61 61),Z5766,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3585,Z7293,Z3585,Z3585⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R Z4860 u12 12) u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1591,(R Z5362 u100 100),Z1591,Z1591⟩,⟨(R u116 Z2648 116),Z6779,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3792,Z7497,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7532,(R u65 Z19 65)⟩,⟨Z864,(R (R Z4888 u12 12) u76 76),Z864,Z864⟩,⟨(R u1 Z1666 1),Z5421,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2757,Z6811,Z2757,Z2757⟩⟩,⟨⟨Z247,(R Z4172 u84 84),(R Z7736 u104 104),Z247⟩,⟨Z1072,Z5029,Z1072,Z1072⟩,⟨Z1879,Z5570,Z1879,Z1879⟩,⟨(R u116 Z3106 116),Z6933,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z401 1),Z4731,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5663 u100 100) u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3456,Z7100,Z3456,Z3456⟩⟩,⟨⟨Z657,(R (R (R Z4804 u12 12) u76 76) u107 107),Z657,Z657⟩,⟨(R Z1417 u12 12),(R Z5253 u100 100),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u111 Z2487 111),Z5841,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3649,Z7355,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z3982 u12 12) u76 76),Z7582,(R u1 Z36 1)⟩,⟨(R Z912 u84 84),(R Z4910 u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1724,(R Z5448 u100 100),Z1724,Z1724⟩,⟨(R u120 Z2852 120),Z6840,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z297,(R Z4317 u96 96),Z7769,Z297⟩,⟨Z1105,(R Z5065 u84 84),Z1105,Z1105⟩,⟨Z1923,(R (R Z5597 u96 96) u100 100),Z1923,Z1923⟩,⟨Z3318,Z6958,Z3318,Z3318⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4751 u12 12) u76 76) u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u94 Z1325 94),(R (R Z5157 u84 84) u107 107),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R Z2211 u47 47),(R Z5685 u100 100),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3512,Z7173,Z3512,Z3512⟩⟩,⟨⟨Z705,(R (R (R (R Z4826 u12 12) u76 76) u96 96) u100 100),Z705,Z705⟩,⟨(R u94 Z1476 94),Z5302,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2556,Z6727,Z2556,Z2556⟩,⟨Z3708,(R Z7418 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4014 u12 12) u76 76) u107 107),(R Z7613 u104 104),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R Z4939 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1762 u100 100),Z5497,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z2941 57),Z6870,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4441 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R Z5087 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),(R (R Z5617 u96 96) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3359,(R Z6996 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z506,(R (R Z4768 u12 12) u76 76),Z506,Z506⟩,⟨Z1369,Z5193,Z1369,Z1369⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5723 u107 107),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3550,Z7238,Z3550,Z3550⟩⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R (R Z4843 u12 12) u76 76) u100 100),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1553,(R Z5345 u96 96),Z1553,Z1553⟩,⟨Z2632,Z6751,Z2632,Z2632⟩,⟨Z3741,(R Z7463 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z164,Z4059,Z7674,Z164⟩,⟨(R Z994 u52 52),(R Z4985 u96 96),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R Z1817 u107 107),(R Z5520 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3022 57),Z6897,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4545,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,(R Z5111 u84 84),Z1203,Z1203⟩,⟨(R Z2055 u56 56),(R Z5637 u96 96),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3417,(R Z7063 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z618,(R (R (R Z4787 u12 12) u76 76) u100 100),Z618,Z618⟩,⟨Z1389,Z5220,Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),Z5784,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3594,Z7298,Z3594,Z3594⟩⟩,⟨⟨Z811,(R (R Z4864 u12 12) u76 76),Z811,Z811⟩,⟨Z1598,Z5371,Z1598,Z1598⟩,⟨Z2655,Z6785,Z2655,Z2655⟩,⟨Z3806,Z7506,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,Z7516,(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1604 u96 96),(R Z5389 u107 107),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2665,Z6794,Z2665,Z2665⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4119,Z7693,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1032,(R Z4992 u100 100),Z1032,Z1032⟩,⟨Z1825,(R Z5527 u100 100),Z1825,Z1825⟩,⟨(R u57 Z3034 57),Z6918,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4624,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1224 120),(R (R Z5117 u84 84) u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2097 57),(R Z5643 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3427,Z7072,Z3427,Z3427⟩⟩,⟨⟨Z638,(R (R Z4792 u12 12) u76 76),Z638,Z638⟩,⟨Z1394,(R Z5236 u96 96),Z1394,Z1394⟩,⟨(R u111 Z2441 111),(R Z5809 u107 107),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨Z3613,Z7310,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7547 u104 104),(R u65 Z25 65)⟩,⟨Z882,(R (R Z4896 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1692 65),(R (R Z5431 u96 96) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6819,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R Z4203 u96 96),Z7744,Z270⟩,⟨Z1077,Z5045,Z1077,Z1077⟩,⟨Z1899,Z5582,Z1899,Z1899⟩,⟨Z3255,Z6939,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4737 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R Z5134 u84 84) u100 100),Z1288,Z1288⟩,⟨Z2166,(R Z5668 u100 100),Z2166,Z2166⟩,⟨Z3475,Z7130,Z3475,Z3475⟩⟩,⟨⟨Z679,(R (R Z4811 u12 12) u76 76),Z679,Z679⟩,⟨(R (R Z1444 u76 76) u84 84),Z5263,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u57 Z2518 57),Z5862,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3661,Z7370,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3991 u12 12) u76 76),Z7591,(R u1 Z41 1)⟩,⟨Z922,(R Z4915 u84 84),Z922,Z922⟩,⟨Z1738,Z5458,Z1738,Z1738⟩,⟨(R u120 Z2859 120),Z6847,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4372 u96 96),(R Z7787 u104 104),(R u7 Z314 7)⟩,⟨Z1114,(R Z5072 u84 84),Z1114,Z1114⟩,⟨Z1937,(R Z5604 u96 96),Z1937,Z1937⟩,⟨Z3326,Z6973,Z3326,Z3326⟩⟩,⟨⟨Z476,(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),Z476,Z476⟩,⟨Z1341,(R Z5167 u84 84),Z1341,Z1341⟩,⟨Z2245,(R Z5693 u100 100),Z2245,Z2245⟩,⟨Z3522,Z7195,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4831 u12 12) u76 76) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,Z5316,Z1485,Z1485⟩,⟨(R (R Z2585 u54 54) u58 58),Z6735,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,Z7434,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4023 u12 12) u76 76),Z7633,(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,Z4959,Z971,Z971⟩,⟨Z1770,Z5508,Z1770,Z1770⟩,⟨(R u121 Z2955 121),Z6886,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4452 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R Z5092 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1996 7),(R (R Z5623 u96 96) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3378,Z7018,Z3378,Z3378⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4774 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,(R Z5199 u107 107),Z1375,Z1375⟩,⟨(R (R Z2294 u76 76) u100 100),Z5738,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3568,Z7253,Z3568,Z3568⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4849 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1566,(R Z5352 u100 100),Z1566,Z1566⟩,⟨(R u116 Z2640 116),(R Z6759 u104 104),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3778,Z7489,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,Z7523,(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R Z4877 u12 12) u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,Z5397,Z1614,Z1614⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6799,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4136 u84 84),(R Z7713 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z4997 u100 100),Z1049,Z1049⟩,⟨Z1833,Z5540,Z1833,Z1833⟩,⟨(R u121 Z3055 121),Z6923,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z386 u104 104),Z4686,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1242 57),(R (R Z5121 u84 84) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),(R Z5649 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,(R Z7077 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z647,(R (R Z4797 u12 12) u76 76),Z647,Z647⟩,⟨Z1399,(R Z5242 u96 96),Z1399,Z1399⟩,⟨(R u111 (R Z2450 u107 107) 111),Z5821,(R u111 (R Z2450 u107 107) 111),(R u111 (R Z2450 u107 107) 111)⟩,⟨Z3633,Z7325,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3903 u84 84),(R Z7560 u104 104),(R u65 Z29 65)⟩,⟨Z889,(R (R Z4903 u12 12) u76 76),Z889,Z889⟩,⟨(R u65 Z1700 65),(R Z5435 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z6829,Z2825,Z2825⟩⟩,⟨⟨Z288,(R Z4263 u96 96),Z7753,Z288⟩,⟨(R Z1097 u30 30),(R Z5058 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1905,(R (R (R Z5589 u96 96) u100 100) u107 107),Z1905,Z1905⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6947,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5140 u84 84),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z2185 u110 110) u122 122),(R (R Z5674 u100 100) u107 107),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3498,Z7145,Z3498,Z3498⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4816 u12 12) u76 76),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1461,(R Z5283 u107 107),Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z6715,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,Z7400,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3996 u12 12) u76 76),Z7597,(R u65 Z62 65)⟩,⟨Z935,Z4921,Z935,Z935⟩,⟨Z1755,Z5472,Z1755,Z1755⟩,⟨Z2866,Z6852,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4423 u96 96) u100 100),Z7804,(R u71 Z318 71)⟩,⟨Z1129,(R Z5078 u84 84),Z1129,Z1129⟩,⟨Z1957,(R Z5609 u96 96),Z1957,Z1957⟩,⟨Z3339,Z6983,Z3339,Z3339⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4760 u12 12) u76 76) u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1352,(R Z5176 u84 84),Z1352,Z1352⟩,⟨Z2253,(R Z5698 u100 100),Z2253,Z2253⟩,⟨Z3530,Z7206,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4836 u12 12) u76 76) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5327 u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2596,Z6740,Z2596,Z2596⟩,⟨Z3722,Z7445,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4031 u12 12) u76 76),Z7643,(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,Z4977,Z976,Z976⟩,⟨Z1788,(R (R Z5512 u96 96) u107 107),Z1788,Z1788⟩,⟨(R u121 Z2962 121),Z6890,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4464 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R Z5096 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5628 u96 96),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3385,Z7054,Z3385,Z3385⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4779 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1379,Z5206,Z1379,Z1379⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z5754 u107 107),(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3577,(R Z7273 u104 104),Z3577,Z3577⟩⟩,⟨⟨Z799,(R (R Z4857 u12 12) u76 76),Z799,Z799⟩,⟨Z1577,(R Z5357 u100 100),Z1577,Z1577⟩,⟨(R u116 Z2645 116),Z6769,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3784,Z7494,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,Z7527,(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R (R Z4884 u12 12) u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1627 u30 30),Z5417,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6807,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4162 u84 84),Z7729,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1064,Z5013,Z1064,Z1064⟩,⟨Z1871,(R Z5557 u107 107),Z1871,Z1871⟩,⟨Z3071,(R Z6927 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z395 1),Z4713,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),(R (R Z5126 u84 84) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R Z5656 u100 100),Z2136,Z2136⟩,⟨Z3449,Z7088,Z3449,Z3449⟩⟩,⟨⟨Z652,(R (R (R Z4801 u12 12) u76 76) u100 100),Z652,Z652⟩,⟨Z1407,(R Z5250 u100 100),Z1407,Z1407⟩,⟨Z2454,Z5833,Z2454,Z2454⟩,⟨Z3644,Z7337,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7578,(R u65 Z33 65)⟩,⟨Z909,(R Z4907 u84 84),Z909,Z909⟩,⟨Z1712,(R Z5441 u96 96),Z1712,Z1712⟩,⟨(R Z2849 u56 56),(R Z6834 u104 104),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z294,Z4307,(R Z7759 u104 104),Z294⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5062 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1920,(R (R Z5593 u96 96) u100 100),Z1920,Z1920⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6952,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z446,(R (R Z4747 u12 12) u76 76),Z446,Z446⟩,⟨Z1317,(R Z5146 u84 84),Z1317,Z1317⟩,⟨Z2204,(R Z5681 u100 100),Z2204,Z2204⟩,⟨Z3505,Z7154,Z3505,Z3505⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4821 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5292,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z6720,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,Z7412,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4003 u12 12) u76 76) u100 100),Z7605,(R u65 Z66 65)⟩,⟨Z943,Z4931,Z943,Z943⟩,⟨(R Z1759 u100 100),Z5486,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z6864 u104 104),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4436 u96 96) u107 107),(R Z7826 u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R Z5082 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5613 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3353,Z6993,Z3353,Z3353⟩⟩,⟨⟨Z491,(R (R (R Z4764 u12 12) u76 76) u84 84),Z491,Z491⟩,⟨Z1361,(R Z5182 u84 84),Z1361,Z1361⟩,⟨Z2263,(R Z5707 u100 100),Z2263,Z2263⟩,⟨Z3545,(R Z7222 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R (R (R Z4840 u12 12) u76 76) u100 100) u107 107),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5342 u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2625,Z6744,Z2625,Z2625⟩,⟨Z3737,Z7454,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4044 u12 12) u76 76),Z7648,Z160⟩,⟨Z984,(R (R Z4982 u96 96) u107 107),Z984,Z984⟩,⟨(R Z1814 u100 100),(R Z5516 u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z3019 57),Z6894,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4492 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5102 u84 84) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z5633 u96 96),Z2052,Z2052⟩,⟨Z3412,Z7059,Z3412,Z3412⟩⟩,⟨⟨Z609,(R (R Z4784 u12 12) u76 76),Z609,Z609⟩,⟨Z1386,Z5211,Z1386,Z1386⟩,⟨(R u111 Z2332 111),Z5772,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3589,Z7294,Z3589,Z3589⟩⟩,⟨⟨(R Z808 u96 96),(R (R Z4861 u12 12) u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1592,Z5365,Z1592,Z1592⟩,⟨(R u116 Z2649 116),Z6780,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3801,Z7502,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7535,(R u65 Z20 65)⟩,⟨Z869,(R (R Z4889 u12 12) u76 76),Z869,Z869⟩,⟨(R u1 Z1672 1),(R Z5422 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2758,Z6812,Z2758,Z2758⟩⟩,⟨⟨Z266,(R Z4176 u84 84),Z7737,Z266⟩,⟨Z1073,Z5034,Z1073,Z1073⟩,⟨Z1893,Z5575,Z1893,Z1893⟩,⟨(R u116 Z3117 116),Z6934,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 Z1277 121),(R (R Z5130 u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5664 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3469,(R Z7102 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z663,(R (R Z4806 u12 12) u76 76),Z663,Z663⟩,⟨(R Z1418 u12 12),(R Z5254 u100 100),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5842,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3651,Z7356,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3983 u12 12) u76 76),Z7584,(R u1 Z37 1)⟩,⟨(R Z913 u84 84),(R Z4911 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1726,(R Z5449 u100 100),Z1726,Z1726⟩,⟨(R u120 Z2853 120),Z6841,(R u120 Z2853 120),(R u120 Z2853 120)⟩⟩,⟨⟨Z298,(R Z4319 u96 96),(R Z7771 u104 104),Z298⟩,⟨(R u94 Z1107 94),(R Z5066 u84 84),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1924,(R Z5600 u96 96),Z1924,Z1924⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4752 u12 12) u76 76) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u94 Z1326 94),(R (R Z5158 u84 84) u107 107),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R Z2212 u47 47),(R Z5687 u100 100),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3515,Z7175,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4827 u12 12) u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u94 Z1478 94),Z5305,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨Z3710,Z7419,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4016 u12 12) u76 76) u107 107),Z7614,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R Z4940 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1763,Z5498,Z1763,Z1763⟩,⟨(R u57 Z2945 57),(R Z6874 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4443 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5088 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R (R Z5618 u96 96) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3372,Z6997,Z3372,Z3372⟩⟩,⟨⟨Z512,(R (R Z4769 u12 12) u76 76),Z512,Z512⟩,⟨Z1370,(R Z5195 u96 96),Z1370,Z1370⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5727,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3551,(R Z7243 u104 104),Z3551,Z3551⟩⟩,⟨⟨Z761,(R (R (R Z4844 u12 12) u76 76) u100 100),Z761,Z761⟩,⟨Z1554,(R Z5346 u96 96),Z1554,Z1554⟩,⟨Z2633,Z6753,Z2633,Z2633⟩,⟨Z3756,Z7464,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4071 u96 96),Z7688,(R Z166 u12 12)⟩,⟨(R Z996 u52 52),(R Z4986 u96 96),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1819,(R Z5521 u100 100),Z1819,Z1819⟩,⟨(R u57 Z3029 57),Z6900,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4548,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),(R Z5113 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2083,(R Z5638 u96 96),Z2083,Z2083⟩,⟨Z3420,Z7064,Z3420,Z3420⟩⟩,⟨⟨Z620,(R (R Z4788 u12 12) u76 76),Z620,Z620⟩,⟨Z1390,(R Z5222 u96 96),Z1390,Z1390⟩,⟨(R u111 Z2430 111),Z5788,(R u111 Z2430 111),(R u111 Z2430 111)⟩,⟨Z3595,Z7299,Z3595,Z3595⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4866 u12 12) u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1600 u96 96),(R Z5382 u107 107),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2656,Z6786,Z2656,Z2656⟩,⟨Z3809,Z7508,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R Z7517 u104 104),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1605,Z5391,Z1605,Z1605⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6795,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4124 u84 84),Z7701,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1044,(R Z4994 u100 100),Z1044,Z1044⟩,⟨Z1827,(R Z5530 u100 100),Z1827,Z1827⟩,⟨(R u121 Z3045 121),Z6919,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4644,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R (R Z5118 u84 84) u96 96) u107 107),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u57 Z2099 57),(R Z5645 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3428,Z7073,Z3428,Z3428⟩⟩,⟨⟨Z641,(R (R Z4793 u12 12) u76 76),Z641,Z641⟩,⟨Z1395,(R (R Z5238 u96 96) u107 107),Z1395,Z1395⟩,⟨(R u111 Z2443 111),(R Z5812 u107 107),(R u111 Z2443 111),(R u111 Z2443 111)⟩,⟨Z3615,Z7313,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,Z7548,(R u65 Z26 65)⟩,⟨Z885,(R (R Z4897 u12 12) u76 76),Z885,Z885⟩,⟨(R u65 Z1694 65),(R Z5432 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6822,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z272,(R Z4204 u96 96),Z7748,Z272⟩,⟨Z1079,Z5049,Z1079,Z1079⟩,⟨Z1900,Z5586,Z1900,Z1900⟩,⟨(R u111 Z3256 111),(R Z6941 u104 104),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4738 u12 12) u76 76) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1290,(R (R Z5136 u84 84) u100 100),Z1290,Z1290⟩,⟨Z2171,(R Z5670 u100 100),Z2171,Z2171⟩,⟨Z3489,(R Z7132 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z680,(R (R Z4812 u12 12) u76 76),Z680,Z680⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z5266,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u57 Z2522 57),Z5864,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3663,Z7377,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3992 u12 12) u76 76),(R Z7592 u104 104),(R u1 Z42 1)⟩,⟨Z924,(R Z4916 u84 84),Z924,Z924⟩,⟨Z1743,Z5462,Z1743,Z1743⟩,⟨(R u120 Z2860 120),Z6848,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z315 7),Z4408,Z7797,(R u7 Z315 7)⟩,⟨(R u94 Z1116 94),(R Z5073 u84 84),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5606 u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3327,Z6976,Z3327,Z3327⟩⟩,⟨⟨Z484,(R (R (R Z4757 u12 12) u76 76) u84 84),Z484,Z484⟩,⟨Z1346,(R Z5170 u84 84),Z1346,Z1346⟩,⟨Z2247,(R Z5694 u100 100),Z2247,Z2247⟩,⟨Z3524,Z7202,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4832 u12 12) u76 76) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1487,Z5319,Z1487,Z1487⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6737,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3718,Z7437,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4026 u12 12) u76 76),Z7634,(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z4964,Z972,Z972⟩,⟨Z1773,(R (R Z5509 u96 96) u100 100),Z1773,Z1773⟩,⟨(R u121 Z2956 121),Z6887,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4455 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5093 u84 84) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2016 71),(R (R Z5624 u96 96) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3380,(R Z7027 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z519,(R (R (R Z4775 u12 12) u76 76) u107 107),Z519,Z519⟩,⟨Z1376,Z5200,Z1376,Z1376⟩,⟨Z2295,Z5745,Z2295,Z2295⟩,⟨Z3569,Z7261,Z3569,Z3569⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1568,(R Z5353 u100 100),Z1568,Z1568⟩,⟨(R u116 Z2642 116),Z6760,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3780,Z7490,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,Z7524,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z4881 u12 12) u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1616 64),Z5401,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6800,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4139 u84 84) u96 96),Z7714,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R Z5000 u100 100),Z1053,Z1053⟩,⟨Z1836,Z5541,Z1836,Z1836⟩,⟨(R u121 Z3057 121),Z6924,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,Z4687,Z387,Z387⟩,⟨(R u57 Z1248 57),(R (R Z5122 u84 84) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z5652 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,Z7078,Z3445,Z3445⟩⟩,⟨⟨Z649,(R (R Z4798 u12 12) u76 76),Z649,Z649⟩,⟨Z1401,(R Z5245 u96 96),Z1401,Z1401⟩,⟨(R u111 Z2451 111),Z5826,(R u111 Z2451 111),(R u111 Z2451 111)⟩,⟨Z3635,Z7332,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3939 u107 107),Z7568,(R u65 Z30 65)⟩,⟨Z897,(R Z4904 u84 84),Z897,Z897⟩,⟨(R u65 Z1701 65),(R Z5436 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,Z6831,Z2836,Z2836⟩⟩,⟨⟨Z289,(R Z4264 u96 96),(R Z7754 u104 104),Z289⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5059 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1911,(R (R Z5590 u96 96) u100 100),Z1911,Z1911⟩,⟨(R u64 (R u62 Z3267 62) 64),Z6949,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4743 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5142 u84 84),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5676 u100 100) u107 107),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3500,(R Z7147 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u94 Z686 94),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5284 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6716,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,Z7401,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z3998 u12 12) u76 76) u96 96),Z7598,(R u65 Z63 65)⟩,⟨Z938,Z4922,Z938,Z938⟩,⟨Z1756,(R Z5476 u107 107),Z1756,Z1756⟩,⟨Z2869,Z6856,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z319 71),(R Z4428 u96 96),(R Z7808 u104 104),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z5079 u84 84) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5610 u96 96),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨Z3341,Z6985,Z3341,Z3341⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1355,(R Z5177 u84 84),Z1355,Z1355⟩,⟨Z2254,(R Z5700 u100 100),Z2254,Z2254⟩,⟨Z3531,Z7208,Z3531,Z3531⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R (R Z4837 u12 12) u76 76) u96 96),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5338,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u116 Z2602 116),Z6741,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3725,Z7446,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4041 u12 12) u76 76),Z7645,(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,(R (R Z4979 u96 96) u100 100),Z978,Z978⟩,⟨Z1790,(R Z5513 u96 96),Z1790,Z1790⟩,⟨(R u121 Z2963 121),Z6891,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4467 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R Z5097 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2022 71),(R Z5630 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3386,Z7055,Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4780 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1381,Z5207,Z1381,Z1381⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),(R Z5755 u107 107),(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3579,Z7274,Z3579,Z3579⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z4858 u12 12) u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1579,(R Z5358 u100 100),Z1579,Z1579⟩,⟨(R u116 Z2646 116),Z6772,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3786,Z7495,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,Z7530,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R (R Z4885 u12 12) u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,(R Z5418 u96 96),Z1659,Z1659⟩,⟨(R (R Z2741 u54 54) u61 61),Z6808,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4163 u84 84),Z7733,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1067,(R Z5021 u107 107),Z1067,Z1067⟩,⟨Z1873,(R Z5558 u107 107),Z1873,Z1873⟩,⟨(R (R Z3095 u52 52) u58 58),Z6928,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u1 Z396 1),Z4715,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R (R Z5127 u84 84) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,(R Z5661 u100 100),Z2140,Z2140⟩,⟨Z3451,(R Z7090 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z653,(R (R Z4802 u12 12) u76 76),Z653,Z653⟩,⟨Z1409,(R Z5251 u100 100),Z1409,Z1409⟩,⟨Z2472,Z5837,Z2472,Z2472⟩,⟨Z3645,(R Z7338 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7579,(R u65 Z34 65)⟩,⟨Z910,(R (R Z4908 u84 84) u96 96),Z910,Z910⟩,⟨Z1713,(R Z5442 u96 96),Z1713,Z1713⟩,⟨(R Z2850 u56 56),Z6835,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z295,Z4308,(R Z7762 u104 104),Z295⟩,⟨Z1103,(R Z5063 u84 84),Z1103,Z1103⟩,⟨Z1921,(R (R Z5594 u96 96) u100 100),Z1921,Z1921⟩,⟨(R u64 (R u62 Z3280 62) 64),Z6953,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z457,(R (R Z4749 u12 12) u76 76),Z457,Z457⟩,⟨(R u94 Z1319 94),(R Z5151 u84 84),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2209,(R Z5682 u100 100),Z2209,Z2209⟩,⟨Z3506,(R Z7163 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4824 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u94 Z1474 94),Z5293,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u121 Z2550 121),Z6721,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3696,Z7413,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7607 u104 104),(R u65 Z67 65)⟩,⟨Z954,Z4932,Z954,Z954⟩,⟨(R Z1760 u100 100),Z5488,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z2939 57),Z6865,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4439 u96 96),Z7829,(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R Z5083 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),(R Z5615 u96 96),(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z3355,Z6994,Z3355,Z3355⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1363,(R Z5188 u84 84),Z1363,Z1363⟩,⟨(R Z2264 u12 12),Z5709,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3546,Z7223,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4841 u12 12) u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5343 u96 96) u107 107),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2626,Z6747,Z2626,Z2626⟩,⟨Z3738,Z7457,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4046 u12 12) u76 76),Z7654,(R Z162 u12 12)⟩,⟨Z987,(R Z4983 u96 96),Z987,Z987⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5517 u96 96),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3020 57),Z6895,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4500 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,(R (R Z5103 u84 84) u100 100),Z1182,Z1182⟩,⟨(R Z2053 u56 56),(R Z5634 u96 96),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3413,Z7060,Z3413,Z3413⟩⟩,⟨⟨Z612,(R (R Z4785 u12 12) u76 76),Z612,Z612⟩,⟨Z1387,Z5215,Z1387,Z1387⟩,⟨(R u111 Z2334 111),Z5777,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3591,Z7295,Z3591,Z3591⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z4862 u12 12) u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1594,Z5367,Z1594,Z1594⟩,⟨Z2651,Z6782,Z2651,Z2651⟩,⟨Z3803,Z7503,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z7539,(R u65 Z21 65)⟩,⟨Z875,(R (R Z4892 u12 12) u76 76),Z875,Z875⟩,⟨(R u1 Z1674 1),Z5425,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2761,(R Z6813 u104 104),Z2761,Z2761⟩⟩,⟨⟨Z267,(R Z4183 u84 84),Z7741,Z267⟩,⟨Z1074,Z5037,Z1074,Z1074⟩,⟨Z1894,Z5576,Z1894,Z1894⟩,⟨(R (R Z3120 u122 122) u128 128),Z6936,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4734 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5131 u84 84) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5665 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3470,(R Z7123 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4807 u12 12) u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1424,(R Z5256 u100 100),Z1424,Z1424⟩,⟨Z2507,Z5845,Z2507,Z2507⟩,⟨Z3653,(R Z7357 u104 104),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z3986 u12 12) u76 76),Z7588,(R u1 Z38 1)⟩,⟨(R Z914 u84 84),(R (R Z4912 u84 84) u107 107),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1729,(R Z5452 u100 100),Z1729,Z1729⟩,⟨(R u120 Z2854 120),Z6842,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 Z304 7),Z4364,Z7772,(R u7 Z304 7)⟩,⟨Z1108,(R Z5068 u84 84),Z1108,Z1108⟩,⟨Z1925,(R Z5601 u96 96),Z1925,Z1925⟩,⟨Z3321,Z6965,Z3321,Z3321⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4753 u12 12) u76 76) u84 84),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1328,(R (R Z5160 u84 84) u107 107),Z1328,Z1328⟩,⟨Z2242,(R Z5688 u100 100),Z2242,Z2242⟩,⟨Z3517,Z7181,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4828 u12 12) u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u94 Z1479 94),Z5308,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6732,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3712,Z7424,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4018 u12 12) u76 76),Z7619,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),Z4946,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1764 u100 100),Z5501,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z2946 57),Z6880,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4444 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R Z5089 u84 84) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),(R (R Z5619 u96 96) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3373,Z7005,Z3373,Z3373⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4771 u12 12) u76 76) u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,(R Z5196 u100 100),Z1372,Z1372⟩,⟨(R (R Z2291 u76 76) u107 107),Z5730,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3563,Z7249,Z3563,Z3563⟩⟩,⟨⟨Z762,(R (R (R Z4845 u12 12) u76 76) u100 100),Z762,Z762⟩,⟨Z1557,(R Z5347 u96 96),Z1557,Z1557⟩,⟨(R Z2634 u52 52),Z6754,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,(R Z7469 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4072 u96 96),Z7690,(R (R Z188 u76 76) u84 84)⟩,⟨Z1023,(R Z4987 u96 96),Z1023,Z1023⟩,⟨Z1820,(R Z5522 u100 100),Z1820,Z1820⟩,⟨(R u57 Z3030 57),Z6901,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4614 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R Z5114 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u57 Z2086 57),(R Z5639 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,Z7068,Z3422,Z3422⟩⟩,⟨⟨Z621,(R (R Z4789 u12 12) u76 76),Z621,Z621⟩,⟨Z1391,(R Z5223 u100 100),Z1391,Z1391⟩,⟨(R u111 Z2431 111),(R Z5794 u107 107),(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3596,Z7300,Z3596,Z3596⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4867 u12 12) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1601 u96 96),(R Z5384 u107 107),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2657,(R Z6788 u104 104),Z2657,Z2657⟩,⟨Z3818,Z7512,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7518,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1611,Z5392,Z1611,Z1611⟩,⟨(R u116 Z2694 116),Z6796,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z194,(R Z4127 u84 84),Z7705,Z194⟩,⟨Z1046,(R Z4995 u100 100),Z1046,Z1046⟩,⟨Z1829,(R Z5531 u100 100),Z1829,Z1829⟩,⟨(R u121 Z3046 121),Z6920,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4667,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R (R Z5119 u84 84) u96 96),Z1235,Z1235⟩,⟨(R u121 Z2115 121),(R Z5646 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3430,Z7074,Z3430,Z3430⟩⟩,⟨⟨Z644,(R (R Z4794 u12 12) u76 76),Z644,Z644⟩,⟨Z1396,(R Z5240 u96 96),Z1396,Z1396⟩,⟨(R u111 (R Z2448 u107 107) 111),(R Z5813 u107 107),(R u111 (R Z2448 u107 107) 111),(R u111 (R Z2448 u107 107) 111)⟩,⟨Z3620,Z7320,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,Z7551,(R u65 Z27 65)⟩,⟨Z887,(R (R Z4899 u12 12) u76 76),Z887,Z887⟩,⟨(R u65 Z1695 65),(R Z5433 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6825,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z286,Z4247,(R Z7749 u104 104),Z286⟩,⟨Z1082,Z5052,Z1082,Z1082⟩,⟨Z1902,(R (R Z5587 u96 96) u100 100),Z1902,Z1902⟩,⟨(R u111 Z3257 111),Z6942,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4739 u12 12) u76 76) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5137 u84 84) u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2177,(R (R Z5672 u100 100) u107 107),Z2177,Z2177⟩,⟨Z3491,Z7133,Z3491,Z3491⟩⟩,⟨⟨(R u94 Z681 94),(R (R (R Z4813 u12 12) u76 76) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z5275,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u121 Z2535 121),Z5871,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7378 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3994 u12 12) u76 76),Z7593,(R u1 Z43 1)⟩,⟨Z926,(R Z4917 u84 84),Z926,Z926⟩,⟨Z1744,Z5463,Z1744,Z1744⟩,⟨Z2862,Z6849,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z316 7),Z4415,(R Z7798 u104 104),(R u7 Z316 7)⟩,⟨(R u94 Z1119 94),(R (R Z5075 u84 84) u96 96),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5607 u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3328,Z6978,Z3328,Z3328⟩⟩,⟨⟨Z485,(R (R (R Z4758 u12 12) u76 76) u84 84),Z485,Z485⟩,⟨Z1347,(R Z5172 u84 84),Z1347,Z1347⟩,⟨Z2248,(R Z5696 u100 100),Z2248,Z2248⟩,⟨Z3525,Z7204,Z3525,Z3525⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4833 u12 12) u76 76) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1490,Z5320,Z1490,Z1490⟩,⟨(R u116 Z2589 116),Z6738,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3719,Z7440,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4027 u12 12) u76 76),Z7636,(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R Z4966 u96 96),Z973,Z973⟩,⟨Z1779,(R Z5510 u96 96),Z1779,Z1779⟩,⟨(R u121 Z2957 121),Z6888,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4456 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R Z5094 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5626 u96 96),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3382,Z7037,Z3382,Z3382⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4776 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1377,Z5201,Z1377,Z1377⟩,⟨Z2313,Z5748,Z2313,Z2313⟩,⟨Z3570,Z7265,Z3570,Z3570⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z4852 u12 12) u76 76),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1569,(R Z5355 u100 100),Z1569,Z1569⟩,⟨(R u116 Z2643 116),Z6764,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3782,Z7491,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,Z7525,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z4882 u12 12) u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,Z5407,Z1623,Z1623⟩,⟨Z2719,(R Z6801 u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4142 u84 84) u100 100),Z7719,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,Z5010,Z1056,Z1056⟩,⟨(R Z1839 u52 52),Z5549,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z3059 121),Z6925,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R (R Z5123 u84 84) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R Z5653 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3446,Z7085,Z3446,Z3446⟩⟩,⟨⟨Z650,(R (R Z4799 u12 12) u76 76),Z650,Z650⟩,⟨Z1403,(R Z5246 u96 96),Z1403,Z1403⟩,⟨(R u111 (R Z2452 u107 107) 111),Z5828,(R u111 (R Z2452 u107 107) 111),(R u111 (R Z2452 u107 107) 111)⟩,⟨Z3641,Z7333,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3974 u12 12) u76 76),Z7572,(R u65 Z31 65)⟩,⟨Z899,(R Z4905 u84 84),Z899,Z899⟩,⟨(R u65 Z1703 65),(R Z5437 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2838,Z6832,Z2838,Z2838⟩⟩,⟨⟨Z291,(R Z4266 u100 100),Z7755,Z291⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5060 u84 84) u96 96),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1914,(R (R Z5591 u96 96) u100 100),Z1914,Z1914⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6950,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z436,(R (R Z4745 u12 12) u76 76),Z436,Z436⟩,⟨(R u94 Z1315 94),(R Z5143 u84 84),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R (R Z2188 u110 110) u122 122),(R (R Z5678 u100 100) u107 107),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3501,Z7148,Z3501,Z3501⟩⟩,⟨⟨Z689,(R (R Z4819 u12 12) u76 76),Z689,Z689⟩,⟨(R (R Z1470 u30 30) u61 61),Z5287,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z6717,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,Z7404,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z3999 u12 12) u76 76) u96 96),(R Z7600 u104 104),(R u65 Z64 65)⟩,⟨Z940,(R Z4924 u96 96),Z940,Z940⟩,⟨Z1757,(R Z5479 u107 107),Z1757,Z1757⟩,⟨Z2877,(R Z6858 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z320 71),(R Z4431 u96 96),Z7822,(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5080 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5611 u96 96),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3351,Z6988,Z3351,Z3351⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R Z4762 u12 12) u76 76) u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1358,(R Z5178 u84 84),Z1358,Z1358⟩,⟨Z2256,(R Z5703 u100 100),Z2256,Z2256⟩,⟨Z3533,Z7216,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4838 u12 12) u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5340 u96 96) u100 100),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6742,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3733,(R Z7448 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4042 u12 12) u76 76),Z7646,(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,(R Z4980 u96 96),Z981,Z981⟩,⟨Z1791,(R Z5514 u96 96),Z1791,Z1791⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6892,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4468 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R Z5100 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5631 u96 96),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3388,Z7056,Z3388,Z3388⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4782 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1384,(R Z5209 u96 96),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5759 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3581,(R Z7283 u104 104),Z3581,Z3581⟩⟩,⟨⟨(R Z806 u76 76),(R (R (R Z4859 u12 12) u76 76) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1590,(R Z5361 u100 100),Z1590,Z1590⟩,⟨(R u116 Z2647 116),Z6775,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3789,(R Z7496 u104 104),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,Z7531,(R u1 Z18 1)⟩,⟨Z859,(R (R Z4887 u12 12) u76 76),Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5419 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6810,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4167 u84 84),Z7734,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,(R Z5027 u107 107),Z1070,Z1070⟩,⟨Z1876,Z5564,Z1876,Z1876⟩,⟨(R u116 Z3105 116),Z6932,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4716,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),(R (R Z5128 u84 84) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R Z5662 u100 100),Z2151,Z2151⟩,⟨Z3454,Z7097,Z3454,Z3454⟩⟩,⟨⟨Z654,(R (R Z4803 u12 12) u76 76),Z654,Z654⟩,⟨Z1412,(R Z5252 u100 100),Z1412,Z1412⟩,⟨(R u64 Z2474 64),Z5838,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3647,Z7342,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3980 u12 12) u76 76) u84 84),Z7581,Z35⟩,⟨(R Z911 u84 84),(R (R Z4909 u84 84) u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1723,(R Z5447 u100 100),Z1723,Z1723⟩,⟨Z2851,Z6839,Z2851,Z2851⟩⟩,⟨⟨Z296,Z4311,Z7765,Z296⟩,⟨(R u94 Z1104 94),(R (R Z5064 u84 84) u107 107),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1922,(R (R Z5596 u96 96) u100 100),Z1922,Z1922⟩,⟨Z3317,Z6955,Z3317,Z3317⟩⟩,⟨⟨Z459,(R (R Z4750 u12 12) u76 76),Z459,Z459⟩,⟨Z1322,(R Z5155 u84 84),Z1322,Z1322⟩,⟨(R Z2210 u47 47),(R Z5683 u100 100),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3509,(R Z7166 u104 104),Z3509,Z3509⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4825 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u94 Z1475 94),Z5296,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u121 Z2551 121),Z6724,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3707,Z7416,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4010 u12 12) u76 76),Z7608,(R u65 Z68 65)⟩,⟨Z958,Z4935,Z958,Z958⟩,⟨(R Z1761 u100 100),Z5492,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2940 57),Z6868,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4440 u96 96),(R Z7845 u104 104),(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R Z5086 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,(R Z5616 u96 96),Z1977,Z1977⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩,⟨⟨Z493,(R (R (R Z4767 u12 12) u76 76) u84 84),Z493,Z493⟩,⟨Z1368,(R Z5192 u84 84),Z1368,Z1368⟩,⟨Z2280,(R Z5717 u107 107),Z2280,Z2280⟩,⟨Z3547,Z7232,Z3547,Z3547⟩⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R (R Z4842 u12 12) u76 76) u100 100),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z5344 u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2629,Z6750,Z2629,Z2629⟩,⟨Z3739,Z7461,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4047 u12 12) u76 76),(R Z7668 u104 104),(R Z163 u12 12)⟩,⟨(R Z992 u52 52),(R Z4984 u96 96),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5519 u96 96),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3021 57),(R Z6896 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4508 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,(R Z5107 u84 84),Z1193,Z1193⟩,⟨(R Z2054 u56 56),(R Z5636 u96 96),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3415,Z7061,Z3415,Z3415⟩⟩,⟨⟨Z615,(R (R (R Z4786 u12 12) u76 76) u96 96),Z615,Z615⟩,⟨Z1388,Z5216,Z1388,Z1388⟩,⟨(R u111 Z2336 111),Z5781,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3593,Z7297,Z3593,Z3593⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z4863 u12 12) u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1597,Z5368,Z1597,Z1597⟩,⟨Z2652,Z6783,Z2652,Z2652⟩,⟨Z3805,Z7505,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R Z7541 u104 104),(R u65 Z22 65)⟩,⟨Z877,(R (R Z4893 u12 12) u76 76),Z877,Z877⟩,⟨(R u1 Z1675 1),Z5426,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2764,Z6814,Z2764,Z2764⟩⟩,⟨⟨Z268,(R Z4184 u84 84),Z7742,Z268⟩,⟨Z1075,Z5040,Z1075,Z1075⟩,⟨Z1897,Z5579,Z1897,Z1897⟩,⟨Z3211,Z6937,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4735 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5132 u84 84) u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5666 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3471,Z7128,Z3471,Z3471⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4808 u12 12) u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5257 u100 100),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u57 Z2509 57),Z5848,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3656,Z7358,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z3988 u12 12) u76 76),Z7589,(R u1 Z39 1)⟩,⟨(R Z916 u84 84),(R Z4913 u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1734,(R Z5453 u100 100),Z1734,Z1734⟩,⟨(R u120 Z2855 120),(R Z6843 u104 104),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 Z305 7),Z4367,(R Z7777 u104 104),(R u7 Z305 7)⟩,⟨(R u94 Z1110 94),(R Z5069 u84 84),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1928,(R Z5602 u96 96),Z1928,Z1928⟩,⟨Z3322,Z6967,Z3322,Z3322⟩⟩,⟨⟨Z472,(R (R (R Z4754 u12 12) u76 76) u84 84),Z472,Z472⟩,⟨(R u94 Z1331 94),(R (R Z5163 u84 84) u107 107),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2243,(R Z5689 u100 100),Z2243,Z2243⟩,⟨Z3519,Z7189,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z4829 u12 12) u76 76) u96 96) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u94 Z1481 94),Z5312,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6733,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3713,Z7427,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4019 u12 12) u76 76),(R Z7623 u104 104),Z88⟩,⟨(R Z968 u84 84),(R Z4953 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1765,Z5502,Z1765,Z1765⟩,⟨(R u57 Z2947 57),Z6884,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4447 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5090 u84 84) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),(R (R Z5620 u96 96) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3375,Z7012,Z3375,Z3375⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4772 u12 12) u76 76) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,Z5197,Z1373,Z1373⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5733,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3564,Z7250,Z3564,Z3564⟩⟩,⟨⟨Z768,(R (R (R Z4847 u12 12) u76 76) u100 100),Z768,Z768⟩,⟨Z1560,(R Z5350 u96 96),Z1560,Z1560⟩,⟨(R Z2635 u52 52),Z6756,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3775,Z7470,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4095,Z7691,(R (R Z190 u84 84) u100 100)⟩,⟨Z1025,(R Z4989 u96 96),Z1025,Z1025⟩,⟨Z1822,(R Z5525 u100 100),Z1822,Z1822⟩,⟨(R u57 Z3032 57),Z6904,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4616 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5115 u84 84) u96 96) u100 100),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u57 Z2089 57),(R Z5641 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,Z7069,Z3424,Z3424⟩⟩,⟨⟨Z625,(R (R (R Z4790 u12 12) u76 76) u107 107),Z625,Z625⟩,⟨Z1392,Z5233,Z1392,Z1392⟩,⟨(R u111 Z2435 111),(R Z5800 u107 107),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3610,(R Z7302 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1602 u96 96),(R Z5385 u107 107),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2658,Z6789,Z2658,Z2658⟩,⟨Z3821,Z7513,Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35197 ok35197)
