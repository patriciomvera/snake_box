import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s34637 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1053952271081603083) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 15435874400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128657491845314) (lf 828737105206640648) (lf 128657491845314) (lf 128657491845314)) (node (lf 2056419) (lf 6789194543922755797030) (lf 2056419) (lf 2056419))) (node (node (lf 94568470126724) (lf 8634112137980363456536) (lf 94568470126724) (lf 94568470126724)) (node (lf 1482805) (lf 1130485979237498892) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 7453232280287582666764) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 7674701319752812838968) (lf 3227913) (lf 3227913))) (node (node (lf 47832446984211) (lf 963864884700430380) (lf 47832446984211) (lf 47832446984211)) (node (lf 9224227824150620029098) (lf 1130500274633703462) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 7453313349478921994260) (lf 1826911) (lf 1826911)) (lf 3309873)) (node (node (lf 846763051944411276) (lf 8634112154473037873206) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7822338331541218279556) (lf 6272523563778688778248) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 84669374955546) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 1597587) (lf 8486204919017992585240) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 1144024264971386952) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 8191246156226359771144) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023639) (lf 7453376409769309945894) (lf 2023639) (lf 2023639))) (node (node (lf 139273) (lf 7896026204447548293148) (lf 139273) (lf 139273)) (node (lf 31339772698647) (lf 1130494775867523092) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 7305766414088694906892) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 8191291218610912624696) (lf 3178773) (lf 3178773))) (node (node (lf 1677893641) (lf 119858847760436) (lf 1677893641) (lf 1677893641)) (node (lf 1432179320012849198) (lf 1130517867088445482) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 14967070935) (lf 7674755343157132083220) (lf 14967070935) (lf 14967070935)) (lf 3506491)) (node (node (lf 158336117080080) (lf 8633995063081749282874) (lf 158336117080080) (lf 158336117080080)) (node (lf 98531217821735768226848774) (lf 666607518621007880) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630361895557480490) (lf 7674728324857902694426) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309929))) (node (node (node (lf 13221568645) (lf 8486313005409049673752) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 1144031961552781398) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 6789068428839538032652) (lf 6376005711) (lf 6376005711)) (node (lf 1941725) (lf 7305766430581369323562) (lf 1941725) (lf 1941725))) (node (node (lf 12013756563) (lf 126454307012636) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 1130512368188047382) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761481) (lf 6789077440436839301140) (lf 1761481) (lf 1761481)) (node (lf 3326235) (lf 909831585313407038) (lf 3326235) (lf 3326235))) (node (node (lf 32437539397651) (lf 9371909858729212428340) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624713411) (lf 138001058168888) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 7453232285785140805654) (lf 15772459235) (lf 15772459235)) (lf 3260743)) (node (node (lf 10773132750418740527108) (lf 119860189937736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 693629116385280008) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676909) (lf 891806189405683748) (lf 15906676909) (lf 15906676909)) (lf 3539315))) (node (node (node (lf 13490135177) (lf 128653061865496) (lf 13490135177) (lf 13490135177)) (node (lf 1466419) (lf 1130484879457419272) (lf 1466419) (lf 1466419)) (node (lf 12396644407632368042000) (lf 693631310845132812) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3162371) (lf 8191210149419573297200) (lf 3162371) (lf 3162371))) (node (node (lf 99516339658901) (lf 7822230229749414133804) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515701) (lf 1130525562596212762) (lf 1515701) (lf 1515701)) (node (lf 121510733373595) (lf 792714901499183124) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227943) (lf 8781560015069509140550) (lf 3227943) (lf 3227943))) (node (node (lf 14698373275) (lf 117659958689846) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 1130525565549002822) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 129757741859012) (lf 7453367393773962166294) (lf 129757741859012) (lf 129757741859012)) (lf 3211601)) (node (node (lf 11879637129) (lf 125358553464916) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 747672311913824264) (lf 1663051) (lf 1663051)) (node (lf 16040960177) (lf 909834881834975268) (lf 16040960177) (lf 16040960177)) (lf 12214255627)))) (node (node (node (node (lf 548869) (lf 117654187327499) (lf 548869) (lf 548869)) (node (lf 102815948431523) (lf 128658162139236) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 7453340364479616499720) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7305739406784581795878) (lf 1859763) (lf 1859763))) (node (node (lf 139275) (lf 94568469331996) (lf 139275) (lf 139275)) (node (lf 1387139475112869908) (lf 1130496974353940492) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1744981) (lf 7453250294686092181516) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 7453367412465659838520) (lf 3178765) (lf 3178765))) (node (node (lf 10256777044238889312262) (lf 1144008871808598060) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227823600260169882) (lf 1130512369261789222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690001999) (lf 7305766418486741418004) (lf 53332690001999) (lf 53332690001999)) (lf 3473717)) (node (node (lf 8117414155484147122316) (lf 116560715481146) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412670172896167501956) (lf 7453115184498247565320) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 7453250302382673575962) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162463))) (node (node (node (lf 872488965) (lf 6715389545532692463640) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 1026932871938179148) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510062301325) (lf 8191264170624869285896) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114783927) (lf 7674755353052736733222) (lf 17114783927) (lf 17114783927))) (node (node (lf 663569) (lf 102265050841116) (lf 663569) (lf 663569)) (node (lf 34638307581975) (lf 1130512368053829652) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 7305793435686459179020) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162391) (lf 7305793463174249873470) (lf 3162391) (lf 3162391))) (node (node (lf 84122774184073) (lf 128654940913716) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325111) (lf 1130504673351368752) (lf 12819325111) (lf 12819325111)) (node (lf 6510338129) (lf 936830093333495828) (lf 6510338129) (lf 6510338129)) (lf 3244351)) (node (node (lf 2885984291) (lf 8412697184591615311930) (lf 2885984291) (lf 2885984291)) (node (lf 126457260597442) (lf 7010438362724686807048) (lf 126457260597442) (lf 126457260597442)) (node (lf 9224444023324234498250) (lf 891797395594592282) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457387))) (node (node (node (lf 73735) (lf 7822239225953552613400) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 1035947767908532314) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 7453151215494289850380) (lf 7449731147) (lf 7449731147)) (node (lf 2089087) (lf 7453367404769078444074) (lf 2089087) (lf 2089087))) (node (node (lf 46731190542357) (lf 9371846795140289593372) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 137998776467478) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745049) (lf 675621314945531924) (lf 1745049) (lf 1745049)) (node (lf 3178785) (lf 1071961172301643838) (lf 3178785) (lf 3178785))) (node (node (lf 10404224881745549475850) (lf 8634103146174271488052) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 14161600707) (lf 1130514569895690302) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7010555464011580047382) (lf 15504007363) (lf 15504007363)) (lf 3457353)) (node (node (lf 30239724199971) (lf 128656283091016) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101532530700077006856) (lf 882780298319003656) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 61030076833871) (lf 855780690384781348) (lf 61030076833871) (lf 61030076833871)) (lf 3219847))) (node (node (node (lf 352267) (lf 8412670144302153367576) (lf 352267) (lf 352267)) (node (lf 3691405347) (lf 1130494775062216712) (lf 3691405347) (lf 3691405347)) (node (lf 5839167571) (lf 7010456379322219577356) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 7674728336952530599984) (lf 3227907) (lf 3227907))) (node (node (lf 117108525670533) (lf 109962706092076) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 138000118136868) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675210) (lf 999880487445233684) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162411) (lf 8781650087062056714310) (lf 3162411) (lf 3162411))) (node (node (lf 1946378261) (lf 126456051843126) (lf 1946378261) (lf 1946378261)) (node (lf 125907840311491) (lf 1130525565817438282) (lf 125907840311491) (lf 125907840311491)) (node (lf 15839568068) (lf 7674737329858134196246) (lf 15839568068) (lf 15839568068)) (lf 3375445)) (node (node (lf 12349472934) (lf 119861129461846) (lf 12349472934) (lf 12349472934)) (node (lf 58829979639883) (lf 7453250292487068925960) (lf 58829979639883) (lf 58829979639883)) (node (lf 15973843120) (lf 909835981346619428) (lf 15973843120) (lf 15973843120)) (lf 12482723851)))) (node (node (node (node (lf 286739) (lf 6641530511643681980440) (lf 286739) (lf 286739)) (node (lf 128654404575394) (lf 139653681234026) (lf 128654404575394) (lf 128654404575394)) (node (lf 1495237412451287052) (lf 8781505937789120135176) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523800679) (lf 828753597881057318) (lf 8523800679) (lf 8523800679))) (node (node (lf 647179) (lf 98966515908636) (lf 647179) (lf 647179)) (node (lf 103916265447573) (lf 1130512367516958732) (lf 103916265447573) (lf 103916265447573)) (node (lf 186922681532436) (lf 8781415867995595816972) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293453) (lf 7674737348549831868472) (lf 3293453) (lf 3293453))) (node (node (lf 14429905047) (lf 8043600170231632674868) (lf 14429905047) (lf 14429905047)) (node (lf 12685058221) (lf 137999850209318) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 855765300040679444) (lf 69825364451415) (lf 69825364451415)) (lf 3408183)) (node (node (lf 1826971) (lf 125356808634426) (lf 1826971) (lf 1826971)) (node (lf 56630151028807) (lf 6124985639985762959368) (lf 56630151028807) (lf 56630151028807)) (node (lf 197919140266084) (lf 7305703371390492999706) (lf 197919140266084) (lf 197919140266084)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 7895981166252251250712) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 1144030862041153620) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132676) (lf 936823496263729160) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2015416) (lf 999890383721447462) (lf 2015416) (lf 2015416))) (node (node (lf 1812111379) (lf 8633913981795782049820) (lf 1812111379) (lf 1812111379)) (node (lf 93696104703966975552176150) (lf 1130488178931875862) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14967038151) (lf 7453376395475658784780) (lf 14967038151) (lf 14967038151)) (node (lf 3293463) (lf 882809987549134910) (lf 3293463) (lf 3293463))) (node (node (lf 10268893321) (lf 9371846808334429126708) (lf 10268893321) (lf 10268893321)) (node (lf 139650796044470) (lf 1130514568956166192) (lf 139650796044470) (lf 139650796044470)) (node (lf 1859683) (lf 693636812966674454) (lf 1859683) (lf 1859683)) (lf 3547567)) (node (node (lf 15235080355) (lf 1144016568389992506) (lf 15235080355) (lf 15235080355)) (node (lf 1646665) (lf 7674521149379438624776) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 8781559990880253329434) (lf 1941739) (lf 1941739)) (lf 3244399))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (node (lf 7449600047) (lf 9371981937213971415130) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 8781316788803793485836) (lf 1712209) (lf 1712209)) (node (lf 69826438225983) (lf 7674755355251759988778) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83417800140907063963435012) (lf 8486457122796149047324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772813337) (lf 1130496975293464602) (lf 31339772813337) (lf 31339772813337)) (node (lf 52232909905947) (lf 6789095454835348815892) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293473) (lf 891820485338775620) (lf 3293473) (lf 3293473))) (node (node (lf 10537361555) (lf 7527109351664846848054) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1130534361105285182) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 7305739397988488773654) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260747)) (node (node (lf 10847144912192639614982) (lf 119860458373196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399367) (lf 999873890375467016) (lf 14027399367) (lf 14027399367)) (node (lf 13503584176538181550126) (lf 909828284765110308) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 10200743943))) (node (node (node (lf 42333143932933) (lf 9371909843336049639448) (lf 42333143932933) (lf 42333143932933)) (node (lf 12148170915) (lf 1130511267736879112) (lf 12148170915) (lf 12148170915)) (node (lf 5839151171) (lf 7674539165976971395084) (lf 5839151171) (lf 5839151171)) (node (lf 3293443) (lf 891809490222497840) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 119858310889516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414164371814563866) (lf 138001863180324) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956382669815962) (lf 6494019607249497178132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309867) (lf 999913473465630800) (lf 3309867) (lf 3309867))) (node (node (lf 1279038238836817932) (lf 7896125297933001785398) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 112713432342661) (lf 138002668781648) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731273252903) (lf 7674755344256643710998) (lf 57731273252903) (lf 57731273252903)) (lf 3490133)) (node (node (lf 1400875) (lf 128657222615126) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 7305703361494888349704) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 936859778536783908) (lf 811091) (lf 811091)) (lf 786439)))) (node (node (node (node (lf 1204357) (lf 7526974227183351070744) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 963880277863219272) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 8191237149027105013768) (lf 114912724082829) (lf 114912724082829)) (node (lf 7986798647) (lf 7453340380972290916390) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 6863008536317934354460) (lf 1140957193) (lf 1140957193)) (node (lf 103366241173652) (lf 1130534357749841932) (lf 103366241173652) (lf 103366241173652)) (node (lf 14832804037) (lf 792710507210866700) (lf 14832804037) (lf 14832804037)) (node (lf 3244303) (lf 7674755362948341383224) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 1130507971483648042) (lf 1564735) (lf 1564735)) (node (lf 12913288357932669026382) (lf 8191237155624174780436) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3277113)) (node (node (lf 122058542629014) (lf 8043681238323460374586) (lf 122058542629014) (lf 122058542629014)) (node (lf 56630687948871) (lf 7305577260705321746440) (lf 56630687948871) (lf 56630687948871)) (node (lf 61030076604459) (lf 7674674281662374150170) (lf 61030076604459) (lf 61030076604459)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 6715425574329711493144) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486540) (lf 8634058128869695373398) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854107422429315212) (lf 666609713080860684) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056379) (lf 792726999885283370) (lf 2056379) (lf 2056379))) (node (node (lf 12013707411) (lf 117658213859356) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1130500273559961622) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 8191264172823892541452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 891817186803892286) (lf 3195163) (lf 3195163))) (node (node (lf 12416393365) (lf 8486457135990288580660) (lf 12416393365) (lf 12416393365)) (node (lf 5570601027) (lf 1130507972423172152) (lf 5570601027) (lf 5570601027)) (node (lf 7181492323) (lf 909809593067274262) (lf 7181492323) (lf 7181492323)) (lf 3342661)) (node (node (lf 29140078338083) (lf 9371999934020294885434) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729796874311) (lf 7231817306008113594376) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941733) (lf 855775192826560548) (lf 1941733) (lf 1941733)) (lf 3359091))) (node (node (node (lf 9740205143286557491204) (lf 119856968712216) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369121227842879504) (lf 1144039658134208608) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 101553310987325458780586000) (lf 6493929530858903093260) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1148555360443678910) (lf 936842187961401386) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 99516071190675) (lf 1035913683048071196) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 1130511268944838682) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 7453178241490100633620) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260709) (lf 999906876395864132) (lf 3260709) (lf 3260709))) (node (node (lf 120407060603027) (lf 9371783759039157452854) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042086981) (lf 1130525565414785092) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603338648727339076) (lf 7453340372176197894166) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3457357)) (node (node (lf 15503515811) (lf 139651667968076) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 7305658325498614562824) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 891817184522125348) (lf 17114718439) (lf 17114718439)) (lf 900814488306286603))) (node (node (node (lf 81000834017446539126980612) (lf 1035911484024815640) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1130525561388253192) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 891789696731217932) (lf 14295916739) (lf 14295916739)) (node (lf 3416479) (lf 936845486496284720) (lf 3416479) (lf 3416479))) (node (node (lf 7822230220957885309060) (lf 139649520484396) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916399648923) (lf 138003608223780) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832804045) (lf 7010555462912068419604) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 103914386186381) (lf 8486484158687564480566) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747289221) (lf 138004682096744) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407143526599) (lf 936831192845123606) (lf 131407143526599) (lf 131407143526599)) (lf 3424599)) (node (node (lf 58827026554915) (lf 126458467762266) (lf 58827026554915) (lf 58827026554915)) (node (lf 129207314768067) (lf 7231952413996934955016) (lf 129207314768067) (lf 129207314768067)) (node (lf 2056439) (lf 114356189265956) (lf 2056439) (lf 2056439)) (lf 15704342535))))) (node (node (node (node (node (lf 90117) (lf 1026932871938015243) (lf 90117) (lf 90117)) (node (lf 90068884532267570048622602) (lf 15704342624) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1679437) (lf 8781478916191355863048) (lf 1679437) (lf 1679437)) (node (lf 2056403) (lf 7453277330577507614758) (lf 2056403) (lf 2056403))) (node (node (lf 112160656171140) (lf 9371981900930087698456) (lf 112160656171140) (lf 112160656171140)) (node (lf 29140480991253) (lf 1130488178260787212) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698569923) (lf 7010528436916257636364) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 8191210153817619808312) (lf 3260681) (lf 3260681))) (node (node (lf 10256632912558071889926) (lf 9371909854331165917228) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9224227824150620029082) (lf 1130504672680280102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690034775) (lf 7674674278363839266836) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 990878240020267148) (lf 9371981917422762115126) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412634141899923931268) (lf 6493884492663606050824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846534) (lf 6789149501329412243482) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473755))) (node (node (node (lf 1597603) (lf 8633778871607937433624) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458404) (lf 8634112164368642523208) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510062301381) (lf 891787499989942280) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023607) (lf 7674737338654227218470) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 8043600157037493141532) (lf 3288473609) (lf 3288473609)) (node (lf 65424767508519) (lf 1130496974890811412) (lf 65424767508519) (lf 65424767508519)) (node (lf 52232641372183) (lf 7453340366678639755276) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195157) (lf 936849884542795832) (lf 3195157) (lf 3195157))) (node (node (lf 3825410069) (lf 12080382004) (lf 3825410069) (lf 3825410069)) (node (lf 1432213954964701230) (lf 1130525563669954602) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 17114587355) (lf 8191264177221939052564) (lf 17114587355) (lf 17114587355)) (lf 3522875)) (node (node (lf 158336117047312) (lf 8043744288718243676218) (lf 158336117047312) (lf 158336117047312)) (node (lf 98531217821735768159698950) (lf 6272568599774962565128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 882790196339834906) (lf 131407411962059) (lf 131407411962059)) (lf 3342697))) (node (node (node (lf 10000375941) (lf 8633886957998994522136) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 9371972927815693402198) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 7010429357724455305228) (lf 7449747535) (lf 7449747535)) (node (lf 1941693) (lf 7453340383171314171946) (lf 1941693) (lf 1941693))) (node (node (lf 7748434236364146507923) (lf 128653330300956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 1130514567211335702) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761433) (lf 7010438369321756573716) (lf 1761433) (lf 1761433)) (node (lf 3375389) (lf 8781560010671462629438) (lf 3375389) (lf 3375389))) (node (node (lf 50029725442067) (lf 981883681256456244) (lf 50029725442067) (lf 50029725442067)) (node (lf 14161584323) (lf 1130534360702631992) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 6494019608349008805910) (lf 15369789635) (lf 15369789635)) (lf 3293511)) (node (node (lf 10773348923200854310916) (lf 13422559304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729259970569) (lf 747672307484622856) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906480301) (lf 909820588183601188) (lf 15906480301) (lf 15906480301)) (lf 3252619))) (node (node (node (lf 109961364447364) (lf 139648178307096) (lf 109961364447364) (lf 109961364447364)) (node (lf 3691421747) (lf 1130485978969063432) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 6125012663782550487052) (lf 14027432137) (lf 14027432137)) (node (lf 3187075) (lf 855780693203468336) (lf 3187075) (lf 3187075))) (node (node (lf 117108525703317) (lf 8633886968994110799916) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622745) (lf 137999044902938) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 855765297221894164) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260711) (lf 8191291226307494019142) (lf 3260711) (lf 3260711))) (node (node (lf 120409073868947) (lf 119858981978166) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943860034904068) (lf 138001997692998) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15839568098) (lf 7674728322658879438870) (lf 15839568098) (lf 15839568098)) (lf 3244369)) (node (node (lf 12416508041) (lf 126458065109076) (lf 12416508041) (lf 12416508041)) (node (lf 50033081294923) (lf 8781397851398063046664) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040730801) (lf 936856480001851428) (lf 16040730801) (lf 16040730801)) (lf 981884780365135879)))) (node (node (node (node (lf 155659) (lf 1053967664244621323) (lf 155659) (lf 155659)) (node (lf 129205167038635) (lf 139653278580836) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388872717) (lf 7674701293364533772296) (lf 44535388872717) (lf 44535388872717)) (node (lf 1728691) (lf 7453313359374526644262) (lf 1728691) (lf 1728691))) (node (node (lf 385041) (lf 7379472334386467536924) (lf 385041) (lf 385041)) (node (lf 11363446580124630417428) (lf 1130500272888872972) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 186922681647172) (lf 7674611223571009454092) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195149) (lf 7674728341350577111096) (lf 3195149) (lf 3195149))) (node (node (lf 10256777044238822162438) (lf 9371972904725949218860) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12685107381) (lf 1130514568285077542) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 7453340371076686266388) (lf 69825498701911) (lf 69825498701911)) (lf 3506485)) (node (node (lf 990895282651824268) (lf 117660227125306) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1630279) (lf 7674476113383164837896) (lf 1630279) (lf 1630279)) (node (lf 1108016365720617126) (lf 7674611231267590848538) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 94568200896536) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059277) (lf 1053954470105055308) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306155323533) (lf 909801898499457032) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577781975) (lf 8191264187117543702566) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436219409) (lf 7379535384781250838556) (lf 5436219409) (lf 5436219409)) (node (lf 65424633159703) (lf 1130514567077117972) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248573974) (lf 7453367388276404027404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211543) (lf 7453367415764194721854) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462613) (lf 139650057355316) (lf 101715094462613) (lf 101715094462613)) (node (lf 140200551866551) (lf 1130507971886301232) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510338129) (lf 999880488116797460) (lf 6510338129) (lf 6510338129)) (lf 3277119)) (node (node (lf 2886000675) (lf 8486484160886587736122) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575462789314) (lf 7231799291609604079624) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9224444023324234498218) (lf 7674755346455666966554) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506539))) (node (node (node (lf 188423) (lf 8633895965198249279512) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 1144034160576036954) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 7674512144379207122956) (lf 6375989319) (lf 6375989319)) (node (lf 8523735135) (lf 7453376411968333201450) (lf 8523735135) (lf 8523735135))) (node (node (lf 29138736029701) (lf 7896161312436369653788) (lf 29138736029701) (lf 29138736029701)) (node (lf 9076653869361651826838) (lf 1130534358420930582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1646745) (lf 693635708891643924) (lf 1646745) (lf 1646745)) (node (lf 3211553) (lf 7453376426261984362564) (lf 3211553) (lf 3211553))) (node (node (lf 10404368996933625331722) (lf 8634112153373526245428) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 15235342531) (lf 1130517868430622782) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7453277321781414592534) (lf 15504007331) (lf 15504007331)) (lf 3162443)) (node (node (lf 56628540203047) (lf 139651399532616) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912455614661) (lf 891787497707962376) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324303) (lf 891809487940616228) (lf 69826438324303) (lf 69826438324303)) (lf 3416479))) (node (node (node (lf 614411) (lf 8486457120597125791768) (lf 614411) (lf 614411)) (node (lf 3959840787) (lf 1130496974085505032) (lf 3959840787) (lf 3959840787)) (node (lf 6107603027) (lf 7231817308207136849932) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 882802290967740464) (lf 3252619) (lf 3252619))) (node (node (lf 117110136348821) (lf 112161729380396) (lf 117110136348821) (lf 117110136348821)) (node (lf 32439015923739) (lf 138000520839204) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 6272640663966070390804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 8191291228506517274698) (lf 3195179) (lf 3195179))) (node (node (lf 1946378253) (lf 128655075131446) (lf 1946378253) (lf 1946378253)) (node (lf 125908377182403) (lf 138002266128458) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 8191246163922941165590) (lf 1892455) (lf 1892455)) (lf 3391829)) (node (node (lf 11812520072) (lf 14362083414) (lf 11812520072) (lf 11812520072)) (node (lf 58829979607107) (lf 7674611221371986198536) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973613744) (lf 936857579513495588) (lf 15973613744) (lf 15973613744)) (lf 14227767307)))) (node (node (node (node (lf 548883) (lf 6715317487938654404632) (lf 548883) (lf 548883)) (node (lf 128655344107691) (lf 8043699260418551283784) (lf 128655344107691) (lf 128655344107691)) (node (lf 1495239061920055308) (lf 7305793433487435923464) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523800663) (lf 8781478932684030279718) (lf 8523800663) (lf 8523800663))) (node (node (lf 385031) (lf 7379508363183486566428) (lf 385031) (lf 385031)) (node (lf 103366442524850) (lf 1130514566540247052) (lf 103366442524850) (lf 103366442524850)) (node (lf 14832804051) (lf 7010555458514021908492) (lf 14832804051) (lf 14832804051)) (node (lf 3326221) (lf 8191246182614638837816) (lf 3326221) (lf 3326221))) (node (node (lf 963870386017198226) (lf 819754094670823476) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058205) (lf 1130534359494672422) (lf 12685058205) (lf 12685058205)) (node (lf 69825364451407) (lf 7305793440084505690132) (lf 69825364451407) (lf 69825364451407)) (lf 3424567)) (node (node (lf 1564823) (lf 126456320278586) (lf 1564823) (lf 1564823)) (node (lf 56630687899719) (lf 6272559592575707807752) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621353597059760200) (lf 7453277323980437848090) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 774702705234247704) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580123788) (lf 981902372954128470) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8117504253868195217548) (lf 999873891047030792) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2089211) (lf 8781650069469870669862) (lf 2089211) (lf 2089211))) (node (node (lf 1812127763) (lf 109961632350236) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 137998775910422) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038103) (lf 7674737324360576057356) (lf 14967038103) (lf 14967038103)) (node (lf 3326231) (lf 7453376422963449479230) (lf 3326231) (lf 3326231))) (node (node (lf 12416393367) (lf 918833286473154612) (lf 12416393367) (lf 12416393367)) (node (lf 1597507) (lf 1130525564072607792) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 765694402843934742) (lf 6913040483) (lf 6913040483)) (lf 3178821)) (node (node (lf 12013887651) (lf 9371972912422530613306) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 8191029983444245594120) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906726117) (lf 936833391868379162) (lf 15906726117) (lf 15906726117)) (lf 3285391))) (node (node (node (lf 9739988966106397196292) (lf 112160387203096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1450033) (lf 9371999951612480929882) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 5682272791614206427148) (lf 53331750412365) (lf 53331750412365)) (node (lf 140204310388959) (lf 8191264189316566958122) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 83418980732527781374738436) (lf 8043744272225569259548) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1405154423445291032) (lf 1130500273828397082) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 52232909840411) (lf 7010456383720266088468) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326241) (lf 909834883848290372) (lf 3326241) (lf 3326241))) (node (node (lf 12550643867) (lf 8043618185729653817398) (lf 12550643867) (lf 12550643867)) (node (lf 46734412161093) (lf 1130512371275055172) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 7453313350578433622038) (lf 1876069) (lf 1876069)) (lf 3342667)) (node (node (lf 10847144912193109417990) (lf 13690994764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614601) (lf 74773770305544) (lf 114912455614601) (lf 114912455614601)) (node (lf 110621361574202983892762670) (lf 936849882931986468) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 10200743947))) (node (node (node (lf 42334217805837) (lf 981868288093667352) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170899) (lf 1130512367248523272) (lf 12148170899) (lf 12148170899)) (node (lf 6107586627) (lf 693631315408535564) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 7674755358550294872112) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 11543511084) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1414162721943142426) (lf 138001997414436) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 7010528441314304147476) (lf 14832853205) (lf 14832853205)) (node (lf 3375405) (lf 1071978764487688286) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 918834385984782390) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111478853765) (lf 1130534362313244752) (lf 117111478853765) (lf 117111478853765)) (node (lf 56631493189671) (lf 8191264178321450680342) (lf 56631493189671) (lf 56631493189671)) (lf 3539285)) (node (node (lf 32438747504683) (lf 139652339056726) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 7453277314084833198088) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 999910174259494948) (lf 811059) (lf 811059)) (lf 786443)))) (node (node (node (node (lf 1335429) (lf 7822122132363240767512) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 9371909869724328706120) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 882780300735184904) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986667575) (lf 855775195645329446) (lf 7986667575) (lf 7986667575))) (node (node (lf 139277) (lf 100066027552796) (lf 139277) (lf 139277)) (node (lf 1499191) (lf 1130485979774369812) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 7453313345080875483148) (lf 14832803989) (lf 14832803989)) (node (lf 3260687) (lf 8191264197013148352568) (lf 3260687) (lf 3260687))) (node (node (lf 31337759301653) (lf 112162266251316) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638576148527) (lf 1130511270018580522) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932668993614) (lf 7453376399873705295892) (lf 12913288357932668993614) (lf 12913288357932668993614)) (lf 3309881)) (node (node (lf 6509797401) (lf 8412616119798322495546) (lf 6509797401) (lf 6509797401)) (node (lf 98530627489893313900199942) (lf 7453151213295266594824) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098570) (lf 7453340374375221149722) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539301))) (node (node (node (lf 4630814725) (lf 98966247473176) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 9371927891819419615318) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898083468) (lf 6124985642184786214924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056429) (lf 7453313361573549899818) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 119857237147676) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1130504671606538262) (lf 105015642841239) (lf 105015642841239)) (node (lf 14430150857) (lf 909804097522712588) (lf 14430150857) (lf 14430150857)) (node (lf 3244315) (lf 8781541996272953114686) (lf 3244315) (lf 3244315))) (node (node (lf 12416393353) (lf 8043744285419708792884) (lf 12416393353) (lf 12416393353)) (node (lf 5033746499) (lf 1130514569493037112) (lf 5033746499) (lf 5033746499)) (node (lf 6913024067) (lf 82470351699990) (lf 6913024067) (lf 6913024067)) (lf 3162439)) (node (node (lf 55528894275619) (lf 112163608428616) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 7305604282303086018568) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941709) (lf 891803990382395428) (lf 1941709) (lf 1941709)) (lf 3391859))) (node (node (node (lf 9740205143287027277830) (lf 10201333784) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 167129056133136) (lf 1144040757645852768) (lf 167129056133136) (lf 167129056133136)) (node (lf 12396576851988690042896) (lf 7231799293808627335180) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1148555360443547838) (lf 7453313364872084783152) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 99516339626131) (lf 1144000075715575836) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639129) (lf 1130512368456482842) (lf 12416639129) (lf 12416639129)) (node (lf 1558295504352788506) (lf 7674539170375017906196) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309861) (lf 7674755370644922777670) (lf 3309861) (lf 3309861))) (node (node (lf 120409073885339) (lf 109963377180726) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734412128261) (lf 1130534361507938372) (lf 46734412128261) (lf 46734412128261)) (node (lf 1603338648727339044) (lf 8191210135125922136086) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490125)) (node (node (lf 15503646887) (lf 117661971955796) (lf 15503646887) (lf 15503646887)) (node (lf 13490495625) (lf 7453232278088559411208) (lf 13490495625) (lf 13490495625)) (node (lf 140203773485287) (lf 909831583300042788) (lf 140203773485287) (lf 140203773485287)) (lf 918828887084204043))) (node (node (node (lf 95118293049477) (lf 1143997876692320280) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824099) (lf 137997836943368) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 909804095509135372) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 7231979461982978293816) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 918828888426643500) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 16845176868) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832803997) (lf 7453277320681902964756) (lf 14832803997) (lf 14832803997)) (lf 3211569)) (node (node (lf 121506572230797) (lf 8634058111277509328950) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311429) (lf 5460866824533992112136) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526567) (lf 999881587628425238) (lf 131407143526567) (lf 131407143526567)) (lf 3490135)) (node (node (lf 58827831894059) (lf 128657491050586) (lf 58827831894059) (lf 58827831894059)) (node (lf 119860459299010) (lf 7305739390291907379208) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023651) (lf 122052770775076) (lf 2023651) (lf 2023651)) (lf 15704342539))))) (node (node (node (node (node (lf 155653) (lf 1053954470104891403) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 17046683744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535388921925) (lf 7231979435594699227144) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056371) (lf 7010591501604692099110) (lf 2056371) (lf 2056371))) (node (node (lf 112161729912964) (lf 9371999915328597213208) (lf 112161729912964) (lf 112161729912964)) (node (lf 31339638464533) (lf 137998104821772) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698569875) (lf 7231889365801174908940) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 855785091249979448) (lf 3293449) (lf 3293449))) (node (node (lf 10256777027746147745798) (lf 981879283209945132) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150619963546) (lf 1130507971215212582) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690034767) (lf 828743702276407316) (lf 53332690034767) (lf 53332690034767)) (lf 3391797)) (node (node (lf 990895282651873428) (lf 109963645616186) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670170696942895236) (lf 7231754255613330292744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720846502) (lf 7453232287984164061210) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3490139))) (node (node (node (lf 106663500726404) (lf 9371648634557661675544) (lf 106663500726404) (lf 106663500726404)) (node (lf 1351104630041640972) (lf 963882476886474828) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323589) (lf 8781541966586139164680) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114783975) (lf 8191246172719034187814) (lf 17114783975) (lf 17114783975))) (node (node (lf 5435957257) (lf 8486322014807327686684) (lf 5435957257) (lf 5435957257)) (node (lf 65424767508503) (lf 1130500273425743892) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248672326) (lf 8191210129628363997196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227925) (lf 999900279326097464) (lf 3227925) (lf 3227925))) (node (node (lf 3825410057) (lf 125356405981236) (lf 3825410057) (lf 3825410057)) (node (lf 1432213954964668462) (lf 138000118644778) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 17114587351) (lf 909808495569223700) (lf 17114587351) (lf 17114587351)) (lf 3162431)) (node (node (lf 1335331) (lf 963872581281824826) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 6493929528659879837704) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407411765419) (lf 7453376403172240179226) (lf 131407411765419) (lf 131407411765419)) (lf 3359083))) (node (node (node (lf 13221601413) (lf 100065759117336) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 9371981935014948159574) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 7231790286609372577804) (lf 5302214727) (lf 5302214727)) (node (lf 1810621) (lf 855777394668585002) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 139648446742556) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1130517865746268182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1745097) (lf 7453160227091591118868) (lf 1745097) (lf 1745097)) (node (lf 3440925) (lf 936853183077679166) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 9371927873127721943092) (lf 50031738724379) (lf 50031738724379)) (node (lf 15235326147) (lf 1130511271360757822) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 7305676347593705472022) (lf 15369789603) (lf 15369789603)) (lf 3342663)) (node (node (lf 10773348927598900822020) (lf 125357748158536) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874249) (lf 765686706262540296) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 936842186350477348) (lf 1957999) (lf 1957999)) (lf 3449251))) (node (node (node (lf 106507) (lf 7527172385566955733016) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 1130488177992351752) (lf 3959857203) (lf 3959857203)) (node (lf 14027423944) (lf 6272586616372495335436) (lf 14027423944) (lf 14027423944)) (node (lf 3195139) (lf 7305793455477668479024) (lf 3195139) (lf 3195139))) (node (node (lf 99516071190661) (lf 100067101294636) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515673) (lf 1130534358689366042) (lf 1515673) (lf 1515673)) (node (lf 122610245001371) (lf 909808493555646484) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 936857581124190278) (lf 3309863) (lf 3309863))) (node (node (lf 981886983818403986) (lf 12214599734) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 125907571876035) (lf 1130534361642156102) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369781444) (lf 882787997316579350) (lf 15369781444) (lf 15369781444)) (lf 3260753)) (node (node (lf 12416589961) (lf 128657088397396) (lf 12416589961) (lf 12416589961)) (node (lf 58829174317131) (lf 6494019600652427411464) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906513073) (lf 999906875724562468) (lf 15906513073) (lf 15906513073)) (lf 100062001020939)))) (node (node (node (node (lf 286731) (lf 1144039658134208523) (lf 286731) (lf 286731)) (node (lf 129205167022243) (lf 128658296356966) (lf 129205167022243) (lf 129205167022243)) (node (lf 1495239061920104516) (lf 8191210127429340741640) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1126035161941164210) (lf 7674674288259443916838) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 647185) (lf 7822194192156302082076) (lf 647185) (lf 647185)) (node (lf 1387137825643986964) (lf 1130507969470382092) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647124) (lf 8191120057635816423436) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244301) (lf 882806689014251576) (lf 3244301) (lf 3244301))) (node (node (lf 12282175639) (lf 100067638165556) (lf 12282175639) (lf 12282175639)) (node (lf 12685107373) (lf 1130517866820010022) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701903) (lf 7674701299961603538964) (lf 69825498701903) (lf 69825498701903)) (lf 3522869)) (node (node (lf 1269911) (lf 119859250413626) (lf 1269911) (lf 1269911)) (node (lf 47833655337027) (lf 5534689829625983565832) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 8191120065332397817882) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 7527046284777389129752) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125901) (lf 9371972922318135263308) (lf 130303739125901) (lf 130303739125901)) (node (lf 121509793800333) (lf 8781559980984648679432) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 909818391173873702) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 7527109337371195686940) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 1130525562193559572) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14967038163) (lf 7674728317161321299980) (lf 14967038163) (lf 14967038163)) (node (lf 3227927) (lf 7674728344649111994430) (lf 3227927) (lf 3227927))) (node (node (lf 10268893333) (lf 900818887963639860) (lf 10268893333) (lf 10268893333)) (node (lf 17114325179) (lf 1130511270421233712) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 6493947550754970746902) (lf 794719) (lf 794719)) (lf 3309887)) (node (node (lf 11476983971) (lf 8634058113476532584506) (lf 11476983971) (lf 11476983971)) (node (lf 126458200129735) (lf 7305586267904576503816) (lf 126458200129735) (lf 126458200129735)) (node (lf 9224444023324234301610) (lf 8191264180520473935898) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539307))) (node (node (node (lf 319495) (lf 102264782405656) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 9371972930014716657754) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 8191020978444014092300) (lf 7449731143) (lf 7449731143)) (node (lf 8523735103) (lf 7674737340853250474026) (lf 8523735103) (lf 8523735103))) (node (node (lf 46732801155093) (lf 8043735265026314502172) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 137999044345882) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 117661972889752) (lf 6125012668180596998164) (lf 117661972889752) (lf 117661972889752)) (node (lf 3244321) (lf 7674737355146901635140) (lf 3244321) (lf 3244321))) (node (node (lf 10404369013426366930954) (lf 9371999930721760002100) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14161633475) (lf 1130525565012131902) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 7010591492808599076886) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 10846928735012479320070) (lf 116561923440716) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490512069) (lf 909801896485879816) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324271) (lf 909823886718533668) (lf 69826438324271) (lf 69826438324271)) (lf 3383707))) (node (node (node (lf 1155085) (lf 8043744270026546003992) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 1130500272620437512) (lf 12282405043) (lf 12282405043)) (node (lf 5704933443) (lf 7305604284502109274124) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 7453376415266868084784) (lf 3260675) (lf 3260675))) (node (node (lf 117110136283269) (lf 116559775957036) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629418) (lf 138001057775652) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9224371956933029609626) (lf 6789149498030877360148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 936859780147445834) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 139650191573046) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747322053) (lf 1130534361910591562) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029942616135) (lf 891795196571336726) (lf 61029942616135) (lf 61029942616135)) (lf 3424597)) (node (node (lf 12349390984) (lf 125358687682646) (lf 12349390984) (lf 12349390984)) (node (lf 99739700883462732043010058) (lf 765686710423339016) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15839396016) (lf 999907975236206628) (lf 15839396016) (lf 15839396016)) (lf 14362001419)))) (node (node (node (node (lf 548899) (lf 85772107743256) (lf 548899) (lf 548899)) (node (lf 1053944578930204834) (lf 918844281589432392) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912724082885) (lf 7453367386077380771848) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523800631) (lf 7231979452087373643814) (lf 8523800631) (lf 8523800631))) (node (node (lf 647215) (lf 8412526031313100505116) (lf 647215) (lf 647215)) (node (lf 846777897163571348) (lf 1130525561656688652) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14295916741) (lf 7305703363693911605260) (lf 14295916741) (lf 14295916741)) (node (lf 3162383) (lf 891813888269008952) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 8412535051706494795828) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 1130500274902138922) (lf 12684992669) (lf 12684992669)) (node (lf 69825364418639) (lf 7453367392674450538516) (lf 69825364418639) (lf 69825364418639)) (lf 3178809)) (node (node (lf 1826967) (lf 128655343566906) (lf 1826967) (lf 1826967)) (node (lf 56630151012419) (lf 6493920521460625080328) (lf 56630151012419) (lf 56630151012419)) (node (lf 197919140249672) (lf 8191147086930162090010) (lf 197919140249672) (lf 197919140249672)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 8486276976612030644248) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877965025450) (lf 8412697199984778100822) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8707800064226900869260) (lf 5534689831825006821388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056427) (lf 7305703380186586021930) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 112160655638556) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 1130494776001740822) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 891789699013197836) (lf 14430036119) (lf 14430036119)) (node (lf 3408153) (lf 7674737351848366751806) (lf 3408153) (lf 3408153))) (node (node (lf 101715094446217) (lf 8633995059783214399540) (lf 101715094446217) (lf 101715094446217)) (node (lf 4765294659) (lf 138000521297968) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 792716001010810902) (lf 7181475939) (lf 7181475939)) (lf 3195205)) (node (node (lf 15235113123) (lf 8634112156672061128762) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 675614717875765256) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726093) (lf 999883786651680794) (lf 15906726093) (lf 15906726093)) (lf 3309935))) (node (node (node (lf 79791760533807327459983364) (lf 116558433779736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1369121227842879504) (lf 1035953265466703968) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750412361) (lf 675616912335618060) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773386943) (lf 909820590197129258) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 83418980840614172431630340) (lf 8486484144393913319452) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 171527639580696) (lf 1130504671874973722) (lf 171527639580696) (lf 171527639580696)) (node (lf 50033349713947) (lf 7231817312605183361044) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 8191291225207982391364) (lf 3195173) (lf 3195173))) (node (node (lf 14698127515) (lf 8486340043499488362550) (lf 14698127515) (lf 14698127515)) (node (lf 55530505183301) (lf 1130514570298343492) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 7674674279463350894614) (lf 55531981545509) (lf 55531981545509)) (lf 3375437)) (node (node (lf 88859811120685952352403462) (lf 125358016593996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 6789149491433807593480) (lf 13490512009) (lf 13490512009)) (node (lf 16040943847) (lf 101162049536036) (lf 16040943847) (lf 16040943847)) (lf 10469212171))) (node (node (node (lf 80999653353768227677749252) (lf 8634058094784834912280) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550856883) (lf 1130514566271811592) (lf 12550856883) (lf 12550856883)) (node (lf 14430150867) (lf 765688905285795852) (lf 14430150867) (lf 14430150867)) (node (lf 3326211) (lf 8191264192615101841456) (lf 3326211) (lf 3326211))) (node (node (lf 7822230218758660702340) (lf 125355869110316) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105016045559963) (lf 138002265882660) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853197) (lf 7453250299084138692628) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 103914386186389) (lf 9371864823832450269238) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907571875973) (lf 138003608305758) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 909809595080851478) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 58827026571307) (lf 14630518874) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221763) (lf 792708308187611144) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 111057654333476) (lf 679987) (lf 679987)) (lf 15301640203)))) (node (node (node (node (lf 1597573) (lf 702645111196188696) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 981894676372734024) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 7453376393276635529224) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089207) (lf 8781505954281794551846) (lf 2089207) (lf 2089207))) (node (node (lf 3288473613) (lf 7527091322972686172188) (lf 3288473613) (lf 3288473613)) (node (lf 34638441930791) (lf 1130488178797658132) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295802005) (lf 7674674273965792755724) (lf 14295802005) (lf 14295802005)) (node (lf 3293455) (lf 909828286778523704) (lf 3293455) (lf 3293455))) (node (node (lf 1677910025) (lf 116560312827956) (lf 1677910025) (lf 1677910025)) (node (lf 69823216705591) (lf 1130512369530224682) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577635406) (lf 7674737328758622568468) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3359035)) (node (node (lf 158331553644560) (lf 8633977048683239768122) (lf 158331553644560) (lf 158331553644560)) (node (lf 98531217785703672605851654) (lf 7674512142180183867400) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098538) (lf 7305793443383040573466) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408231))) (node (node (node (lf 9463472261) (lf 7379508360984463310872) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877965025420) (lf 1026938369496318038) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 5436465227) (lf 6272559594774731063308) (lf 5436465227) (lf 5436465227)) (node (lf 2056413) (lf 7674674290458467172394) (lf 2056413) (lf 2056413))) (node (node (lf 12013723795) (lf 10469769244) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1130507970141470742) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761493) (lf 936825695286984716) (lf 1761493) (lf 1761493)) (node (lf 3277083) (lf 7674755366246876266558) (lf 3277083) (lf 3277083))) (node (node (lf 828746454143238280) (lf 963869282746941492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6644359235) (lf 1130517868027969592) (lf 6644359235) (lf 6644359235)) (node (lf 6913024035) (lf 6789149499130388987926) (lf 6913024035) (lf 6913024035)) (lf 3211591)) (node (node (lf 29140078338053) (lf 116561655005256) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 7453178234893030866952) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941677) (lf 909818389160312868) (lf 1941677) (lf 1941677)) (lf 3424627))) (node (node (node (lf 10268778629) (lf 125354526933016) (lf 10268778629) (lf 10268778629)) (node (lf 167129056116752) (lf 9371999957110039068772) (lf 167129056116752) (lf 167129056116752)) (node (lf 12396644407632502292496) (lf 7453160222693544607756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1148555359906676926) (lf 7674674293757002055728) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 117108525670547) (lf 9371981903129110954012) (lf 117108525670547) (lf 117108525670547)) (node (lf 1515703) (lf 1130514567479771162) (lf 1515703) (lf 1515703)) (node (lf 122610379350219) (lf 693635713455046676) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 8191264204709729747014) (lf 3162407) (lf 3162407))) (node (node (lf 12550627475) (lf 112162400469046) (lf 12550627475) (lf 12550627475)) (node (lf 97926090784102505085681668) (lf 1130514570432561222) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603336999258325028) (lf 855766399552307222) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539277)) (node (node (lf 126456052375714) (lf 119860995244116) (lf 126456052375714) (lf 126456052375714)) (node (lf 14027399305) (lf 7674593206973476683784) (lf 14027399305) (lf 14027399305)) (node (lf 139654017663206) (lf 104460584468516) (lf 139654017663206) (lf 139654017663206)) (lf 1053936877918584843))) (node (node (node (lf 112710479093893) (lf 8486529178191163850776) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824083) (lf 1130534357481406472) (lf 12550824083) (lf 12550824083)) (node (lf 14698602707) (lf 76972793561100) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 7305766438277950718008) (lf 3178761) (lf 3178761))) (node (node (lf 30238247673875) (lf 9371864818334892130348) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911276715) (lf 138004682096676) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 7231952420594004721684) (lf 14832738461) (lf 14832738461)) (lf 3244337)) (node (node (lf 103914386137229) (lf 9371927874227233570870) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377182341) (lf 5682227753418909384712) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 855768595756777498) (lf 135805726941383) (lf 135805726941383)) (lf 3359067)) (node (node (lf 58827831861283) (lf 139652607492186) (lf 58827831861283) (lf 58827831861283)) (node (lf 128656552321218) (lf 7453313342881852227592) (lf 128656552321218) (lf 128656552321218)) (node (lf 2023635) (lf 6789167522324991524902) (lf 2023635) (lf 2023635)) (lf 17046683659))))) (node (node (node (node (node (lf 286725) (lf 1053958868151468043) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 126459138850916) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 7305766411889671651336) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7231952430489609371686) (lf 1859795) (lf 1859795))) (node (node (lf 112161730035853) (lf 6641602571436743295004) (lf 112161730035853) (lf 112161730035853)) (node (lf 1387139475112869924) (lf 1130494775330652172) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 8043744303020015894674) (lf 7305676342096147333132) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326217) (lf 7305793459875714990136) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044238889312274) (lf 9371927868729675431980) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 9224218816401005428890) (lf 1130511269750145062) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701915) (lf 7231979442191768993812) (lf 69825498701915) (lf 69825498701915)) (lf 3424565)) (node (node (lf 990895282651873420) (lf 112162668904506) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670172895966150788) (lf 7305541231908302716936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 7010528444612839030810) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539291))) (node (node (node (lf 1089541) (lf 6641602569237720039448) (lf 1089541) (lf 1089541)) (node (lf 103915728511147) (lf 9371909871923351961676) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912724033677) (lf 7674755336560062316552) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783959) (lf 891803992664358950) (lf 17114783959) (lf 17114783959))) (node (node (lf 401425) (lf 8633895967397272535068) (lf 401425) (lf 401425)) (node (lf 30239992635415) (lf 1130507970007253012) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248672278) (lf 855760901994168332) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293461) (lf 1071957873766760504) (lf 3293461) (lf 3293461))) (node (node (lf 10330428896601853558792) (lf 126455917625396) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11732696719070832541742) (lf 1130534359763107882) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 139652943790294) (lf 8781559987581718446100) (lf 139652943790294) (lf 139652943790294)) (lf 3211583)) (node (node (lf 2617548835) (lf 981886979791339578) (lf 2617548835) (lf 2617548835)) (node (lf 117661167575234) (lf 6789077433839769534472) (lf 117661167575234) (lf 117661167575234)) (node (lf 129207851638955) (lf 7674737332057157451802) (lf 129207851638955) (lf 129207851638955)) (lf 3441003))) (node (node (node (lf 13221666949) (lf 7527091320773662916632) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 1026940568519573594) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 7305577262904345001996) (lf 6375989323) (lf 6375989323)) (node (lf 137454792966332) (lf 7305793452179133595690) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 29139004497941) (lf 8412616103305648078876) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 1130525562327777302) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295834777) (lf 7674521155976508391444) (lf 14295834777) (lf 14295834777)) (node (lf 3522845) (lf 999903577860980798) (lf 3522845) (lf 3522845))) (node (node (lf 50031738707987) (lf 1144013269855109172) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 1130512370872401982) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 7453250300183650320406) (lf 15772475619) (lf 15772475619)) (lf 3408201)) (node (node (lf 1368103) (lf 126457259802696) (lf 1368103) (lf 1368103)) (node (lf 12101532530700077023300) (lf 792708304429416456) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 69826438324327) (lf 93465468026916) (lf 69826438324327) (lf 69826438324327)) (lf 3187075))) (node (node (node (lf 221195) (lf 900803494800850968) (lf 221195) (lf 221195)) (node (lf 3959873587) (lf 137997836386312) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 6789095450437302304780) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 7453367408067613327408) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626117) (lf 102266124582956) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 137999849668644) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 936830091722522644) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 999907975907491910) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 125356540198966) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 1130517869235929162) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757741859012) (lf 7453376400973216923670) (lf 129757741859012) (lf 129757741859012)) (lf 3342673)) (node (node (lf 101166882275464) (lf 139652204838996) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979623499) (lf 7305676339897124077576) (lf 58829979623499) (lf 58829979623499)) (node (lf 15973843152) (lf 107759119400996) (lf 15973843152) (lf 15973843152)) (lf 12482723847)))) (node (node (node (node (lf 548875) (lf 6346382606463792283672) (lf 548875) (lf 548875)) (node (lf 102266125508770) (lf 139653412798566) (lf 102266125508770) (lf 102266125508770)) (node (lf 1495239061920104460) (lf 855758702970912776) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023543) (lf 8191183122324250886182) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 6715425576528734748700) (lf 385035) (lf 385035)) (node (lf 1387139475112755220) (lf 1130511268005314572) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1531270608053633044) (lf 765688909446594572) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260685) (lf 7453376419664914595896) (lf 3260685) (lf 3260685))) (node (node (lf 14429659287) (lf 7822239241346715402292) (lf 14429659287) (lf 14429659287)) (node (lf 12685107357) (lf 1130525563401519142) (lf 12685107357) (lf 12685107357)) (node (lf 52232909938767) (lf 8191210134026410508308) (lf 52232909938767) (lf 52232909938767)) (lf 3359031)) (node (node (lf 1564827) (lf 12483035194) (lf 1564827) (lf 1564827)) (node (lf 47834058006599) (lf 5682263782215928414216) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273498697) (lf 7010555466210603302938) (lf 57731273498697) (lf 57731273498697)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 7822194189957278826520) (lf 4630585349) (lf 4630585349)) (node (lf 103915728511117) (lf 9371999943915899535436) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886822541) (lf 8191291192222633558024) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023609) (lf 936839988938145830) (lf 2023609) (lf 2023609))) (node (node (lf 1543675923) (lf 8043618171436002656284) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 1130534358286712852) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134423) (lf 882782499758440460) (lf 14430134423) (lf 14430134423)) (node (lf 3277079) (lf 8191237178713918963774) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462601) (lf 8633977045384704884788) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325175) (lf 1130512369932877872) (lf 17114325175) (lf 17114325175)) (node (lf 794705) (lf 7453178242589612261398) (lf 794705) (lf 794705)) (lf 3350935)) (node (node (lf 12013854883) (lf 9371927876426256826426) (lf 12013854883) (lf 12013854883)) (node (lf 126458200121538) (lf 7453160220494521352200) (lf 126458200121538) (lf 126458200121538)) (node (lf 9224435015574619766954) (lf 909811794104107034) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3162479))) (node (node (node (lf 581639) (lf 8486340027006813945880) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 8634112174264247173210) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 666609717644263436) (lf 7449862223) (lf 7449862223)) (node (lf 8523604031) (lf 891806191687614506) (lf 8523604031) (lf 8523604031))) (node (node (lf 46732801187861) (lf 8412670146501176623132) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 1130494776270176282) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 6493947549655459119124) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 8191246189211708604484) (lf 3277089) (lf 3277089))) (node (node (lf 10404369013426299748362) (lf 102266795671606) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15235375299) (lf 138001460822078) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7231952421693516349462) (lf 15772442787) (lf 15772442787)) (lf 3244363)) (node (node (lf 10847144907794593103878) (lf 117661435084876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 936823494652755976) (lf 110514274869385) (lf 110514274869385)) (node (lf 13503584176538449985582) (lf 96764002959396) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 702645106632753163))) (node (node (node (lf 42333143965709) (lf 963853889584152600) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550840499) (lf 1130507969201946632) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 7453178237092054122508) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 7674737344151785357360) (lf 3285391) (lf 3285391))) (node (node (lf 6641530511650192507012) (lf 117659287601196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414164371814629402) (lf 138001460477988) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9224362949183415074970) (lf 7453232284685629177876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 8781650089261079969866) (lf 3260715) (lf 3260715))) (node (node (lf 1946329101) (lf 8633977046484216512566) (lf 1946329101) (lf 1946329101)) (node (lf 125907840344261) (lf 1130525566220091472) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616103) (lf 8781541974282720559126) (lf 61029942616103) (lf 61029942616103)) (lf 3473749)) (node (node (lf 12349472904) (lf 126458199326806) (lf 12349472904) (lf 12349472904)) (node (lf 99740291179273090748661770) (lf 7010555456314998652936) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 108858631045156) (lf 974947) (lf 974947)) (lf 14630469643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379400274593406222360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128655344099490) (lf 8043744296414825070664) (lf 128655344099490) (lf 128655344099490)) (node (lf 121510062301387) (lf 7674728314962298044424) (lf 121510062301387) (lf 121510062301387)) (node (lf 7986798679) (lf 7305766428382346068006) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961593105863934033926) (lf 8486313007608072929308) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 101167217918100) (lf 137998105378828) (lf 101167217918100) (lf 101167217918100)) (node (lf 14295916693) (lf 7453277316283856453644) (lf 14295916693) (lf 14295916693)) (node (lf 3211535) (lf 8781541992974418231352) (lf 3211535) (lf 3211535))) (node (node (lf 1677910037) (lf 102266661453876) (lf 1677910037) (lf 1677910037)) (node (lf 851282596235411612) (lf 1130504672948715562) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 12913153249393756520526) (lf 7674728321559367811092) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3227961)) (node (node (lf 1827007) (lf 139650460008506) (lf 1827007) (lf 1827007)) (node (lf 56630687883331) (lf 6789068426640514777096) (lf 56630687883331) (lf 56630687883331)) (node (lf 1925227) (lf 7453313352777456877594) (lf 1925227) (lf 1925227)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 9371720692151699734552) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907596) (lf 8486484176279750525014) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 5682263784414951669772) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056411) (lf 7453277332776530870314) (lf 2056411) (lf 2056411))) (node (node (lf 10403094675) (lf 116558702215196) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 1130496975025029142) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577650839) (lf 7674755338759085572108) (lf 16577650839) (lf 16577650839)) (node (lf 3162395) (lf 8191246185913173721150) (lf 3162395) (lf 3162395))) (node (node (lf 10268876937) (lf 8412670159695316156468) (lf 10268876937) (lf 10268876937)) (node (lf 5033730115) (lf 1130534360165761072) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 882787994900398102) (lf 6778806339) (lf 6778806339)) (lf 3227973)) (node (node (lf 1017911383730471075) (lf 9371981919621785370682) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 40136939708425) (lf 6125012661583527231496) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 828753594659684388) (lf 15906726061) (lf 15906726061)) (lf 3482023))) (node (node (node (lf 9740205138888510980100) (lf 117657945423896) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1369121227842879504) (lf 1053967664244621408) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53331750395977) (lf 6272568601973985820684) (lf 53331750395977) (lf 53331750395977)) (node (lf 1148555360443678942) (lf 8781559999676346351658) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 86321931657363) (lf 9371927859933582409756) (lf 86321931657363) (lf 86321931657363)) (node (lf 12416639157) (lf 1130507970409906202) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275530) (lf 7305604288900155785236) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227941) (lf 936856481612562500) (lf 3227941) (lf 3227941))) (node (node (lf 102814874558611) (lf 8633913996089433210934) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042054213) (lf 1130517868833275972) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731139018789) (lf 828744801788035094) (lf 57731139018789) (lf 57731139018789)) (lf 3440973)) (node (node (lf 12282290339) (lf 128656551526476) (lf 12282290339) (lf 12282290339)) (node (lf 14027399365) (lf 7010510420318724866056) (lf 14027399365) (lf 14027399365)) (node (lf 17114718443) (lf 882809985133166628) (lf 17114718443) (lf 17114718443)) (lf 11543085067))) (node (node (node (lf 81000833945388945089052676) (lf 9371927857734559154200) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 1130517864806744072) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 855760899175383052) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 909823888732012592) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957683957892) (lf 128654404042796) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916399648939) (lf 138002668584996) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853149) (lf 765693307493105684) (lf 14832853149) (lf 14832853149)) (lf 3506477)) (node (node (lf 121506572230805) (lf 981884780768084022) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377247941) (lf 1130534363252768862) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 8781559988681230073878) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408215)) (node (node (lf 58827831877675) (lf 125358956118106) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314784459) (lf 7010591485112017682440) (lf 129207314784459) (lf 129207314784459)) (node (lf 1666396739890462770) (lf 1071967769371164708) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 15435874315)))) (node (node (node (node (lf 1335443) (lf 8412417942723020161048) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 9371927884122838220872) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 7674737322161552801800) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023655) (lf 7453367402570055188518) (lf 2023655) (lf 2023655))) (node (node (lf 5435957261) (lf 7822239228152575868956) (lf 5435957261) (lf 5435957261)) (node (lf 34638441930775) (lf 137998641692692) (lf 34638441930775) (lf 34638441930775)) (node (lf 990909030104334484) (lf 7231979437793722482700) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326223) (lf 8781560007372927746104) (lf 3326223) (lf 3326223))) (node (node (lf 3825410071) (lf 117659824472116) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705583) (lf 1130514568553513002) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612375) (lf 891794097059708948) (lf 140202699612375) (lf 140202699612375)) (lf 3440955)) (node (node (lf 1297089471120080912) (lf 8043699252721969889338) (lf 1297089471120080912) (lf 1297089471120080912)) (node (lf 98531217821732469624815622) (lf 8191020976244990836744) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1630363545428901930) (lf 7453367395972985421850) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3228009))) (node (node (node (lf 10000343173) (lf 8412526029114077249560) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 1035945568885276758) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 6493920523659648335884) (lf 5436465223) (lf 5436465223)) (node (lf 2056381) (lf 7231979454286396899370) (lf 2056381) (lf 2056381))) (node (node (lf 14161207443) (lf 125354795368476) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 1130511268676403222) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430150809) (lf 6493929535256949604372) (lf 14430150809) (lf 14430150809)) (node (lf 3293467) (lf 8191264200311683235902) (lf 3293467) (lf 3293467))) (node (node (lf 1269787) (lf 8634040095779488186420) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1130525564609478712) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7305658333195195957270) (lf 15504023779) (lf 15504023779)) (lf 3227975)) (node (node (lf 55528894341157) (lf 117661166649416) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874309) (lf 7674539163777948139528) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676941) (lf 936839987327189028) (lf 15906676941) (lf 15906676941)) (lf 3506547))) (node (node (node (lf 13490004101) (lf 126454038577176) (lf 13490004101) (lf 13490004101)) (node (lf 1450157) (lf 1130480481410842632) (lf 1450157) (lf 1450157)) (node (lf 12396644407632502259728) (lf 7674521151578461880332) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1040481) (lf 7453340386469849055280) (lf 1040481) (lf 1040481))) (node (node (lf 117110136283283) (lf 98967589650476) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 1130517866014703642) (lf 12416639129) (lf 12416639129)) (node (lf 121510733439179) (lf 765693303332306964) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211559) (lf 909835983359918150) (lf 3211559) (lf 3211559))) (node (node (lf 14698111123) (lf 116560447045686) (lf 14698111123) (lf 14698111123)) (node (lf 97926681079912863791333380) (lf 1130517868967493702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727093284) (lf 7305793441184017317910) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178833)) (node (node (lf 12416589991) (lf 14227865684) (lf 12416589991) (lf 12416589991)) (node (lf 936859236700815496) (lf 8191102041038283653128) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960209) (lf 891820483057057828) (lf 16040960209) (lf 16040960209)) (lf 12080021515))) (node (node (node (lf 112711552966797) (lf 8634103130781108699160) (lf 112711552966797) (lf 112711552966797)) (node (lf 6863008549520194945170) (lf 1130484879725854732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134467) (lf 6789149493632830849036) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 7453340390867895566392) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 7896161321232462676012) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 1130496976098770982) (lf 105015911276699) (lf 105015911276699)) (node (lf 995415378645057692) (lf 7305739396888977145876) (lf 995415378645057692) (lf 995415378645057692)) (lf 3260721)) (node (node (lf 121506572181645) (lf 1026920777310273590) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172896167502018) (lf 630578717038575624) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 909811792090529818) (lf 135805726941351) (lf 135805726941351)) (lf 3391835)) (node (node (lf 90067113590792198824411146) (lf 15301640288) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128657491853515) (lf 7674674271766769500168) (lf 128657491853515) (lf 128657491853515)) (node (lf 2023603) (lf 7453250308979743342630) (lf 2023603) (lf 2023603)) (lf 1026930672914726923))))))
set_option maxRecDepth 524288 in
private def p34637 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cac8018ac1005240ae08e8052a05318dc31a8b1f1e562c72813c6370c6a0ffc8018403204b00a403b50238f861b82810c221043a2ba280fc6cd203b1f0c340501b82d206727fdc04d1ff5401e0339006a0332c2c7958b08a02f012c04b8fa9021540560599006a027025c34a86638cc61be412d5011848a096a807c28703620bba806c7cd0e39402e2b7857516c540267b68b1ea00f063c567500585422602801c6370c6a3cac1ff8a9108322d7a16dc6390c660b6c198500184023ffe3758fb104ad3ff610d8a849ff700ac0294ff9961615d45ae4ff78f921a2a7fac6370c6a2b3c56e85751e562b6a7f9cb090ada2c427f8c695012d3dc62fb8f710f25294e3258a529fdf01a402681ab1f923fb610086df1fd71f243754fa79f4e1b827f4c04d1f913f9e0b58fe5812e01dc7f1c6950f8e1a227f0c09d0442095a7efc03d01013f7631f863d1fb6018c09481849fb718fc31e803d007e06227ecc449089a2d7233bc745012e19dc34f46738dba1b9433186730cfa1d0c7d04fd78d32025a335c0970d2a1a64331866b0cfa1cfc7d0cfa100ad3f5604b839d0d323f4e3e1873e9fa31b943c687429f9f01340278b089f9b073c7e5c1a5042d3f260d581ce9ed718dc31a8f6a9f8f18e431986050bf20b241984fc58676128c1d14fc38c7218cc7c84fc18c6e18d4224844d16623cac5974fbf8b320cec26983f29f7b3cac5b04fbb8d5a040a7dccadb1e562b727dbc053000a040a7dac07504aa3ece3458fb18f921bea7d7cfa9012d3e967d280969f5b1f0c3564fab814e3d7a7d4c6ad1f4f1f0c34c4fa58d363c7c0814fa38ce61c027d0c00907393e7e2cc8ac29f3b019c0348ad08e2b0b4c08187151f371f1c3544f9982ce05a40408043153d3df60258f7c9f27012c01680a1023a3d7602980971eba19f2578c7b30d790afe5788a67076e2bca11dc6390c6a2d0a0fac63f0c7618e431a81f504760afc11a8b43835a085a15fc6390c660cc411d82b516862bf414d82bf1596012c08f8f9302061aa4331867d03c229f401680a100a53e5e0d48069084e10645ad8b6d00760cdc00b4f958ad60e8a7c9c0b3031e2b9215ac6390c660ad4198423b96263e5459b8f9703ea08ec1148b27048e01a402686390c66065c5bb8f59012e1a6433586e11f253e5e7ca8b370c7218cc0508a7d03260cc430285f903ca0b227cacafd1626069c0c78ae500ce3e5c0538f949f2f3d640cb8b769f2b090402686390c66025c34c866b06621b8414d81cc9f273d847c8c29b06613dce7b986dc9f1b1f1c36e423b83ea18fc31d8f8d04753e3e3e486b89f1b2a640fa809b00ca086431c86370c6a085c57e80230066063c572816b00ea1a2433186b7032e064c2008b7715962db405984d302953e2e3e3873a9f1310fc02780970d2a1a64331866b0ebe1cfc22c850307353e0635c8f678f921a5a333c63b0bd107d67c08b431ece3db45938069032e064c0c78b7715962b947ac811f155e02cc0fa809b014202a454c8a7d16e600f404284030832109c5b68b5b09a60cdc0a583ed0d7a1ecc3a841f58166012c03486390c6e18d43198667012e07cc0fa89b9029226b435b85070cc63e1e364819e8ccf02cc02586669f0b3d743644f819eda2c9c31c86331f022cdc198829b056e0ad45658b13009606ac12381e5039a2bf453e86dd005a028408e8f838cc619f40294f819eda2c9c7b3821b15f93dfe0b380809efb02cc04b86678d2a1a5c34c86630cce19ac36486b90d5a067c0a58503020919be0ce86cf0cde1bfc12d4f7b839a3de635787b30dc53dde08180531eeb1aa47b9c7c70cf93dbe3e486a29ecf18dc4788f671edd3dc63e687b89edf18dc31a86330c0617e40cb8193031e2ddc5658ae509a62db47958b650972128c4814f6d8c7218d41094f6b88320ffa7b4c6730dc93d9e31b86350c0617e40cb8193031e2ddc57285110a0e134c5b68f2b097224027b2c6e51ec7025c339869c9ec306ac0e64f5f84aa025c37c8f5d8f8e1a52557c16702d205ac5578a991eb7010c0404f598c6e18d422584471eaf2d947958b6c9eab18d431985dc9ea7176432c41b19ea61c720d7c1af03621832382c7cb0e090b8e30b83930949038618780e105c51c3e3e6870e85c709bc17182949ea71f343814f5188d612327a7c0ff055d1ef63de85f68edb1f143b64f4d8c66187432c477f89b219e63bf86790eee129a7a5c61d0c613d263b4877d8f9a1df27a3c4d91e8b17dc3c087c50f793d0e2528f418ed21dd63e687749e7f033c2464f3d8c720c0c1828f3b84f6084233dc2890e1619ec3b8848c8e0f1f143834f39803e00842a84f37836a084279ac61b01fe129a799c5b509ea0fdc2184f3188d2122a797c01900420e02796c34707f53cae1a384008003001c0008241039e3ca612b86dd0f8e1be2183c639061a0c1a793c639060d3c96121825906461be4392c7c70e493c8e1d4862b074d3c863a08f1f8f661aba78ec61d0c42149a78dc3dd00c53c6621e845c8f131f1c3c44f1791f20c344cb4f158f8e1d7a789ca7509a629e2784c3411e113c461e58f0f867e0ea2786c3d307513c2e1ec80629e1310541fd4f0787a60e9a782c5c30c063c0e27e83150c8d3c0627e86469dff06b41074efd8b023be277dc47908f6009277cc1ad03b93bde2818ef588de135a1e3c393078d) (ReplayFast.packedGroup 6 0x41f404b86950f8e1a2483f8a81005242040908a9b016e05940b3807700ea100c10c83ff1eda2b0c55b84070b32420e56285e3159542060c6907f150200a40c88ac720f2063c55e824d0142012483e8f5c9f073e0c34a507f831a06445639079031e2af412680a1009241f404b86950f8e19f48238a9b00560484029507d80d2019455b907ba0ce2a0283cc6370c6a111c2258ac31e562b0283ac18f009218dc31a863905524124050811d00a619f433f87c70f921a54354868b20ea023c120824716562c647b69067042e0864546801f00ea41de0b38164a0eb063c08e80a103222d3402486370c6a41d455380af020a128c5a38f2b169201ac2238096a0eb063c0508191169a012431b8639208e02dc546816500ca059c04b84470882112c8138b48a0e72cac1548ab8a0e302cc03482e90552052482b906f9f5a1aea7b3c017012e3d9c332506d8f1a1bc2835cae505d22c9a834c4011661419603390648e6f1f0c39b47458e5e1d12833c6350c7208a4109506586420524396878d0d7d3f8e7f18096a0c71a5c04b4f8185d2025c7c081489e2b025c22f8f150d29410e0158049014205a402a904301a1418605880af159e063455a505fa03e067282ec2e90291416e024809900ea015482cd01d0d19415e0598102a0a70ba40ff505188de140c26c504f8a062962825c06903fd40de04b8505034140be02480a1033a040c816cfad0d993fb63d986ee95ab1d9c3978692929b1bc43c68690910b1e3433848759f5a1bb2421c69d012d1dae56b818d15791c763e5876a8e27099414446d184ca0bba135c6370c6a18e413582d70da21c4c0c6871d16562af402580a703222d344218b19042e08ec0118b05080209045a4806b088e3d7a421c0a70c6618d4034823f10862d442ee856b1ebe3fbc2258b050b022d1a421c44f1085212e2008b48908708fc0348faa8ff7085c58c471d831a0bc431f86050bf218ec166823b046a18d447b47159fda3d82389c2d704d61c4c31a823b11ee18fc31d823485e318d431c82f113291c4e567804d05ae2b4c3688ad7048609ac31b86050bf218cc31a8639014e26543fd89fb14220bc47af82cd0a26065457046d185ae09ac31986390cce063c5699037159e013412083311eaa0a6c2b581d3014e3ca216bc26b05ad0bc631986350e2a414216bc63504be23da164c7c30dc23d82135c26b054b18d431c899484d70bc40c782a504d618fc30286010c6618ec31a894d15990a9610c82f11eda2b440f9826b15aa3e741528acd0436087c5698a8303262ac4025811f05921e343728f61159e078453280a1005a3e4c029867d0f8e065c3548ae10a2a0422164cad51562047c02586050bf218cc31c86b10da240bc021808102ce197c0cf80a1066229940f082c884d70bc410c8f6d054a09ac38e87cd0e0618dc3198635059e0b6c0c9818f032e2ac45688f9d15c207cc8278a65023a2214425887505ae144c4218f930d47099414342f1854a0bc4351904b15dd1a8e17882a50d462b5a152c2f104d61c7c3e287130432099c816818d031e2af47b68b1903e6415c582905916720a94829505983be2bbc10d8b2aa0af063c10c8f6d163201a40c68abd05422ce4577821b043e2cac0f28a6f03222d347c98447089611048018b48a0ab2d242248b50a0a7063c58282ad15de0b3c0c6818f157a086431f86050c6a18e414982131632047c10d821f16562a340f09047027a2a9c1428842a05b0a6c17886330c720cc456b426b84d60bc6178902d20a5198e33186dca0a717e4566904b0c61414631a896aa097180431d86350ac625ac16b8929037e28224a6c293129a158c0df8a5ca05b18cc31a871485e318cc31a82f10e2b0c7450842f186320bc2351c18d0c0a17e431a86a285e3063430285f90c6a0bc4351c2c712d50bc631a82dd12d509ae17782f104d6099c13281f30d4640b40c78a650e2a412c541821f15991c5638a904f83ca2b4c826c21b15991c5656a81931562012c38a504ba096064c558504b807a0454031811f15aa07940f183d5207a199a816c21915ae063455e904d151a411c5538117031a2af48238aa70096040c35487c70d42412c01b8aee8d4740b456b818d157a028408e904900920864029867f0f921a8c8258a8d209b087c577504b8c6e18e48238aa701a2059c0b280190101411e31b8639208d412631b8639005200ac5468aa7208f02dc0b98164a05b0124034818f0326065c5588ae10142047408186a90d5e1f1c3d9867d0d36025c2258447088240b456e5045884e0212821c6a30f9219fa820cad10b322b72789cf1314c940fe0c982c8a07b18042fc86330c6a40ee2c485dca0733f3c57f8b1d03a615c4592503784a640ce33386330c720cc40ed8f54a0633db412986330c6a18e481886670326063c0cb85dd1f3a40cc0ed8330a06b012c5358b25163a04741de805aa06718dc30085f90c6a2ad457f8b0f0b12012c11f80a71e563d7c2238b0aa033112c2239018953b2a7453f816915052a760b7816b15392a7e54f8117156540c68188f6d014e09040e3804d0c0217e43198635032e17740c785891f3a0e2c8198f5f2052111c59150338482013431986350bba15ac7948fc8a063094c333500f84ca403a817c103016602bc54e5021812e3d9c37546e98f8e1ba27fed0211ffa2a22816c6370c6a)) (q (ReplayFast.packedGroup 6 0x3ec08081990c6e18cc1d890a5169640945a283b7168e12c429350a5877642942588b46a04b040456b80b300ce03ec0cc811d0142012485381050d521f1c34490ab08ca100c2139025151942ae0b4816b154e2a3402190a9884e020a853c6370c664182852c3b107760f045a38b4521470cfc1d3509f8c7e18f408081870c7218cc14d833105522b5c05980fb0332047402486370a4e128408286a90f8e19f484f83b109622d1c1db83bb168a2d2c850c42708c9427e08e909d81424256024805aa12718dc31986bb0f861ab483bc10520c312842935049827206127d0c02d00a53e0e014839e959b04047d08acd023a028408080490c6618d40d38f771f6e093c3c68ae50dca3e0a7ddc11d014209047bb4fa18092047482b86af0f661b8c35487c70cfa028431986351eee014c1278007005a2bf47c1c1d1148315ac2ee439f82d601d218fc5dd166d040631b86350c7206448248fa102020c7c587909515fe3db410b8219003e008c0b2840102ce2c2c035811d212602840ce902f0d9e41843d98aa10d1e411c03a8a86863f3e840c8818d0c7e18dc319863b0c6a08ec1cf868b063e111c227844108963d6481485dd0b022d8c5af8b5d0bc60ffc8018f6b082a08e4597846316a608741e188e88d1718dc2fc86350c0601a4032806b15122c7c8148f2b1ed6128c25c8b210a56202218fc39f047604047d08191031e0634024868b1632028408e831f012e1a647c187c3000a3eea18fc23b0bf218cc31a86390c0609441218b27162a17742f18581164212e458e852b0946290418f89a49f073e8408e80a100923e0a345c0a1031e41dc84d80490d16025a84dc249047e2caa83bc39f1f4204fc1358191031e063402485f90c6618d431c860301421a2c04b8249049607ec5a885dd0bc616045a584b9168e14ac25189a48d1704043458fa0873f08ec0808fa10322063c0248b4d164602840348249073e025c345c6950d321f1c3e186c90d5a41da1cfc23b03222c8c0348fa1023a18dc31a863921322da4795840116c200841a0843f089a05945ac8b6f16ee059c01783b71ed62a542f1905b043a2cca080cfa1209206440c780490c6e18d414d868b161e2d3411d80a1023a2c8c034824915f200b40d48f9300a619f43e3873b0cc242645b48f2b08022d8401183330682077400b8b590ad604041db839ea13318cc31a844508922d845bb90978b0217727cac59916d11a2e7d09049031e012431b86350c723e540508b05023a4064849909515fe3db410b8219003e008c0b2840102ce2c2c03590970f921a2c03a8a8720ce2c041218f5ea12f1b2c0ce5095a092424c80c8fa1023a063c58280a1009201a41248f5ca12700a40158a87208e2a8283ec049005e0f0c02a50198c6e18d480c4f959f4218dc31986350c7208ec7ca8091088e113c220844b1eb240a42ee858116ba2d8c5af83ff0802400c08e84150bc600840148b53165e05941e1821d02ce416a7cad07d005a3e5439d87c70cfa3e8402480a1205542461288b26a0fb3e5439f87c30d32063c024907d15de01a412480a1012d2c5e58c829f162d423e051825aa10f2d2414f8b3a9f2b3e848438f95057f012402886370c6a2bd4795840115e60ccc1a084a3057e0e6a83ec23b15d13e567d08049031e0a6c8438f95047618dc31a907d163e40a420084a3164a0ccc8474f958c6e18d45a48f2b08022d1c011833309463e540ee507d80d241f47d0508f877a0e6a843c23b1f4204fc135818f00d6421c2cc8b1904a242367c98ae8a10f3e840249087211a15ac7e28afd0b022bca846c6330c6a177457e508780d608ec7d0818f0c6618d484385dd00d608ec024856b1f8a16045a3907d1639421e5a88b2720fb09247c94fa1a09204fc1358191031e06340248ab5157a2b1c11d80a120f22adc0348249012e1a5434c87c70f8619f439f907d0536421c56185991f422b2a843c0490c6e18d479584011582008c199834103ba2afc2b59081876e0e7283ec18d03222b1c83c818f157a412455a823b156e0924050804900d2025c34d87b30e561a643e1873f0d2a1f1c33e8fa1159619441924fa1809218cc31a85dd0b0215ac5608ac9077a3e8283ac52b08bd41260c8818f031a012483a9049157a2b1c050824d20f2420483e80970d321f0c3708fcb8c6a18e47b081cd1f962ada840c18d031e412455e824d014241d430285f9038e0b340248ab90fc242027bbc0491f6e1e3437281cd0022001c7bb5049a0ea064402486350c72412412680a1210e04747db878d0dca3d840e6908b9f962c8a7dbc0490d0a1ac47db5087a092093483a80490c6618d484387b30d361b8c0e681d3001a15ac04b85dd2113113c7ac5087a0ea42248434fa79f4e074a843d075031a063c30285f9038e0b3431b8962a09341d40c6818f0c0a17e40e382cd0322012431b86330c7241245a680a1023a014c33e86810d061f1c3e187b30d521b348448103021225f4056850b210d422636786af009218dc31c811d020604240568503210f05940b3819ea10b1a6c83fc7b30e5541de02486370c720474081819d015a41da83ad07520fd3e1604b8f85034541fe0c7818d009218cc31c8abd0142093483f907321021fa418e87fca10306340c88ac720f2404a83fc18d03222b1c83c818f157a0934050813f04d6012431b86350c72) (ReplayFast.packedGroup 6 0x2d3457087cb16460ba45838449089a2d667de8b68960f1f2c59181ab02022b8403380490c6e18d404b86970d321f243e186eb0e7e081c2cc8b691e5610045b08333068215d4529d08116b11f2e0808ae100ce012431b86350c72085c01181a508022be45b4802d08923d9404b856b0aea1a545b087c70f95147605085c90326012431b8633089e14745298f8300ce025c34c87c30e7e2c1c7e68b051616194426989fc9f9b113c0248067012e1a543e386f903263f3431a863916322cac1098ff58432095a7e6c65100ce113c31b863313fa427c2698b309f0717240c9844f020218cc5678ad715a619443fe909e94a71474227810100d2294c567909f15a5147622780a10202012431b86350a3a09ac5678f831f3a2b4482080970b323cac20086991fea2b6c19983410f862b6439f90809f07040402486350c72085c8338023034a2a0c0328029012e3d9434a856b0aea1f1c56d87cb8cfa1f2a28ec44f0142012403380970d321f0c39f8a53160e1a6c3d9878b0d2a1f1c33e86890b92064c31a86391f9a41ec328851d09a62c7c109906704323e0c549507b80ce18d431c8b190426419c10c8f831519147605086010bf2147428c84a10a5641ec58e8b2107a2420e2c283aca0f7040431f863d0c6e18cc833818711ae066c0b590ab15093f3622780a10092019c04b86990f861cfc5298b070d361ecc3c585c9032618042fc838b0b1a3f345828b0b204f1944269852d0a313f36227804900ce025c34c87c30dc218d431c85751f9a18dc3198b19163e19442698a50960f012431b86350c720f84200802306660d0410b8b1b15fe420c8144a53889e02840248067012e1a6c3d9872b0d321f0c37086950f8e1a242e481930c6e18d45298f2b07fe1004201907b068211447b58b07215e2a440b59026960f019c5838a87005e05ac03b50af809215d47e450838aea420283dc5c90c6a18dc0c9844f0092019c04b869b0f661cac52983ff08063cac34a87c70ebe41ec5a58b470a560eec22c4a538c6e18cc31a907b14a62d2283dc65105d20c8a83cc5991359172617882db020201245588ab5158e019c857907921062adc85a8acb049e17247b280a3013241ec55c50b585b6040455882f1158e18d431c9083156e2ad41099079215e019c02486330bba15ac85a8f650482097c55c4f659eca073a841c2db05e22b1c83c8ab5215e04045588067009218cc31a824721062b2c2ee856b039e1b943c6869d012e42d605180a51572178c562508385b62ad412382f1158e41e40808ab10c6e18cc31a90831586294e269859914a5420e85780490c6e18d4795840115820ccc1a08575157e0edc1ce87430f1a1b940e74fcb887a025a2e4c56f15910bc616d8195156a42bc0808ab100ce065c55e824d014218142fc82cd009218dc31986351f96073c2b582f10bba2ae4565857515823cac5618449012e1a5434b87c70f921a243759083156e0ba42cc820685e342bc0808ab100ce028455e804905e2405456585c9213d42be31a8639034a06ac10b8ab69f97012416d8195032e2af40808ab1156a02847e5824d0dba1f1c37c90af04b641ca857c19505b602840808ab100ce2ad40cb8abd049a0124372878d0d3a025c37087c30e521bb434886370c0217e4319863521062adc0d582e90646081c2e58acb0bba178c2c48ac51e5610f45615083820206545588067014218d431c821320ce08647c18a809f97019c12686370c6a18e47e586e50dba1b843c687c70f861a7437c8729012e0c841748ab7042e084c0118219080209545618ab9089210f48415085a10a025a331c6330c6a17742b5866303a5427e12780490146404a80ac2410c6618d42ee856b0cc6073a3e5c3a90762015a3ddc7cb0f7617da803c241048e2cac58c8fc784be084a7e1c25f1ed92b3610c81fe954318dc319863912c627f418e898c85b718cc31c909f1f220b6c84f8acd032e2c3c80c9015200e0404567811d0142012482b902f0d521abc0b587c70f662a1c364869b20ce068c04b8aff0a56092c58685e316250b6e84f8197159a2c3c80a811d014203ec02486010bf218cc31d86351f8e199c2ee8b110bda162416d805b00a641f41d88027005200ac5838a871542109c19f849d07010b6e33e86810f8e1f0c35486cd020a068c31b86330a06142c16d8876959b3f0c56650ab80923e8284fc11d01420404024909f215e2b5c0599057205e1aa40b387c7204a19f48558054a15f427c857811d014209347bb50afa13e03ec0808199023a02840248acf160a02cc82b90af205e1ab4543816702d21f0c55087291eb642d457f90b7849242c61748320a13f03ec0808199023a028484f8acf160a0a7c8578a872162059c0b48aa11eb642d40808acf160a2bfc1748b030c720b9442650b5843201248338b0115ce090c016825500a642ce80e86fca16342bc5438101159e047405080490c6a18e40ce90ad0d9e0c6c17487b315fe1bfc10990670432095458050af82022b3c033811d0142012431a863902d6067485686cf05d21ecc57f868f042608640148074a15b02cc03390930291427e84f82a90ff6409485390ab805a2bba853c10115ae02cc033811d0142012431b863500aa19f43e386610d52005c0828333094210045a4833706762d145a390a5879a0e9a3fdc6350c7206940d587faa04b))) (q (q (ReplayFast.packedGroup 6 0xef42008b4b06820ba41ef856116ae266c2ab8af6863f096431a86330bc617742b582db020208ec7ce80490c6e0c7c4d28b2516e209241dd809710961a6422d87c308061cfc1ff839d06762daa4d2c04905b608ec0808f9d0c6618d42ee856b063e0ef431b89a514a61cfc3a087c30f661a64357809704922b4459181950a4e2adc250811d01660412529c0490c6e18cc1d0839d09420cec2938a52934b012416d823b02023e7431986350bba15ac18f83bd109609642f1907516420924335484b8c6e18d43b187670f861cbc39f869f073a025c199833b0492100458f473b8a563c5218fc2590c6a18cc2f185dd0ad60b6c1c5810104763e742fc86390c060c7c1358ad715a22b8c56f8193032e0ef425c8ab115c214ac251866b03f6269218fc2590c6a18cc2f185dd0ad61cec5a78b710326065c1dd8ac9063e2dd239dc3bd0c6a18cc2ee856b009218dc39d8501032e0bc408e80b310960e743a087b30d5e41da425c009002a429a39dc3bd0c6618d42ee856b05b601244258b4d056a2cfc092805b0cfa1f1c39d839d0676294a425c3bd04b218d431985e30bba15ac024884b03262cbc18fc0b3063d212e31b8635169614ac22f87630f861cfc1ce83330676212a597c2590bc60b6c080804903320ad45628abb0a56049422f805b115740743b1431f80920474455425985b6040402486330c6a0964569831f1656064c0cb866715722ccc2ee8fd9023a02cc2b58b35165e0ef422588ab8946041479083a0863f0b6c11d8259162a0404569863f0c7a18dc31d86350c720ba418f8fc1166e3f642f68b35165e0ef42228b3107fe3dac2318187151605ac455431f85b608ec12c8b1502022b4c17486370c6618d431c831f165e3cac5988fd9166e26e62cc864d13713f663198635212d0fae12482e9002600540a783eb040d0c7e08082db04763e7412c8b150492012404b86990f861cfc31b8635166a0ef418f839d06660cec834431f8c6618d42b5856d063d19ae024866a9f9b086c12a4a53809218dc31a8b691e5610045b083330682294a7accf2b16d12d4e16d823b163204047ce80490c6e18d401681a9002e0804199859910952a5e0928fa09117047481742598c7609642f4451d9fb22d942228b6c85e32d340ca8abc84b3147412c888b04360bc47ac819515f10bc612c888b043a086431d82db0bda18cc31a85dd0b02040411d8f9d00923f345a98b6305e22a5c2228f6b16d53f36445823f1f731a043e186fd04b53d6608e8ab296a7012402d907d00a60ef45a98027208a2a42445c2db0c6618d42ee85810a3a08ec0288b23032e06545838ab704b642cc81a42598c760b6c2f686330c6a17742c0851d020208ec7ce80490c7e3d6411c8f6b04b22c8c58e8b1f032e11145838f5e84b318ec16d85ed0c7e08ec7ac82391ed618cc31a85dd0b0214740808f9d009208fc7dc819704b22b6c4458adc9f730b6c31986350bba1604080823b1f3a01245b08b69111711147af4259847e18ec16d85ed0c7e08ec7ac82391ed618cc31a85dd0b0214740808f9d009218dc31c888b05d23d7c12c898d132a1bf437d83e90f861f245b58b5d0d021bac1de81ff000e015a7acc2db0c6618d42ee851d047618e48188b071116239c47c831d03b62392445c2db0c6618d42ee858100922d345a78b47032a0ef455e8257023a1c0402d878d0d09172617488e68a3b0b6c11d81010c7e18f431b86330c7618d428e8441089e111c22585c91eb240a42ee85810bda2d745b183ff1ed63c248018463030e08e45a9816b043a0f0c445451d82020b6c11d8f9d009214748098b07a136090c58c451da0660b6a178c23b164a08fc80942db820201241788b0705b62b3c587901900ce028404b86950f8e1be428e825b1601147616d80a102022b3c0338b0700920bc45879019012e1a543e3875f0a3a178c5888b0d1f1314ac1e2845e85b72c1c31986350a3a17742b582f10202012431c82db15c2019c0508fb91f7a2ccc80a81a503563e227dec6350c66177431b86010bf2178c2c48b6f1e5610f45b44fb9812e1a643e186e10c6a18e47b28fc921153e2610b8b2285b72c1c31986350a3a17742b58101009218dc31c82db014217247c18217004606942008f6500d62b727c1cf9d15a206ac7b245c98c6e18d4223844b1f710b6e03382db160e18cc31a851d0bba15ac02486370c0217e431c80a10b120e2c79585c9034a004400381ab042e40a422384d3012e1a5434b86990d361f1c3e487c30f6619f435c86e10f16014c0a7814b03a60c740cd85188b933d940e78441088e1b745b387c70bc61be412d8b3085b72c1c31986350a3a17742b585c903260bc416d80490ed61fec5a6806701423d945adc6370c6a111c2258b491e562d1a583c6350b92064c31c8b07049a401a583c6350b92064c31c8b050492090c57f8fc7160114762e481930a3a1f2e3e5824f04a22c123e5cb13049a2d4228ec0a10b92064c1788101009218dc31a86390a3a2c4c5728b5116ee3d6403380970d321f0c37087cb164e085c01181a508022db426981cd05362a823e5c10115ca019c0248f59012e1a5c3e486eb0d7218dc31a82e9035607fc10c8aaf02920534009800509a62db479583ff08022d9420183411fce2d6c54c83b71ed63e245b9451d814217240c982f1020218dc31a851d161e) (ReplayFast.packedGroup 6 0x2c6a51dc2bf02020b6c11d8f9d0092025c34b86990f921f0c37586ad028605140b3819502020b6c11d8f9d0c6e18cc0b4816b16e22b3454d4a3982ce05a40b58aa915223d6c5428af29363040416d823b1f3a423455b49ab863e040416d823b1f3a3f645608b1d168e0924395cf9315e50afe18f825902020b6c11d8f9d009218cc31c85cd134a1cac0cc89b303ea092c04b86990f861ab415f8b57158d0afe15f82db04760c7c2e681010e5606644d981f5049609644d28f9d0c6e18d426989b11e5626ac56149b1863e040416d823b1f3a2b044d5c11d1ef90afe08082db04763e7412c831f134a01242e6872b033226cc0fa824b012e1a5c3e486eb0c6e18d40b38145057e26ac5b042bf828a059c08082db04763e7412c831f134a01242e6872b033226cc0fa824b012e1a643e186ad0e7e1a5c3e486eb0c6e18d426989b11e562b0c0b4816b15562a4c7ad8219057d26c60a181450c6618e45608a530a0614444d849b384b20b6c18f89a500923f6442585e315822d8c3b18b5f023a1f0c1e2805b8d02016a395c2db04b20c7c4d2823b0b9a04047ce80490c6e18d40c986af05d2092404b872b0d2a1a5c3e387c90ebe1ae4375884b02920014008820713662d845bb8f2b1f2926ce08082db04763e7402480970d3a1e343da86950f8e19f418f82590c0218cc31d863909a6266c3288a9700ae158c2e8858f1365269631b8635134a42245b090991eb126967ec85e316c211045af472b82ce0b6c11d831f0b9a064c357824905d204047ce80490c6e18d404b86950d2e1a6c3e387c90f661d7c375872b109626945b08b7713573cac0b4816b16d22ab454a85991eb6086410149a58d5e092417484d313361944191499b8c6e18d47ab484b863e096416d8fd90bc62d845b18f8916bd1abe31b8635168e2d3479584d31691173681484d316450c7e08082db04763e74024831f109617345728ad115b2092c04b45cd93360c7c16d823b0c6e18d431c85cd0d5e26b44d2819716322d4451d85991691269631b85cd0c6a18e435789ad0c6626bc5a2831f0716040430085f9033207d42e3858313551abe2e68b451336012451c86af032e158455e46af968a212c18f810105b608ec7ce8049033207d44d2809704961abc0598ab694732d14425831f02862cdc0cb86af16a5173651c8b451336212c18f810105b608ec7ce80491f322b2404b8fa1071618dc2fc86330c6a180c25c81990b9a07d2564cb451336040416d823b1f3a012434a86970f8e1f2433e86b9029600140598abd056a2aec0928055077a2b227cccb451336212c18f810105b608ec7ce8049028e3e6404b86af1f43065c58dcb1904962d42357c2db0476040402486370c6a06640fa824b156e2c8c25184d314a62c7c35784010f660ccc1a0874107360edc58d4f99933618dc31986990f861ab44d28501032e2dd61788b71a0c2294a4d2c6990f861ab45a28101009218cc31c8199134a2d5e08e8abf9f22415a4d2cb450c6e18d456384d3158610044d28341157d2d164cd884b063e040416d823b1f3a012407d819305e22c645a8824b012e1a5c3e4874d14763efc5a44a3b82020b6c11d8f9d109601244cd831f16a22c6412580970c6e18d420089a506822d1251cc14502822cdc0cb831f166e07d40c9838b05b608ec31b85f90c6618d430184b916a617361258ab71646128c51c85cd14752d4e59b819305b60ad4425810104763e7402480970d2a1a643e387c30cfa1ab45a08a5309463e4c57c4b4180922aec0928fa115652cde0b3899b10960c7c08082db04763e740248b1916a2092c0b4816b012e2a9c54686971eb61f2457782190cca1bac5a94afb8c7a18dc31d86350102021c00e8045080210c215fc10105b608ec7ce81ff040606a457e8af90b320afa4cdc31f13362b8e31d85e695c3025c34a87c70cfa015a56cc31f020218dc31a8b2f080226941a08ad8959b2adc5408ab31eb62a160d48acc94a7012408e81049337040416d823b1f3a212c024831f151e025c34d87b30f161a543e386c914a62cbc5428b27163e2b8457186950f8e19f416d823b0092059c0b48aa315d2010c01690a913362c6a542c31f14a62cbc08082db04763e744258049151e025c34b87c90dd60ba457d81ff04322a1257dc31f02020b6c11d8f9d1096012454780970d2a1f1c33e8259000e2a5c1de8056950b0c7c5298b2f05d2040416d823b1f3a212c0248a8f012e1a543e3867d04b22a141de8a978092077c57d8a9716812a1608082db04763e744258049063e2a3c04b86970f921ae434a87c70cfa015c0028029005a05247cc8a84965f0b6c11d8101164b09ac8208ae495ef16641f94ae39562409c5914ab185b608ec5584ae185b608ec0808ad10c7e18f4544818702d6235c5918ab1832a2adc08e819c91af18dc319865109a6235a547c2492121294e425831f02020b6c11d8f9d009218dc31a83ff082a3dac2018a53164e2c6c12889a5012d294e425810105b608ec7ce80490492025c4d28ad9151e00a47f349a58d2a1f1c33e8049005e266e1db805690970c7c1c582db04760404024844d089610fc28e8ae5164e07d45bb8b731ed62d440ca8a9905d22b2c0b58561823a42b218fc38b04b20b6c11d810100a218dc300863b0c6a18e42f1831f0896111421f8b6f16422b7c5b88b67032e)) (q (ReplayFast.packedGroup 6 0x2ada4d9c6350c722b3417489b2936b016c53582e913692dd602d8a7d089229a40268b74930718cc2698b772016260a558c5f90c02163402d86370c6629a453e8a731e262ac453c4a85950a1a325bac05b14d229dc5338a5f049a00cc203809f16c73f8c03c49ab9542134c4d582a9161d26065b189808e5718d431c82a915822b2c56c872a936b016c31a863914d2298c4da8a7c96e718dc3198b230b9a2dc6328897c959b2c9c30085f90c662c742c68acd130719344c14b638542079459c4a9982d62a625b0cb7716c22dca4dcc9b916ed2d8631b863905d22d7e29589a696b30b243944b5783ca0b125a9c0a91ec92d460548b66968b02a45a54b4180b602a453b4ac9959209241238b0495932b2458c4b378536016c5508f1303ca2cbc2698b0f053a2cfa597cb0b053a2cea58dc4d3154107fe0ff80110356053c58584d3161d2c1e0248f5c95fb11147ec8b4695b32b645654af7a1362c1c58a4af38716160a574c4510bcd2b662cc8ab6959b2c9c2ba8afe9593093457f4ac79f1619f22b0c0970ac21a5255fcb0503ea18dc30085f90c6a16345a38575149d1e761628aa08aef15dc3dd879c956319442ba8a50955f18ec2f649af8c6e18cc31c82e90ca226ba556c6370c6a18e45b08b2316ee3cac174907916d12aae81681a2828718dc3198639028626ba554cfa7012d2a9e1238f6091af05ac46b4a9b8e7a1d363e4874c952f18dc31a8441087a2d62548c049012e1a543e3867d00ae001c7b24a8f95fe419c5434a8d8806116a51dca8d20ce2c6251cc0971f5204124dbc6370c6a10024dac2a9136716644ab49b1878211624cfc067133d26b62509016934b0aa47bb4259934a096458e49a58716111412c8b1e9343090c1268b00933f02cc1549016933715b44da472b8aea26d234fc207002205220fac1f516a1172e5b686010bf218cc31c858d1ff226da2e4d01d0dd915863e383f18ebe116a1f5ca9304720f9610e85c887c73edc18fc78d0e02096a16dc21b20610ad631c8635042e008c31b840084b318042fc86330c6a08ec81d41439346142c4d3410196462a2459084d31ed62c7a02dc0a105b6040431b8635063e016c56d8f2b1fb22cba02dc143063e040416d823b1f3a012431b863504b2065c0ca8a8f00b60ad41f18f2b07ca0fac35c87c90d2e158404b43eb8296053405982e915790f9616d831f032e2a3c080823b1f3a012451d89a1012d0ad602d8259032a065c0a1831f02020b6c11d8f9d009218dc31986350c720ad41f583f11e562a5c82a80b305d226bc4d6814f0b961aec4cd87c302d610f41f2866915322dcc4cf8f9715f90fc65b2851d088605ac80143eb82ce0ad402d82db063e09640cb8a8f032a050c080823b1f3a012431b8635012e1a5434b87c70f9219f435c86eb0e9a26cc1f88f2b07d602cc0a782e91692409408e8af7001201521f5cabd15860fac57b43f1968e0ba451c42b580b60b6c18f8259032e2a3c0ca823b147626c202dc2db063e09640cb8a8f032a08ec7ec8b1d07c62d1c174805a84b30b6c11d82590d3e0c7c54781f50496064c55b811d009218cc31c8ae9005a014c33e87c70d522afa12cc69f05b6096418f89a50286040411d8f9d0092025c1f882b5032607d408082db04763e7402480970d2e1f243a681430c6e18d44d8872b1e562a4400980b315ee2b0a548c72b136218d431b8f2b02020b6c11d8f9d0092025c34c87c30d5a1a5c3e4874d0d2a1f1c33e81431682294c08e84a115222bdc7c98af4952301241998009074e0ec402a472b863e040416d823b1f3a1cac56043f18d2e1f243a686eb0d723e7431b863507e205340a5801315220ba45a38b511e562bdc5a44a918d361ecc3c586970f921d3458c8b1d20522c8c59383ed0ca2100c28c852b1642212e1e8846487e318dc31a8167109626cc5488b471e5605a40b58b49154e2a342cc804307e2100c0414a918c6e18cc31a863905d228e44d789ad1e5619447ca49b396a22abc1748219029e00440ff484b8c6e18cc58c8b23164e19444fe469f85b6096418f89a5020208ec7ce8049109626cc3b381930e5e2a3c34f809693730ba431986350c7226e24d5cac709a62b0a15fcb7709a6266a0a1c31f05b618dc31a82bf032e06540a18a8f13562a441f18f2b1fb2158682a82e90ac22a5e565844915851586024856087c706540cb831f02020b6c11d8f9d00922b041f180b3023a424a548c23b163a3f6451d4a8f951e09241258b471fb22d42547c23b16322c747ec8a8e9357050c15f8195032e0c7c08082db04763e7402486370c6a025c34b87c90d721bac1f18f2b1fb226844d58149002202cc1038f9f159526ae15f814313421a643e186ad032e140431b8633028e0ba45ba49a18d2a1f1c3648ab087c72b0458e8b47016641720a1c2bf032a05144d5809500b60b6c11d831f147602540a1814502ce04047ce804902d205ac1f184430892400c5618aab15262d7408e8f5b15ea086401681a903fe1bb43e186690d021ab400b805514a60ccc1d884a1074d0f8e0b580950286051431a863913362abc54c843d07d20f8c10c8b731342080c57e8f970dda2a163e18668947740a42248b2680b70c7c12c810105b608ec7ce80491fb2178c5b18ac1163a2d7c1e2811d14721bb43e1805a93570afc0ca819705b608ec4d58a3b151e) (q (ReplayFast.packedGroup 6 0x16c535851d14d904060a1863b057e0ba42f68101161e134c45142bf95fe040415f469b8156110404b43eb963e2cc431f863b0c720faa28ec05b0c720f9452f41ff8d36025a080c04d0286268403386350c721abc3ce810105d2147445184d3014e26541f480970d2e1f2435c86eb03fe086c57c451d807a18dc30286010bf218ec31c8b3309a6147455082cd025e3c2c596856715d62cd42ab89a8820300f403684511342019c30285f9162a2c8c08080a71542111c28e809705360b3434c812f0f86018c37083d320711e7631f863d0c7618e411c81870f3a0ba43e588a309a60f9454a48a38c6e18e44c647cb8c6e18e45458b3302d6134c457479d8c6e2a24591816b09a622ea357c05b0c6e18e45358f1305d2263228ec6050bf21e72178c3db08610afe31b8b231642134c29589f4828718d431c814315ae0afc7e38b24857f2b3c126804d15ba01ac31986350c72178c2ee8adf0ad610f415f9067042e2a0c0d2851c857f2b742f18adf087a18cc31a85dd0ad62b3c054824d009a3e0a0a1c05b0c0217e431a863900ce0bc40a18a6f160a01343fd82bf0f9607d482a86af163228ec10b80230b0a2d3c786856f0a3a2d2a357c143057e07d45828b4900b629bc17886050c0217e431a85990d5e0b3455e8585169e07942b7900516711abe0fa8b05071618dc30085f90c6a06543578585169e15bc527451d813e3d9215fc1431692178c5a5843d0c6a18cc2ee856b00ce18e45a28fc7160a1fec0268ac91ec9050e30285f902860afc585851d059a2b0c15488d516da18042fc86330c6a18e4174895912ae171c2c289548a3b050c15f8b6d00b629d431f863d032a22945b486510a3a0ba458f90671526061c0f2816b165e226a28ec05b14ea18cc31c895903ca2cba15fc1430f960bc431f863d0c0a18042fc86350c720afc166851d20ce085c0c3802312f2235c033805b0c6e18d45348a6314fa299c52f804d05521124019816b0136229c7f383e7114525e631c86350a3a085c01182130432419c2fc814305e2019c3008b750b0a25461ea83a88a3b147430285f9057e0b340a182f10c0226d457183d30b0a237625883ac91330134838472982d6226228ec6050bf20afc166814305e20e2c30086350c72147410b802315c61ca446bc5851e191ca602d86370c6629a45318a7d1e2629e41548b708a3b147417489ab11ad14765938aff156e0aa45b942bf82860bc41c586350c72065428e85cd07a63f74394801b007a085c15f47298c0217e4031810f21050afe31b86390e520ba415f8aad135e2a6445742bf8c6a18e426982bf152a16640b588b091af18dc31a863912ae254c2cc82be8e532c9c54488d71645173602d863f0c7a29f47898a79135e29ac833818711ae297a28ec19502860bc41c5863f0c7a18ec39488a50b9a419c21b8187166e14722e6c5cd1372134c4d78b60914b18142fc8b568e53016c31b863314fa3c4c53c8a770ca214ac525414385e2019c31986350bc617742b5814316162dac026824d114a2b0c15488d50356075437087c30e5242c246ac6350c723f1c58f48a596ce0e2c0ca8b5116d22a5c04b86950f8e1d7c83a83b1077e2d54395c33f096a0e9a0a1c6350c723f1c0a1451d954214740a2889a828718142fc8143059a18cc31a85dd0ad6178c178806715921cac45282e911aa2ad4586804b016610f405480970d2e1f2435c814902ce097c57d48d580b62354154829d14c6079455d48d58356013431986350bba15ac2f1863d0c6e180431d86390a3a255c4a981d508620fa4372833f008a1e3434e809716820f3c03183a7097e158c1c248a580ce2c8457f8ab7087a02a444ec04d05522aa2395c63f0c7a18ec31c8437030e2274174851d114a0aa4586872b150d229631c8ac50e562a0244ecb2115fe2a2455b840702d60aa444e41438c6a18e47e381950bc60bc41c580671592050c2e68b1b161e06ac02681950c6618d42ee856b0bc63ef45a98b6e8b9b18dc319863916421734591852b12ee292c18e89a68e5705ac20388ac8b97016c31b86391e2629e45af8a768a3b18dc31a863912ae254c1f389508287065430285f902220b140f2805b1e2629e453582e902850bc60338fcf207a14743e585cb16922c140fa8b470ff60cec1788abd01661cac2cc8a3b15de00cc00b86650f921a5c04d80968e570bc455e86050bf20b34582903d03ea2d1c2ba805b14de18042c6863513010bc6582903d03ea2d1c2ba85f90c02163431f863d0c6e03ec17884d3157e166458c8a3b20ce05ac0c388d48b9717e481e86010b1a18143958b0b16da3fe4566903d16da3fe42fc86010b1a18fc31e86370c6606545b486510b9629441748145163e237483381868e5740f43e585f90c02163428e8fcf00ce18fc31e86050c6a18e44c182cd15621cac0f890670426085c0c38219034a22944bc8b09156a2a3c573833b016605ac019809b002e2a1403a497985522b04540857501363d92452c8a51fe6402c452c6370c7225544bc814511491cae2fc86010b1a18d431c89b30e562c2457f8b1105d216644cd4ab18bf218042c6863f0c7a18dc31c8b1315962d941548b790ae225544bc906b028a419c0c388a4930717e481e86010b1a18140ca8ab103ca0b1455084d3161e2cfc14e8982959b0b3456182a912d11cae154872b05d2) (ReplayFast.packedGroup 6 0x2c1411d8af716322bbc2cc821b03ea2bf47d543e9827e1dac025806b04d618dc31c82a10482258c4a783e91f5608640fb8f6d163109660808107054a01ac09f86050bf20634163826b0c7e18ec55083e907ce1a6411d8af7046a199c1f5804b15ee04fc30285f9031a0b1c135851d208e09621f5c63916522c5414f83ea84b3012c05385cd1ebe0a7c12c8b168ccf01ac0c686670d391a6608081070e51173631c80a71ebe025c4a7869903ee1f0c55186ad05ad0a960808107054a016c53a81e316162bd40d38b4913420634561804b0552073436e87c70df218142fc82cd166204fc1358639014e253c12a81f704324022152c5cd03c60634152806b0c6618d43948b0516562d3c5778241014e069c0c88b4d16b63d942b5856f0bba07d2394c18d054a18142fc82cd0b9a01ac09f826b13422a841f483e70d3a26840c682a50a3a411c39480a7012e3d7c34a82190f8e3db47ef86c902ce1e7228ec7fb0a3a1cfc5458aeb162a087c0198b628dcb005c44286e48f3b067408b8a9f04362a8a394c2a516022a945759073034e3dec16b469d831a2ae455980a71ebe086410d8f6d156d1736035813f04d6063402d86050bf229bc5368a630486012c05385cd1eda08ec10c82cd1ebe0fa45504667847618d402787f915823f6456c45cd80d6063402d8a6d014e298c02585cd14c202bc08b819114f2111c04b86950d321f1c3e186c90d5a068c08181050536140c55045cd80b629ac536863f0c6618ec8238a5f047208740c888f90c9e29e216bc0af022e040a083c101027e016c08382d703c229bc083823b00b629d453585cd0b3229f231ec021070d1736035823b0c6618d47ec85e314821e72083c101031a0a9409f826b00b6041c3b58a6f16922c140f28b3905423f0c0358b0515922c647b085990dca07d43c685e30d3a2d2c5a28fca820f04040c686050bf20b3408385cb83ca18c21f5c94f03ee239215fc5711ec90a96025804d1569041e09f826b031a016c31b863314d229d4531804d049a01ac154810714fa11242cc8a6b1eda419c10c8a6714be026c0198b6307ce06444be865114f1041e035804d00b618d431c85e314ee2d0421e80970d321f0c370810703aa06940d5821714d5041e319863514810406080823b020e2b745928fd915b611141528ad31fb22b6c0278ad704762b441248f9d014e41347af42a5820e040402d81e114c9096610d8aec820f040411d8f9d0b96041c5a486671656029c11d8af71fb22bf42e68b46820f172c080823b00b6041c53a83eb007a08ec31f863b155e08d431e41078b96199c08085cb0c7e041c11d8af71f3a18cc31d86351fb20afc2ee825905d21ca40ed8aa1046a1f9c152863d0f961fee053809b151518f604284630c7a018a152c3e905491f9e31c87e68c7b18fc31e8fdf026e06123e5c0970d2a1f1c344873f15d62a2c0b58033043e01d239fcffd1ebd1ca631e86370c7618d431c803f007a3f6c0208a9d087222bc45883e71159096658a8259163a029c2e6c04f20250afe2e58aae820f08ec02d86370c6a18e453582bf05d2041c7ec8995131a2abc53983e7130e29ec2318427130a0ed453845cb8202016c394810100b617342e5810103c208ec08345cb8202016c39481010c6618d42e585dd0ad63f642f1823b1f3a18dc3e58b1f16ce2d445ae8b6b0492013c21f83b9012e1a643e1873f20c20e823e5c1010c6618d42ee856b1fb2178c11d8f9d03c21e7602d8a6b168229dc5398a7b049210f4027833b07723f522e5c10100b6172c394c1e114dd172e080805b0b9617360f08a748b9704042e581e10b99198e81082068b97040411d85e303c2016c53582e90b9504060808acf009a2b74035814315ae268456980a70cc62b9422490128cc7029c56b8acf009a09ac39483e915420a6c331472980d6029c02690128d5f010478541018202050c3338b2b160a1fec3574701844202747af41018286040433341cf809a073a28ec63f0c7618d431c823d04250f9632f88c4820f016c31a863914fa29ac2cc82e91329040608086390c6a085c0d28143020e0f945854107828618ec31a81010c72084c10b81a50046086430085f90c66177428e8195020e1c042f6858909623c1a380c05b14d21abe053804d2029041e2b581a50046006c4d0805b0c0217e431d8a6d16022ae4839804d016607542f685890dca0f4c783878d00c612843588115020d1476011801b1342019c30085f90c760664357851d0bda16241e98f07021e018a28ec05b14f2111c28e46af8046016c30085f90c7629b459984d30bda162455081111e0d147602d8a69014e01347af4101828604045858b1f03560f960268b31014e4052080c6350c6617742b581431342019c30286010bf218ec31c8101032a0b3455083e50a3a0ba4357803d0bda16241e98063022a1e7439480a7156a096c02589950e020fa47b1472985d2019c394479d93422c0455c9073009a3f247bc90568d5f016c31c8a6914c60aa44a7451d832a14721f2c63f028618142fc86330c6a17740808195059a2a842b589a100ce18f431d86390472061c28e82e90d5e1ca41f28a868e5301347e481ab009a1b94370878d0f861a74376820707d2029c04b46af8c0a17e41668639160241cc3948a8a8a3b268458a8aff156e013405382a90cc50afe31f863b0472))))) (q (q (q (ReplayFast.packedGroup 6 0x44c0ca8e75089612d473647cb80ce02c40b481488d2b04bc16487cb1b1237fc5f48067009a22c467a812d0d2925662a680248d2b02d4021824302261a5446ac02d1b8522c6051812102d2417c7fd48a58b6a191a34ac0a3096a12cc7258e530896025c7af869504321f1c042867d00ae0eec1db8e51084e392237ac7b70de91f2e09782c9114a1f2c4578bbd12aa04b466c48af835601a412182e911aa081c37686eb0f861f2437086fb0e7e22bc095908f17f922be12188ae8f97090c5ed8d8501460ba43e5812d19dd2296452804d11622ef44aa8cd9016a044c0ca8dad014601a41219013089612d46d249558146090c0908fb91ff522c60d5804d00d2090c17482070dd61f2434b86fb11aa22c405a811312aa028c4abc24304b525560ca82431852029c04b844b11af12d460e48d5848606ac05881690a2522c6121806903560ba410386eb0f921bec457d08f17352296034824317b6361405182e90f9633bc05a8113032a38ac45288ad8f921bac34e48a580921a5c04b844b096a38823e5c12102d21dae34f819c8e7f01343e5470181463fea348c5b10bd9060e2df8646825f0b240c18d931c0638dc12681ab025e325c04d820382d61a4410f8dcc825f38dc126806703560ba410386eb0f921c9c34b86ed0f861b840978e5b053a42c2097c03d009a04bc0318fc91cee15c473683d31ce602a404b8441032a39d20c1c2c90486080c39f8d8900ce029c3b58c8902d622b43808e3b053a226c45281290303060c3228180915b009c453cdc304423ed2380c12f19123624033804d032a018c7298dc311461c023b5c0a71b12090c01e876b1c760a74452866f822a04a467a81690cdd229603183dd032a3944729852b12c91dae01e80a71b12019c026812f00c6370c72a81a7032a394c451876b1ec9228e220844b1ca20f4c725476b8ae20f54725473f848601a40d5876b0e7e31bc10e879c910b027410e816b0d211fee14e8c9a8ff302b405a85130fcf05ac0b48c488e7f06ac35c824300d20ba439f82068d2301a417482070de21e343488513000a01d23b5c76b035601a41218d7f04361e7639f82008ed706ac034824305d2081c378878d0d7e1dac3ce814c8f970a747b0479d8dd61f24365869700d20134121873f043606546f980a7206d1dae0b38fdf04321cfa3a9c1691a011cfe37587c90df61b76053824304ad1ae610e821b18f5144e03482e90a260522101c2431bfe361403482e9014e1ae4640821d02d6080c378878d0d221afc36e46b9814e0ba4121803d0e7e08647ef81670d3e06840ce811500c60f7471481950a5638aa34fc0690d9e1b2c3d987c90dde1ae434f473f84860ba405380691ffe080a2cccfb10dd50b262cc82c91c32397c35ece431b36019c2fc80a70356090480042c98592364c7018e371a961aa603382e9049a06ac15482070dd61f2439390b08593090c15f86a90592351c64482a90d7a370a38ad02d03391af604e804d034e088479481cc8593090c03481ab059234bc62e82e9040e1bac3e486fb0d791b7603a800502911af610e809d04ad0b2615481ab00d2013412182c918de087438a42c9855206ac034804d04860ba416446a9848637fc6c28d41190201a417480b3043a080c378878d0d7e05ac0a44699889638a41e98e20857f090c01e8699009a1b746c48d4700ce1aa408a8063014e0f741ea8e551b86394472581a7087e0afa354c2430d5a1aa43e386c90df2029c35e46dd84861b7469782a9035601a40268f610dc21f0c3768201043635fa396c0690d9a1bb40ce82010e53059c10c8fde8dbb06ac034824305d2081c37686eb0f861f2437086fb014e01341218f6105523f3469c46bd833a059c7fa8fde8d5b013415490568d3336140538d41016637fc174806904861ab40b381490d7a1ecc37786988d5b090c7ef869d04323ffa2ccc5991c32397c6cd8e431812028c0d5806704821ab235bc0a320bd1ab680085f98436376a2e6c69b088214ac34a87c70ebe11722ccc5cd1c0637fc5ed8d851a82090c03482e90092028c05985f9029e133c08e85991c561adc37686eb0f861f24356872714a60c8c25086490a4d1ade051804900d2090c10380071f72014a2ccc0b300d2166434ec0690d33081c340c1a91b79166637686eb0f861f2435686970b3204122fcc0a300920ba403482430d761af43e187b30d021bbc10380072055143e288850f210a0c9a2e6c24d0b9a0aa46978d4b175e351c03380a305d206ac10386eb0f921bec12d45cd8b9a2ef46c98fbb1a5d1736126804d00ce17e42e68e36873f0ba40518029043a080c378878d0d220e7a1cac333072a199e250856b075e39b22fcc2e903560b2610382c90dd917366a38fbb17d1166628780968a3b08748004513840e0fae7f686bc87d33edc163c78d0e590a96126804d16b242c2135c2a11eed096611d8d41053e382a11dc2a9053a354a0fac72f0ea5041e3e386b6820318fc30285f90c7618e4080813f031a041c15282c704d607d45619087129e096411d8b1f03ee08d4472425983ea041c59882a5161618142fc8101031a0b1c3198ac3210e2d244b68639129e1f840258243154204fc13580a704b22c7c7b682191f56144c0c88b6884b33d840fb8f2883eb01ac080813f0c0a17e40c682a5058e09ac08382590ed62ce4595804b07d2) (ReplayFast.packedGroup 6 0x293a54cc56b075e32c21f5c14907d6081a54bc4f90c8d2a3e80e80568e03028c11f821b0b9111b60d5804d047e01a4547821b19ca02c4380802b0cfa19fc7c686e90cc23dbc0e68fe9040e14ec06880d30c320bac351846d152b19d43814a8f814606ac11f85c904023394376901d0e012a2e19a857113063fa2178c4fd030a190c1784a879d3a15c47474a85809a01a466282a1114e3da41ea8843087e346a541ce9d07aa3a3c540c57114fb10fc3e64a7b8ae229e619a839c94ef173c6164a7588560212531ca6114c529ce59d864694e33a645308d7094df189c32b4a6d8dc61c6416946b99936298462e42378d720b22119c2370c8608ca535c4630bd929a60d58a67847e086c0974a659e1a359a531cac30c8d29861508a5f914e3de44424a4f83560b223bdc77b0f71292e21486469483064c6a04a3ba03a42524dac169136926e619f83848d6f047435b45c9835200b410085c900a526d601586f0936700cc0d48075129a0802456c0a711591a660cb8e2b08821a624bcc069043606a44bc48ad847e22b46de49b18d0a3e8c12b4343868a0d0c30649af80a63dd4442499f8e1e1c0a456c21b035204ba165c1a9050a08040e082bf8dae1bb204bc097053622b44cf82bf115a0b2c6448d8902d6370c120809d006626ae11088b09343150c01242cb915a06ac12082bf012e0a6c1658c6f043a255610088af8dda17e681188a6859706ac12082cb040e0804174821d19450afe456809705360afc4cf450d823a221215fc2bf115a025c2fc8d8917d2019c4578cf505363eec6a380431c86028c120804d032a394c28681cd034e370a286c6e31ed23e34367907f10861be419286dd0a1a08647bf81a08cdf12d41d645f9915a090415f8097053606ac33788a70dbe3fac2fc82008cdf06ac0348241009a0a6c45386df0dc63da47f586cf20fe081c10082e904322ef405189551f7633641928d2f10863d6c0b381a10a1a06546d642bf915a025c14d899f115a025c14d82bf1342029c6c482410cde3624120803d009a018c03380a704b61be43c889a99146065472949a78162144a4d0c8a71f1a1be405386bd8482096a15fc8ad057e1af24cfce5f1b2638dc4cdc24905d206ac10382cb8dda408c0e642c3858617fc16549839fa20e72456cd851c3237fc12482e9012e0a6c19088ad0e4d2606377897da0fe0c822e6c0ab0b9925e611f9000916301947da47cd809a3d923e4c04d15511f1e01f8f1a8ce7013c33945138492144a3e2c06920a51f0e05289b08f83110483a468b8a021a2a3dfc24d133d1ef62238fc48f6f02c482147b580ca416a3d9c2471fdd1ebe02d8f1280af012402b40538092014a02cc04900b1015602480548293019c0a441cd809a073203cc06500f108160348204840301a4100414b80ce052a0a7c067029d0e76027839c80eb019403a43ef80d60fba1cdc04f07350e8e02783a28743013c1d0414d80ce05320e8c04d03a1075602681d483a701340e9410b8096042a082c04b02090426025810887db01ac1f6407780ca01da103c069040d0fce03583f28f531f143de47798f8a1de23cac7c50f2919a63e186688f3f1f0c3cf47178f861c5a36bc7c30dad1a963e186a48f231f1c7f846618f8e19823a5c7c70f5d1cc63e3874a8e471cc4391470d8e621c32363c7310d8d1e163c887848ef71e443bd47718f221dc23adc7910eb51e963db87a88eb31edc3ac47498f6e1d223cbc7b70f2d19d63e686748f471f343d2472f8e5e1e8a3c7c72f0f1d1d9e39787668e731cbc39c478d8f1a1ed23d0c78d0f411c6e3c6871a8db71e3436d478b8f661e2a38cc7b30e311b3e3d986ce8ccb1f2433247358f921cd236ac7c90da917de3e085f68f731efc2fb46758f7217da00bc675002d19c633880168cdb19b400b46698cd2005a332c665002d198633080168de3028402486f0915f01240518121005605a437848a7809a2a9a442c0b30207012c08147f9808a42a23cec6331ea516ae31a85aa8cbb18cc32e46598c661962181c6390605195e31986568cb718cc32d44eb8c6e13aa2d7c6350b5d13b631b84ec89df18dc27744e98c6e13a22d6c6350b5916a631a85a8861318e418443058c720c12180c639060113c631b84f08e7f0d1c1d346eb80b629e2370c05b14e91a5e02d8a6c8d2b016c535451d80b6299a1cfc42b0c8d0b2611f812f80d2400204bc2c9025e386472f8d9b1c86090403381ab014e025c28e8ca2812f397c6cd8e4300ce0e7c60488b11a1604b405a80a70226065475f85f90356090402682010dd61f2434b809708961a521cfc131007a397c0538d9b1c8606ac0338241009a018c0ca8ebf073e1a5c3e486eb0bf2080234dcec10ae21a5625a8eb2873f025c34d820388963af41e98eb2825f0b240978695073e364c5f98e031c6e325c12681ab0132080a1cfc243073e36146378d8900ca08740d5879c873f090c033839f0dc22fa464480a3005205ac45346f1a0be014a370c04d00ce090c17481ab115e1fe410381130dd606543e486970df61b84051809701461bc410e82568de332e422584b519611b86121888517110e7e03382431bfe2f6c1cf8c808d2b04bc16486951b262fcc7018e3700ce0ba4024824d0356081c37686eb0de21f0c3e4878d0dc21a5c35f873f1cb6028404b87cb19f604ac3e58cfb016a)) (q (ReplayFast.packedGroup 6 0x3e6c3748789012a09241028e1905ce05140cb81931c5635042868f911616192428c86470a5610a471446a7959e021234ec2e902911a6612482e90ed507ce6ff8d8503e632046de809b02d600cc10f8075072b0e5434741f3812e36146ff8acd1c161a640f9808b015238a439481371b7a06a401e8d8519de02c401b8285158a0b2c35382190db602140e2842715a6387a0f9cdbd0e522ac434e81a9016200dc1428ac50d421a9c08386db0f9607cc0e04ab18e521a740d480b1158a1a94396472982d21a7609b8cee8d3300f46ff8e0b1616018c6de81a91c5a1ca46778699011602a471486af0592387c01d855715b605f455882bf8352080415f81c28d33382c01e80631b7a37fc34e8e19035238b43948cef00ce2c2c34c809315b6059c0cb81931c56350405983dd07aa0f6c7148e211c3e14ac01d8335033e1b3c3364adb807a3f7c041822f04622a5c520c0f101f202e41494699807a018c6ff869d1c321a6412f8fdf02ce29040338f7d15af065c7154729816205a401b8285158a1a9c36d81c50aae0f6c70f469d84920ba434e8c8102d6026c3b5469d9c160ba41248ad70d3a1ca467781291a82096405990648e531ca46de469d85d209240b4869d19de1bbc094907f04b242da56bc03d1c160ba412480631b7a0ec40d48729040e33bc37686ef1fa61b3c83f90b70536096405a811309422b5c04680a91c521abc1e98e1f1c422b6619a839a95af06740b384bb01e12b4e2ab8e2c959f16ec32347298352092405880370a261ca41654acd83ca025a565cf8d1fd12b260cf80771fee1b2a562c037050a0342560c34307092afe5338abd8542221255dc6a50d192ae62d885ae9533407c0cf4a7d823e2a92536ca61154908de53688a6825f06ac034811f07aa0f745438e8f14fa3a6204bc1e9012e04bc11b8e369367026c82f4237992e380c1238d9302d6026c6e68135843e26ca097c097026a08dc0538d8903560904637821d025d299e0c98d46949f00a40b586f0935709941764667823a06ac02680530cfa3e6c7c687910cc2294c7f4833309420e6454c4237814e08dc644816b0cce00cc6e148ad881601da333c2411356370a1cac6cf033908de0d580a7046d04d64568dfe812f025c52781351c06364c71b8bf31572199c7398ab90142019c55d8a6700ce02cc1ca4abb848e06ac0268027005e399c2138085043208043d986ed1fd615ac80e90631e2242541c88e6c872b091c0d5804d00a619f47cd8f8d0f22198408283951fd12ae608e8a668ccf02843338a678326352a333c0b300ce199c0178e6714ce19f484a83c51ced299e123804d1f363e343c881051fd210fc250856b153e39b2333c24703560134029867d1f363e343c88661020a3fa421f83330ccd0e7e0828f1f0cd904d65278097026a37fc6c48be90482019c05181931a8e02cc1cf8dc288db05f4323439f823a01340d390ab005a19f433f86651f363e341998105039e12841cb856b075e392a178c3c51ca90b260bf8429010504d616488ad149e1b8409a8bbd14ce0bc466c4135859222b452786e1012e04d423682f180860e7c178446d88da048408e8ab888db0b3c2364ab983263312559c4b1074d2a7619f83808e03008c1c142c9949e025c1648bbd032634bc08e870094cf0484380c7011afd0b2645682cf012e04d41648043032611b435bc121023a3312236c70108da05a467242c983260b246ba811d0e0237d2164c193014e06ac026823f00d21adc08e8d71078a0b2410c80850806158422081971ae51ade0c980a70e022a7410c808102ce37c469c83c50d6e4252527ca4f007a04ec78d4a4f812e293c7018e730276299c6c980671c6e091c026803d00c60ec40548ab30432021420187910ebe065c22c852b1ce92ace12381ab009a08047f5906314cf065c2208e74949f025c5278dff1ca204ec0558d8900ce0904026803d00c60ec472a8dc314ce086404284030ac2228c0cb8e52955f1c8c2fb4a67834e090412b86fd0dae408c0e785711c960f3c724803b0aae070a527ca4f1b0a36ac0d580ab14ce35fa527c05102690bc60538a4e826b025c45682f1026a029c557439f84320204042817d02fe0e7a558c219073e0212534c441154d04d6021813500c60f741d880a70356013411f806915662ad40538ab1087e29a41ea8de8956b110422583d51db52ace421879120da1d7c1008219043602145468df09563065c77542f185e2029c09d8aaf94d22f32556c5090a0a2aa6082906f02952a9e0cb8c288b9b348422081971a450ade14d82b714be2eba178c5cd05e12a960c98bae8b9b17346728117032634e22e6c1ab014e299a178c1ab047e1734100821b05e22f34551c03d1e350bc610c82f117992a8632185ec85e300f40318fdf05e202122e6c0a70356013411f80690dda1bbc7f5902315e21b3c83181cd1fd20a6c2e68aa1173605a405887cb033e052c1738505066230a432a8c2d0ade30aa550c23f0dda408c7f4803d00c60f4c5508df50ae237a2550c0a712f117360d5823f0dda408c0e6829b009a029c0348feb20c61bbc57885cd1736309c3e5844108860b9c6148aa1185917360d5823f0dda408c0e6829b1fd21bbc57880a7009a01a401e82c90432086c0428ce51bea37c420187cb0ade17341738df71be62a8632a8330953f0cfc1d74a9d8146) (ReplayFast.packedGroup 6 0x65472984410bc63942284c20303e6025c2848be91b1207942e48c891c76299c6e18033034e3954033804d01660a8455e86ab0d6219947b4833303a215ac2b889511c9517265f481e51b12064c5f48e551b86069c01e8e3b1a8e02cc1508abd0d561ac47b78f6903a215c472585c9158a33d409b85f987aa018a2e4cbe9163e059c0b48cf5026e2b6a284c2031c86025c5f48d8903e6079471d8dc3053a0934033804d034e07347b48843053a09340d381cd0dc63c7c3568d470e320b4c1428cf5007e04a44d4806288a702c4562420383e6025c10184530a1235fc1238069009a42ac33e87910e5a2b7a284c5c90a11173622087908a13064c0d582470bf208043338069009a173433e86830f221b3c0cb85091a722ab46f94667848e01a4016821f18ba02cc33345cda156014c0148c7a8b93172433e8f8d048e3fa40d586e90402086402680690f22016c57789b50b992bbe0218aed9eb605fc0be86a6955b067c0598aac8b9b34942e6856f0bc6349a2e4d0ab00a64254013802f00560ec42e48de119ca37d419f83c51be2127421383808b9337a41de8df488a7080c22981f30b9231bc12381ab0bf2080410f8d7e8b93172482f90ab1afd172612381ab02ce35fc2e490ab043219fc04380810daa1cd42018043008a33646cf8daf005a155c1e181c5019e0d8a575c0290782102c02a8ae7a0b201da378c16b18b914260b58c7a88a7025c0f98203048e06ac034804d0a1217e410382e9194600a4029867d0cfe1a0c7c687911fee1b3c7f4816b00ee067c2298ebd0bc63b0c2b78ec08bf3091c034804d0dda3fac80e902320c6014c84a8fe9005e00a41d883910ad632ac7878cb08a1307cc10185f9048e14244da8d0b008602040b3824700d201340ce86f10d9a1b24017901d20461e4475590951fd20ec41c8856b1e1e3aca572c5b50b5d17e612381ab00d2013417482070dda3fac80e902320c642ac02990951fd200bc1d883910ad637847878de88a1308642e48dda840707cc04b82030bf22ef428481931a5d1cb622784411b62178c6d54509848e01a4026872d03ca365c15088a70dc63da478f86cf108604240cf850915bf065c6d6472d82ce2b7c63781e51b2e0a843964adf848e06ac7ef821904021bb481188a705422b0e0f28d968bf317e45618aa4959b16c43234ac3848e2b0c565cb8902d604d45e64ac3848e01a4561819718523df42278441185a178c6134ac38dc2091c0d58069009a293c0b48219046208bc5cd820100863fac8318a691497309c4aac2c90c8d17e62fc8193048e07940b58135113122be2a08566913334e45308dd08db3298468045f9832617e234fc5b10bae16b22fcc5f903ca1ae22fcc1e5048e06ac034804d0bf21b640cb8d730d3e3f5c42181ff204641b43c686cf114e081c0cf829b05ce14ac1988a710c92178c2e78d768d3f065c6b9844f08821a7c6bb46d983ca091c0348a61032e3a6c7be844f08823a7c34fc5e314e117e60f2803d048e06ac034804d02ce293c0418219046208bc0cb82010f663fac83185f90d3e2b0c6b98441149629c234fca6102d204dc68045f982ce00f403185f9158605a456d8cc48bf329841ea8a86840707cc12380970406366c5de85f918de2264697869f0356059c0b78cd9007e02d409481e501de365c6bf8281053a00cc10f81c105a61c6436c4899855217e4637872d9afe091c0d5821f12a917e612381ab03ca365c14e85f90e591a66026869905ad1a7e09a8d7e8d331ac47b488a68a0b091c0d58fdf03ca08646cb8201053a22ba101c1f3040605ac12381350d32376a101c1f3048e06ac034804d04062b2c60482e911321a7c1038baf033e1bbc7f58af120c60534282819518512b2e565869919452b2e0f982470356025c01e8699159a2b2c09480631d820ec456f82010432021457186e70ece06542318ebf0f823af2571cec1048e3fa42b883d51d652b7e1238069009a1bb47f5902320c63fa42b88eb3032a0f4c75f84411d792b2e34c8acd03ca39fc1238069009a342c0588acb1d86178c6ed8ebd158a1a843c8844115bd2b2e34c8d0b0162079473f824715952b7e0ca8ebe959b1a646ac81e514c239fa565cddb1d822b142b78acb0d41080e04b814303e6091c0d58069009a059c1018c0917120ba45278169040e08bc1188b9b0dda3fac0218fad20c6020c3568baf032a30a42208a4b184d080e12381ab04061fee65182e9040e1bb481181e50ff6229a101c167048e06ac034804d1fbe00f410c82010dda3fac7d69063159a05a468581e5156206540948ebf00c611041014acd8356091c0b38fdf043208043769023007a020c566842715af06ac12382010dda408c0f288a7053a374474e8e890aae00ec15f4acd959a0654569c1e5114e0a7474d84411d312b3645381e50475096612c88a69563356455e8e7e949f059c7ef8081008626060b48b9a854b0ba414e8981040d081614e82a483e736140f98bdb040a293c64045e58bca191a3c4c5330ab91dae267814e840b025c0f98bdb1b0a37fc05082050ed638643c4802d1b791e2605080530cfa1a0c7cd81070d9e067c0c98d410166294c0a5850315ad1dae394867d00a6001400385128e530ba412481070dd21a740088206840b02840b3816919de36f402181a9005a02040418053043208bc118867d0b92))) (q (q (ReplayFast.packedGroup 6 0x4543e3824703ca11cc08a8aa2825f025c11b8247035601a40a48115040600fc031812f1b5636bc1ea8a811b4904be04b8149022a08dc101803f00c6079409a8097029208dc10181e50286045401f8063048e06ac0348193025e0f546ba8d711502359a0a1c203046205fc35c8115007e018c0f28247035601a40a1823b04b23af476083d515023aca12cc24703560a9211dc1ab009a39fc11d83cf15ae0864353423b9cfe3a64747843f055508c608a8203007e018c0f28231026b08ec0c9824704b204bc62e81351a710966123812f0de108ee01f806303ca091c0d5804d057e0ba415582070dda408c4538ad3032a08ea118c03f00c6079435c8fdf0106290411884f906da10c2101c1150a0a079412c8203030200f4031853b0246091c0d5806915063a6229dc2471a4234040c98a848a0b33640918ac284b3091c0f2825908e71f9c238813519ca048c6e844719892048c64d42598406091c0d5804d00d2045401e8fdf00c608641008feb025e418c0c98197156a35ca101c24704b2080c43a81231cfd0b2e12385c8857f091c6518ddb1d8200cc10f82bf0f66155c2b88eab079e3aca11bc149022a3614585823717b6012409280a1024204747058cef1a8202d40c981951c3238ac1658441089638a47108453896a0f4408983a705660ae41f5c34b07a70d2430642cb8d020aaa15bc06904923e0211bc149022a08dc04d80a919022a8c7144237812e052408a8dbd0352361411b803f03ca018c705811f1a820f541ee8e211c52013c21f82ab03263862155c06904920ba43314237812e0524677812303ca382a0f9c6db0ce105260a4823703e602845f442a39ee6073a0f9c2370292022404581f3012e0a8c0548e510136322435c803d0a122c7c4aa42a39b12013467a80b102d2370c0d3803703ca38ec22986a1020e3e3433087cb029611cc0d381cd039e14ec133829d05460a9e55782ec846f0524050823685070d0c1c042598356342c1528d00846f05240f9809704b22ef41538add007a08dc35c80a91b560b241414237846e366c66c81e51b2e064c69782a10d3108de11b82a7813631ba11bc237015236ac282817f0d722b7401f82838a12191a11bccd91afe07946cb829d050a08da12cc14903e6025c12c847105961ab42e78043018a064c5d780a9184e02cc5e682cf03560224045804d056e297c15582a705060fac1738331032e192461483d31f5a408c0828fe90942128c2b58c1d06730f441d6428382ce293c0418219084e080460a86ed00761b5c334833905051ab60c986b90116079402180a914e20b242848a630d591ae6117817d1fbd1ab60f28043059214240cb81ab1aa63a6c05986ad0dda080410c8fdf02fa29ca356cfad204604147f484a1094615ac74783dd075914261188a7488e314240f2819301361ae2165c2cb1736260423845cf94da2ff2238c08b011202a461380b103560fac173804d03262ebc5e68699006e0a6c19881970c9230a41e98fad0cd2041419984a1094630741e883a687a7023404587b10bc629da1d2c78109ad0b2e0f2819303560224046808b009a02a4538889905960e946a98cc51aea114c05880370d423e343308fe9066615ac2b88a64874b06ac0598a6114be0fac680829b05ce00dc1d287b1066219242f185cf1d3d0e960d5804d204619a47f483330ad63c3454342cb88e205a436c4259829207cc04b82cb04b20f4c3a983a50a13026c5c443a5807e07941d243d384b20b2c0f981ab0292022c04b83d318120ba410386ef20fe14243c28bfc8a1306ac60482e9040e1bb481186ad016a04ac4538fe90536044c615857111ad0f4e021808d011607941d28e7f01523af45308d590252018c3578ec107620f4c7558a8b1d650e960d5808b05d2144c10380ad0dda408c04588a71fd20a6c11d829d0ad604a4031811301522a1c1d28f0d1d3109660f981ab0292022c04b816b04b21fec5c44259812e07cc0a4808b0596050c28485c90356022c527821904021bb48118fad02ce010c0418259156204a4571806284b306ac10086ed2046059c12c80b5025203c456b836d00c51426527822f0462010c0f280a914950b2e0f981ab0292022404580970a121c8439681e510ea342c73f80b101523af46ed803d0356013401b82cb158a086435080851f1a19842138fe906663aac2b58f0d066a3aca43ac1ab05d2144c10380b10dde340483f8785853a42da396c72d0162144c3a9c09b19451cb604d8c488e4330244d38b9a8d5b06ac6048baf05d21ab443a82068a131424101c1ab04060ba410386ed2046229c14e87528b9306ac60482a517f914260f2898088e305a4662420382d2342a0a4c1f3040614242e481491c76362423890ab1b8511c633e8f9b157d05266c4814908e23224014805302d626ca238ccf50326351c05982cf00ce01340218dc3034e00b485589af0cfa19fc34182ab054e3e6c08386610daa1b3c08284710506052c0cb8e530a6f140c0cf428382ce020410c81c103860a2429b8a94829300ac029867f1ede36240588dc302d203441418a670056014c34186cf0cfa041c7cd80b1063204140a4814b05da1c843c28ef7033d172610181f30a12172404b46e9896a044a2e4ce430b923622333cf730399172612689a51a8e019c0268dc31caa069c855867d1f1a1e440e7856f1cae) (ReplayFast.packedGroup 6 0x1a9c3cd42a38546015a3cec6250f392a0e18c8658950318843184a7d94fa317c2028c5a94fb101c2048d6294ef187c3184a758f721dc42454a738ee21ee2538c4fd086d29b6668816b188129a62ad8a678f2e1c22532c263018e0a22531c263051129860b58c3894bf329c10f8ddc949f087c10d8c92949731dc10e8dc894830f9c2cd4a398a6a07dc2ce49b58c363d3a4d9c70b0ee21b6a253c61b01fe03242538f41091926a623580cd0cf5269e14489a18e1a1dca38fc7970ab1096622282588af311ac2bc871e92b311f428f84f092ab25544ac499b88fa13ba4c0c16f02d231c24acccd302de31a24aac16902d6310a33bc6770735235e313865a8be3011404245ef8bde17c425248d5836606d430648a78c1a06d479348a3810a0c540414899888a0cec1d18a9b07e521d605986f28ff70ff420084f501f11f9e03584470f211f1e1268fd68f7708a404247b388fa174a3d8c5350ab91e3620384051889050e0a1839a8f1735b46b7856f1a7d1e1626983ec8ebf16040ee47539156116a396c0af016630da215c42b0b7a0212390c6650cfd1bce0258a388b3308fc12a859920951bc6226856d07391bbe7d781088ddb13f403f818a8dc314cc2ad46db88d2123236cc6230c6103e623e84ea81e703e400c80f28daf0d1c1d443898b7217b21bfc37f003a0e22361c045083a1ade1a083808d5b17ec2b146a984c61a9e38682868d3711dc24f469984da0a5a340c7a30de519c61bb85668cc706c438945e189ee174e0ad84ea8b9f151401245c980ce01ac178846b0afb1e042bcc76d091915ce074849e8a7715144d0451b88ee13a2284c30d0c8d14160aa84ea89b7063c32d44d1819e05c2179c2f3201a1b0a238c20b0b5511b613282f287a701ac03483278a6a1682178c46b09b50b2e02687431fa63da47eb800d039d0b2627a84ee857f0cfc85242b9808a020a155c2e9064d096619d83bd04770e745638056846f012c25187bd1e42042a117cf9b0d11081e1218320840700bc05183c300ad08062a385a8838b090c42182c70641052601783b7073a050e5638054826b00f4041412f853e040a04bc2a90205016e04b8149022a016c6ff812f17d20494090811d1c7633d46a380b5032a394c0c98e43049a02846c48067009a2c7c0e28e5108a6392c22587910cfa04d40a141c5832a394c05084410f2219f4178814391aa015a09ac3bd1ca904be08a8dc3034e079471d811f0246351c67a803f032a018c7298e5507620f6c1ea88a31c92392c01d85570ae20cd41ce873d0e861b547b481c505a2074202dc05b0142016c0a48115025e2ef404d80a918de2a8c6d5412f80b608dc0a48097025e04d40a18203029204543e3414383ca026c5c480430a120b240f286e108da14241008080826b06ac09a81e507ba0454031803d013611c2097c05b046e025c0978143032602a474c82591d79050e0f280a9184d04be02d8149012e02a46138d7103ca047c74c405b846e091c0d5804d00d2052408a8097025e016c0a18125024204746cb8cd91a5e02d40c981951b3636b41178dab08a6369422588431ed241b43c68207114e0c742f18db10aea174a117c12119b2047469781931b36045405a81951b5a091c0d5804d00d21104295884303fe3da4836878b040e229c14d831d0226128428d4143825e08dc0a48097028608bc0cb8193048e06ac034811d1ae635d416587cd0ade0afa117c097029208dc0978143045e016c123804d00d2045411d8199016a04941558e7f1d7e0ae44218f69114e3fa414d869b02250ae6227844b1d863acc25a83d102260eb41d382b9056615e41e942ab822a050c1178199016a06ac02682ab13360a6c08984b50bc61344227844b1dc1134676e844d1ddd0bae01680568477025c0a48237025e050c0d5804d032a08ec155811d05d604740ca81ab048e0ba410386ed204635d47f4856b0ae20ce46b343cf8a9e2562175c4b11ace113415f4143848e013403482eb0326065c08e8d71028635cc3c8875f1aea0f143e042eb845e091c0d5804d00d204541e780fb016a06542828ebd1d7e0494220852b108607fc7b4906d0f16081c17588a71fd20a6c30c82af02261c4425084b50a2e3acc26885730f7514160d5804d022a0aac4cd829b022612d4239c4730882112c76d44739dd610fc76e43cf848e06ac026823b03320ba415582070dda4074811811d1ae210fc6b384b11fd20f3c2b5802f075e0cfc6b043cf848e3fa402b856b07620eb21b6c5790afa183211dc11d1ab108be35b822f03261adc0ca81210356091c1b682e9040e1bb4811804d0d6e08ec7f484b507a215ac1d6422f809a06ac35b81930d6e0db41558195024208bc690436d8242342a165c44f057f178c6bb42a58bc2191a11dcd0b1a46346c22582aa845f110469141439ae211046b9412f846e06ac0a48097025e2ef40a1813484072ff453e82ca82872ef40a1822f181230ac12381ab00d208ec3e6856f040508ee2f18c2d089e2a9a117c1430356013415586a9045e2eba118c4fb0c8d08be0ca8c29089e080e2f18c2c840308bc3234143984e050c604824704062b2c3708247035601340348a6920c63fac100821915d9080e0218aca828706ac02682ab088230a43548195175d04d65cd8981022e2a94390412f846e052408a8097025e04d43e38504826b)) (q (ReplayFast.packedGroup 6 0x2842273c16109cd317e12f880a89cf063c575863709ea139c32382271696187c2ee85e88ddf012c3774bfd819a033c40e4b6b833621725adcb5b09212d8632f892a9697235410b4b3f8036085a575c61d0cb52b8e05b80f695bb123416785f505110bce13282f302e12b2631c8ae288a704cc2294a4f81362b22004c0a50011292e5278a4a95170d5454547c7809a1f1a12ac0a704a90aae12482aa95a318246624a9b88a2317a535c03316c119960268664915b0ef45a5483f89ea2a6a406c09f1159129e23484a6901716ec5354801813e2baa3e2c2490f891f0605487c08d1703ec34547f7814e255a3dec04f0f791ede09087b68f6b00a43da47db89e61f6a3ecc43d17f91ece0188b6a8d0313f459f45f389ee1eca16bc04b05ad0ad6033806b15ba01a415a8ad08ba718dc31c8165004218d4200818f020108962d8880b044a019403587df18f616e42de8cc687a70d0424f4225901601a403280670c821f7c340840319b216f4112821518ca05541ff421587fe0ff4011834d0ba60852112c5b910161f7c66c82250d02100c035806500d233d464687d908a2177c2078c91191e0ff43aa83470f46321c1e9864b0ada20342f987f68fb31f7c34084031002202c3ef85bd0d02100c03280691916019c63285b90fbe19041ff83fd09ce00841a08347190a321c63a83b30fb20f7c0308c8f01de155c61e849f107d1f663ff81bf0fb133d63ef85bd0d02100c672c21100460ff2405c7df19b2202c2de868108060214021803d010e059c044800300d601a46728e5317d233d409080530d061b3c296819e90171f7c34084030b7a201e0428801803a0ff23eec6430c821bde0ad84eb0c163c9a112c68100d6019403487dd0b72202c0df82250dee1d6c208835906aa201c262880099df019c034846c99b33364677806700d601a40c88d8899df1f7c2de8cd919de01940358067032231ba663ccc70fad33be3408ce58806021400d821099b31f7c34085bd0806019c032806907fa0ffc011801d09ca08440428c6499a312c415f47dd8b7a1f72663c1bf0fe920162ff8300900706fc11247db82b630b2340c5b90d0216ec40146818b7616f403280690fb616c40df8805044a1a041e94cc586060c241868f36998318242c44c9b8a8216cc2b14c97823a162a644cf7500a919ce10d86dc847708ec3394ac383562b0a640c51f01f131de1ac87b098bf0eec5af4aa382622a8a38ac11f016605ac04d871498b7069c12681cc825300fc05a812901e130b623b84ea985318341a18c098a9600925fec337080a0fb25f9c5a50ff52dbe0928b6e979b00ec1df855706bd1c5638a812e977b090c0558f14975f01140404ba780ce02cc7b34af98aea2be25cdc4fd03152e3e27c849e971b11ac2454ac980622b225c5c6df039d2de605386f296ef029c5fa4b75899e0fb25b9c3b71dad19a62018380839300c403280af16d6026c34686891f5a19a43c881c902052dc6251810496bf2d7c1e083c31dc92dbe050805296db13d421b4b6581422d925b5c16f16d5199603481ab0cc92dae04d807696d3034c35286ba959305bc5644abb8062026c55d4b678c0e127a5a5c3b916952d9608e8a9900a52d8e33e805296c3088403c4b5f9d9a0f147684b5d8a2e1e3c3594b4f969e2e625adc7730e1a0a3a5acc60b0bfe12e25abd05921552d560d587cc96a7091c7f446958b16389a16dc2db0d292d46613840917152d3e1e28d1e96970ed460b4b498a7e158a4d2cb1301e1162e12689a48b0f162c2fd8586968f04746a74abb82de2aea5a2c16f02d231b25a0c2a9049a1bba59fc5c300fe10ea580c1a716012cee19d83ec96732ce45bd816b171d2ce60b7816916f9157e0df855e957701dc55d80d2966f16ec2d883fc961314cc58447218e42015259ac2dd0db108ee00a800704752cce29c8b0896370c3c58d4b31805e01541af8b2f8e6a19fa07ec0fd1ecd2cb61dd83b918652cae2e0864682930cd40a44b298e6a0d72593c11f17192c9608b8ba69643049408e81211981042e0ea8f7902152c7e5d8811717392c7658e8e311c4a15b47194b1d963a3b9c2b78ee8963b15c42ba8ef28ddb0c543764b1b89ee056c0c24b198e0a0a2258bc11d0242331a58ac30b0c8d2c4e1898f00962313dc3234b0f819a2c14586c9a10e252c2e1728f4a9613185c3bd82e2960b033436d40098d061d041dd839b001201522d3c5a50b4e160a580c2410f9919ce33981ce836f181c30581b695ff085c108827515fb0c341814afb834e2be612781ce951f2a3c3b14af7807a018a3a7c7370e9d2bd620e8aef86820fea576c0b102da052a571c081010a2b7e1878f0095b7134c0a74ad78166042a569c04b1085046e057811b025d2b2e1a7860c958b13947964ac3848e075255fc1ad04212aa60598169022e2aa255ac60d0b47168c49bc34f07f9233e3d2859a912b1e943c148698f461c0a41fc83f10d2207c06688ce90d3031c0678868907f20fc44a80c9126d2ac6414807310252abe13381451e8d2ab62ec85f38c4a195a145c35709221dbc3b987970e1a15742f9828a954f11f427486d709712a963218641030e0614021808495370fdc21c4a958a7e159a545c58f0a6615642068a878eb61e621bac7930f46166a1b2c36506ea009231ec0190c792a165ea8e07076e3822353c5350ab6) (q (ReplayFast.packedGroup 6 0x188407c82f90c1a151401286d986f615a216fc65f1a020b7c234861312ca123413187690db219d236dccf5019e281436d84c31add1b6e68082df08d21b6c4b6877104c6186c3dc86d98a62158a16fc6d905be13321b7c36f0ad108e60e384f504721d5c40bc3e511791e8e06688168eaf18e437bc30f0c8d08e663a8239038e33d427a8997166a1bdc0df80cf07c2192c146826312da1d5632f89648def18e4173864712163c5a363c3570921192e29a87090f4a166c2e287970f620d5c325865f05fa270a327c75d051d192e384870b0f2e1dc43d886db06ae340426089ca8823269c582440f8c160c2217ec4630bcd071e11c8411126e0bf40e388b686eb187432b41c78472071c49b82fd06ea27946d283e113c223b44e6895f037e01cc131840f0e1213863258286881f14d43ac87a50d8e103a1bac937123a0bf611c81c708220bf427088c308220f8445f8889116a14d430e81bf0cae31dc2e2837489c32244208c4f7042a138217ec1c7155a08e41f082fd0c9e275c47b8a09141a0d640df80730a661044543855c89a30d6403984d08c9f08e40e382fd019e36941f0864f0dee14d44ae88eb0c3a098c0df8657051a171446787088def0d6437b876f09211bde29a87590f4a1034363cae90b35193e1f08239038e369417e8aad140e187429c86570b8a166c3d387070c9d19761968aea8c9f033c4b38a630c970b3c7a542fd955a0f8417e893511c625244a5835900e614cc20887570f2a1db42ac858f125e1304798893e85fb0f84492853512360d6446f807308221d543d1859b0b8a0cb432e41c7998a0bf427081c7118624dc11c82fd09c2071c448888907c222d446288bf0a6a06fc1ac8c7707fa1e4c1a087a31bca192c2cd44e189ee0c3c37b41c7838e31d2156c34d1595071e49b8cf5019e0bf46c2823907c21b1c645865f0c9e191427083051e4e0c6413085ff0c1209d447a807315ba25fc30a875d05121c2438187a50e1e28ac1568a55038e162247ac65f145225cc47e8535037e185438487030cea1e5c23487b1144a0d5c2608a148c9f33d464586c707c2033c0b388f513aa06fc26f86390c8e0ff400e834d01ee13ac67482f50c9e338a645c6c707c2322c67a48f580e62b744cb46c784720bf467a80cf11d61b1c32284e11e4e09842ff88f51217197c47948f592160d64517875d859e18c2363c23919ea23ac06781670d8e23d41ac875c945f28bc144475d89be18e432383fd003a0d341a080f709d6346417a864f1a0d1b1e11c88f889a3033c20887570eba1db4363848f09a2119c09f84ea991727640398a0b15bb06fc1ac8adc945f2bfc3854a2b8a72171c2cd49759456197c51748fd91fa197c4b98c8b11f523f647e8975191706fc516c263051928a6514865f14590bf66728239861a0a9c64582fd07fa007404182389b630ab44cf8a629b5b1e643cd870d0ee236ae14685f5091d2ba62e28ae895ff1dc42484add98ee2a1c20842fd854e0c3456e82fd19892b761538c8b061a18e432382fd09c224dc63a81f107c233d44cb83270f4e1db46d688bd07c207c44cb83270f4e1db438380cf15fe187c56e863095ff033c1f081f1132e0c9c3d3870715fe3be46d5896495ff08241948afe9b5f0d3c2a84dad8cbe23144ec80cf06b212426d5ca63059e097c0f44937926e158a55ac34107f9137e242816309d50bf631c861d15d6191c32b82fd09be2ad26d2c32b1b3f18a432d4d9784be17b26c2c34707f9322e27b8c8a9aff17742f342a7854e0c34284841f04712016402865a9aa727f477b89f28473097c11c47fd8cbe1ff2284c6390a11163630f858c9a8f03740124c918a22135a1e9c02501de0f4a5b5cb6b117d28d62858a348ae713e41bc85728b3f02dc07742a7854e167c6a38d388b3f34e42cf8c911989167e0f88d53192231d41f08d7f1a0211a46c28a05117a27d42cf8f3e9b0b197c46289fd019e34ba6bfc4c31aee28144fa8bfd08d612342cfc76f0ed21e943be859f0c96135a6bbc65f1ae723146b7c19b10c53566196865a9aa7324467a4d4b8042007407a4d4780fe0c5427e8153030d06c60d889aa9a831dc43cc4d3f869e0d042b34d39842e008c2004d2f9dee3d2436d4d278c3e160a691c0cf019a2092648c401069a0d3c6484d1b88d60bc47a4848a947f144451f4cc7819e033440a4c918c3a18e430682fd0cb5139e0558560854f0a9c0aa84f509cd265e505865f13fd1eb64cb865f131d11b623681b10d45139e78284ea854f13d427384eb0bfa324415383e10f5a33164ef8b3f8cbe279a3d6c1f10cb6195c18c85c513ca24742cf87ad0e4626ac4c442a789ce324427a84eb0c0e17f407c82a7198e13d431b8b3f0c8e089c6624b3f8c6e13d45a183f50c8e089c1158b3f08c60e9c81d85e89a0327cc67dc65f13d533d65b08922998f324466383e109ea03e427585fd03e2196c32b83190b8a167c3d387ad0eda1c8c4d5898b1152033c36d4cc787c213d427585fd1922331a66cc3571e61331e32d86570b8a07c42cf87ad0e460c640f8891705da099c197890c854f139c64884f509d603e41538c74998b17b420a856698eb31d450142a79252181c2fe846703e2196c32b83190bb2158c4ca89f11412283413286170a660a9a59fc43b10162cfc1c24c9189ea322e31b8508990b0dc421d4c758cbe) (ReplayFast.packedGroup 6 0xbfe71482950cba138448282ff11f5138614a8c8b121619744ef8e290f260bfc270897685ff0c3c32e829512ea0bfc4ef44e1946613844a14793944a25cc27089328cbb322c6d544e1837e098c29a84690c3617dc38684e0891735043d842958cbe122c27d8793126a08544fe89d918ea0f9c14a84bd0cbe23e449581bf18ea14d46808d530f0219744e8cb3512d90a564fe84bd052924d6187832d12e9233e30d846f150d15764e8896311e227ec49089c1037e14d413183550aba1e6c386828709920b4442c48c98a461f6a3c9c48b09f60c3c31c8ace8917197c7148e331c6e38ec46789fd13b224ac63a88f909160d641f38535037e272c2ae84c111921e4a467cb0b1c7638dc7198e290cbe0c3c68389fd1256218c49a89a9119d341e71d8e371c66242c683896b10c224a44d489fa9a0f242c71d8e371c6638a46b784c11a7e341c6f9848b10a226a44ad4d3f92c6216449082d11a7d35be7198e291c6e38ec4858dd1061e25d47a582cf1ade0bfe19382ff1c5935be6b7891a9ba327444b188f110b224841ac8dd09c7738dc714865f061e09bc68d89349c6f38a410a4e339c5233144f289cd11da242c4af8e33123a06fc1318e3713ba13841f387090e061e5c3be87b11dee0d544ed84c1137938de7198cc51b570c3c0ad84f71b562502719cd1b198938a6187863905b125d64ba8aea874b38a41d2492f87ce24ba075c4fb01d62832716c30f0c3a372479d832d060917ce29085f29c57098c16880cd051119761318e2908ce1972714c2630c361ea2543cf451ded0b6627e8ace852b0384137830f13b227cc5088863126a0f9c237850301d6354c14a878105b21de479a896c926b27644fe8a11064e279a436c5070a1621b246dc5350b390856543860b0429229e31c88a711b508560ad830f1e4e24d410a46a7837e1a9a70fc01b003e03d233cc46f0a0619e48284e19855a100244ac8950b35380e01184869353098c16889a88dc3163c3704dff87ce103216fc1bf05bd37de4ea89c5091628226fac1bf051537ce4dd885311d625741ab8dd1819a0b446e84ddb93c2376c4fb4de193aa115c4e24ddb89e603ac0ad8a0c9a370b847a5432787ce0d645c68d1b0ede04fc3d283271e4d25064a085230bc137460df8b5a91fb11bc47e4dc98c72236c793801f1b9123f628188fd20a137361f583ae9b93008c24388d486cb0d942b4467b84c611ac33d4dc388ca17b26dec1851b5b061c02180f49b5741247a54c8b861e09bc6454da5819a2d6a6b7c85312ba098c4d44d3f92c6248442c8a2904c6348e0668a2e9a330b942664d079232122c48d4ce98c2e33962348a74928b0c3c0a98944842b13dc10a84ec99c717142808374817f02fc08947dd8fba3bda648c5b90ac5322e1708292985318c431084cc9283056c27b830f12812bfe280831915d50626022818895d311bc2818f3495bf0b943184add8bfe18c2208c0cd08212b2e1a885689283182c24288db00362502543c30f02b624d42f049458b72251252ec5b91691295e2dc8568891711ac1a9845707ce122c52ac40d147b1d643b744d988d6136251ac01b00460e02515c04103d528a64e0835313a125164a28562942b147c2f949458c12151446d494181ea2832180c9a7060124ee49d89450a06250249dc50b0a0e24ea506c30f0309275e4d3830292170c3c0a9890a934f09ec13e802492ff100421c494b929625924bac1911269252e168885a929318e413d85450c1924fe1d38588926b065c79e492f88de3242485c27506560c0a1a7c34f0acd23fe31c802504f630a247ec7810ef23cd23eec7790f010f4e2de8508838f071c3ee83d307fd13462838a3487a716ec27c84d10802008c010801d069a13241e948f59456280246dc2111e4d233e13a896c91931df46a947958a2228f232ec7070f2a0a3432e855c917f15142b147dd838e11dc279816109d519761a880c5093d071e0e3865d1989193e2dc85e68c9711bc47f41c78cba071a11cc5b9126d072602681c8838f071c11c85bb07fd14a67b887b0854f03342464239854e08e440b84d18c722b7a153cc75038e0a9c69f8400854f08e41538cf5019e0f84268865f132e23cc0df864b051a193c131862312c9134611c82a719ea071c2688463132e23e40df88bf06ae272a268c1670802008400e80f7019e265c47c81bf19d2339c2948a04854f071c15383fe84730ffc0e3c1c70c8216ec268823919891b6e2518c4c847308e40e386410db5134631c861d15d6195c1fe85a3069a13ac17f860c864f07c41934239838e16ec2de83e104721f7446185bb0c8224a446488cf09a225d2467c5b914ba197c52b48c98b7a23da3eec1c70b7a16ec11c83e119ea1f7446788f5037e0d6463b88bf0f321e6c3ad87710e1a10346d588c90cbe22f2464cd2311b6115c26588c891eb071c2dc899691c71e843a148cf838e233c32f85bb13a5233e2dd89d8917f033c6d687b08fbb071c3ee865f0b7a23ca3eec1c70b7a23e23abc6210eb915662ac8aff0f3108e632082150fb9071e0e384f504721b6e0b0832d09d617f432d42f599020bd432d45cf84c6186433a42f98ad2158c1bd85ce847308e466242df84c60a1a11cc1c704720b7c40b830f09ea056c27586070ace10740c342df8c72071c27a84df04720dbc1fa8cf50c8e033c36d82df08fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176c2c2463b80923c4a16dc63f0c7608d416d4f138096013c5d64f0b8c82190c0c34f058046006c1878300936326c48554f0188ee395a779c375032e3d323a7c33707de1d3c1af4eef807a0212775cf3108d23d0a774c221013a3ca2770c5bf0ad13b7627d849e840317541004c6782de319a631c16f02d2318a73ece7d0ae23812761c24d03a53b0610c82e7041d3afe5078993063a25a275ec5a504213aae04c80569d3f17d42544c6b82d205bc6354cd799ae311a666cccd1875333e0b58cce99ab05ac66a4cd782d6335a666c16b1999319e0b48c669d3b313c0b58cdc8343068436786fe9d3702cc0824e8f91f603ba73bc0b3029534a669483bb1a3d374608e8dd0997f2354107423b8ae208ea1e5c3cb21452e9619d844507392e5601480549643006473b412382462c82593ccbf174a2e52590cb21164e1ec2744c06900ce31922ccc1a904361662332c2470cc925e661f8c3912f230f273bc02107050d0e011802104fe0d0a555caab0205385608b811f1881376611f825a9b731ce43494ca1994215c46ec85571d5132866dc85571c2920466ec8d091cfa3284142812302de204273ac03f01e939ce089801900c539b61a383ae95f715bc57d86e70e5e164a165c2cb073a003c00a87cc9ccf142c6b9c857033622e25c5cd73140919963328b8a9cb723c447588f71caf0fdc164412b8256395605a81129633033458c4e53819e298a728c43d08b51ab61708add0526190c3564e498a8e161228ac51503fd1ab6356863091b71e9446d4e3b89a6360a71bc5750ade3a52570c04915c138ce01580b102d202840a58b2500a9046e2028bcc81ab046c05786ab1ede0352716c44506760e6a6fbc0b1029537d6109820f036a16a26cac3dd08c9364620c8083003a0fea696cd911a5a128c6ca4cbf8242047465f4df38bae17a26f0c5d70b5530b62798c2c936726cc5314303861e0c0a4c1c44d034e260a6edc5a507f9129623484a49ba302840ce901f00a9372623e851f097136ae251800491b7236c0f882348b6f020c11e44718b6e11c2372c1a70dca316a004c43f001135be08b8a24941b14045064d398b4a34e26a9c5c10ad119c62df867094d70274535483f8b6a20fa0acc4f702b135062e088be81fb012c07e4b41809a2d0269fc04b1f4910d60338f7c886710d4320843295f30a7462d49578486210c7d18956930715d44c18af882870f040178054800b047400483bb1e3e294c0098005028521d60338874879304741e44d0d808e3cbc0784d07807e018a247c48f0f391b662dc86d886d7150c1b58566991715a42b1854307012e960908117174931de2dc837d0ad1302603181ec964b3e3c33f4af38afe1832543c19109dd25ce27d8973004929c602380f4947b15146484157804a055c4eb422383ee088a3d8cb21164a2e5a34bc8690b3914760c8819706050b6e34b810105b614720acc1590f610bb60fb82ec901b00d44064a338a563432512c0af02092836223847285b718d410982da93ab008c0c78977936e04024bac4a310e91e4e27b848502b21e4a4b9c0dd02ae28324a2c02b00a924267738b2d1de109ce10785ae81b7036c012427184e209cc012427984ee09e2483c0452089240e48489070a06240a13cc279004917ae2ee85ea92832ed42518c22926b40fc16240d781ae0602499c07f14e121ce43180cd13cd21b643688730a2221ba43bc877122f140c438490b93120c744af490589a62262480c4f702aa13ba464c623119123ee05c80bb0c19233e2db86350c8d232613c82c48f730b6432384f707f51ec624284ea8f53243418e8916860b065c1824799937e256c07f88508f270ff4277477f867e0eaa2cdc5350b351de613186a68cf311ac23489e88917122c5c6464b8e9a1d82193c153064d1576235864a850f1574143465d88f224fa2a4c5491811152e2a581d90b1117ce28889008bdf0d9c24f45d984c618543d445298b7610ea270cad508b1123e0cb8aac88271cc434443a58c3629d2193c30f065a0c0a17fc9a1091d0a5630d82630f7108560668df481d7098c168841081c30a54070894513fd03864a28295061e18e416c80eb128a0a544cb890b12ce038449282630c720c3c16c89d5141218744f6821513ee0f9c2818ef7119e1e0429885390ef2281c2f785d915e5085614a8945132e27b44648945052a03844928639061e0b644cb890b12ce278410a89f7135237dc265885c842b251414a89e101c218e418782d913aa265c0ad84f71282132c0c38de1138a01b41a98f31147a104a070c639061e0a544a282d901c203ae2f984bd098227dc6fb89e081c30a544a280e110ba265c485896713da186c07f8215091203ac6ed813f0cf108564a28295132e242c4b380e110ba27b407f861b061e09bc31c82d90c3a2784234821513ee3724281813f0efd0a5617f85f3191638a414a8a03097a23cc4e9892313be27d40df835918ee13843cc42ff991638a414a82ff042a31d44e989f507ce2cd44fa83a508de27aa17fc29514060bfc71484c51216322c14a83270a51157653387b08a5314d447989d3124627ac4b289c30aba06fc30d846f04c60d54294432791920bfe6458e29052a0c3c17f821518ea33144e989f508d60f9c1d28275064d0e9629a8cf513ea28144f589650a220e9217fc29505fe280a270c7711719) (ReplayFast.packedGroup 6 0x165c38a87b10aaa396c0df89208aab11ac26b87810eda2e341ab855512b6176448c47b192ce27dc3d889248b1b17542a3858c8e530e8c31882e505c20b3c78b872904be326c10ac22b0cbe08523d8c9a910b90856479885b124608544ff47298d2a07aa38ac65f10b6248c45e89c301922d6c1a88357115e27fa34ac3a30c6216c434a869d83be17a234ac631050a18d42ea8695095a346234ac1af0a272cd40ee4291966a0e8c318813905220a14079830f0c6a144c0238a71068623ec2a083848a2716c445783a30c6204e4142829101e60c3c18a80c5059e3c5c115828b066227fc4ef8923140a2594479898f06ae06fc18e8dd6851733144cb8cf50cbe0a2c0df88f8874709ac06a428581aa3c5c25e852708ca0644780426b8bfa3c7423281911cad035606a826a8247048c3d8426b9e2e08ae4e5865f138503562d885ed1e2e08ac06a8041050a018a06ac5b10bce175446e80d504563c5c31a826b0a260ef41dc81970322302c5df83a30d2a132424c849d092a149c32384ef173a133c2d2811702d22aa45f5839305d22084187884e8d2b16c42f385d511ba03540cb826b0a260ef41dc8c0b045633845ee857105522cd44b443a3894212f46708bdd0ae209341548ad70d621acc7b48745158607545f580150b4a0e8c2228c2684d706542d885e70baa237406a826b077a0ee45d8426b832a16c42f385d511ba035413583bb1769144e2d885e70baa237406a826b0776144c0cb8c0e8a2716c42f385d511ba035413583bb0bda144c154829f17c2077c60045138b62179c2ea88dd01aa09ac1dd80a9087e144c3188c010c46047c0c88bc100ce02cc69f8249049a2fb477c8be08a2716c42f385ed0baa237406a826b077602a421f81df17c206445e0824d00ce1efc1c987c884d716c461880a104d6065c0ca81911d8a35e46d9811d0a2637e401689ae8a2717b415481df1c5d09ae1158f170c6217f43108ea3032e06540c88ec51af236cc135829f0166222c0b382b91cae149a115c5b10bce175446e80d5045622b41a28ed7076e30c21a2c3bb0766306a115c5b10bda179c2ea88dd01aa3c5c0f2834500c6065c139813104be0644799808504550d1601e8197032a0644115c22b04d60ecc6b28e8d1d6232bc38a8da284d736cc7628ea31af21c5465e422b876a0ee47458ead1ac6368438a8cac81ab16c42f385d50bda08ac77280d518462d7c0528345022a13246708e27032a065c6b68eb9049a09ac34a8e94868b08ac77280d5184602942d885ed032a065c6b68eb9023a144c1a24695814a3ae408e851383be1a521a2c11d1d7218c474a8623053e211206ac22b0b6217b478b80d515ee32d40f281971d2a065475c81911ada1c546d440d599360354768828584e6064434e40d5822a37bc01d8131027604dc6b686311d2a347c0cb85ff0c460a1475c829701aa0a7c1ab8914845716c42f68f170456065c0ca81910a2609cc34e8f33068a097c777469d9936079431885fd0992395c1bf43458e5204ec34e83bf1d0e0d14754469d8d3a3ad2289c06303ca00fc02086310bfe0a5c57b85130e53369c1df8d9c8a2706044088513077e1a766b48cb30e2a3a42289ce87068b32a438a8d5e84e7130c293422b8b62179c2ea8f170456307c1df8c1304e602a42938197032a064425084bd180e2eb45dd8ce101662f641a282a9087a2b5c60e86ab0b4a2bd47c78be7170e05ac34e42738b62179c2ea84cf04e62f646708bcb091212745cc8195032200dc5d68bbb0166045c0b484dd96d2052a139c5b11e2e179c2ea8c1f04e606442cb8bbb09ba0fdc2d185a517ce06ac394849d1732065c05881690a26301a394c56306fd1376277899b0bfa125420dcadf099909ce054849904e6338460e8bd9087a0d1427a8c9b06fd0d162938197032a06442508c07175a1efc5dd422b8b62179c2ea863516be0f14050822b0c8e12646708ccb1c4509ce20d84dd15dd08ae2d885e7078a2d7c78b85970c8a08ac24484bd093a12542938d1d032a065c0c88121005635a475a84ef1b4e02bc2d281691c9a034c39486a0845719142d88c9b06fe100c6f58ac9070a0d141a0843700462b9411582729593028402380451a3a32cc0908b570f6509ce1bf85b1070a0d141a08437159209ca670cc9b166a077466bc01b00460e12665c195032e35a464b8eb4998330bc1de8ee2948314e4520489587ce225426b42fd8b760bf2612c21f043a33825f2c5c31e052f1e1708a76970717fc3048582970300a42ca8eab0e5e1a1a5bfc11d1a992d161de8b5e94c32984665414182823d9a56dc5711849226609d80628f7b2d1466b474197021d045bf821b17051d0610e821f178d08de2ff8cc083fb30e42ab8c4481fb12741c24071898a0e1a037c0b30676111425184d3046e1ef444c873d0e823e3c3a68f1f15b6052c1f6810503f607f4037807101f92e065c08bc504422f9279ac47d09e10be62df82f886df16fc1b74f298046008413f4b678b7a191a338c4f906ee2d9c3384a6f8a3e29ba424c2291fbd20e629581a2902720e442480cf10253c6e33e8f9b14492b1e12081ce90ef2b1c02c4143814a050a436c86d10ee21ea78bc5d71de53c5618a823089c712c439f434d869a138c2004f13832213a2541c5c515051c0600d87008c7f17042b146258c4e149432d45db8c4a)) (q (ReplayFast.packedGroup 6 0x3c61c901118a2071461e81ad1dfa311c02781d718861b7410c82110b4a312403584451229075e0c9818f032e30d43968b7118990506007867d0df2028c5bd81e1187e30e40a08ef9187a071611f821b04a905060f08c3f014e4044628856b03b216042bf8c470fee09746ec8c43043230f40c9818f032e08442d38c35186e31342cb8c4909462412051c0a3187e077c61c8c41021b00b45b740a381462642007c10d16f6076c14d8c39005a313c0a0867d1f3606e4007414180a6016405283c3077a312c6228f11188d003e621810d1872050461f8c4f063e31340ef8c4116f600b40ed8a7f1f16028412c8b6f186a1a0c15e82c102221b3c6e68839188e312c225800f037b178c6284141821a2dec016829b0146014c33e87251f3606e40a08c428373064c0c783e318690506051824313620c8410c821b037904360ed829b03c607840868c41186a050403081b90d6222140848c370942063c1d68c430dfe311a0dcc25b18a230fc0538c3903b6075c14d82c71f4606e462181f1040e19cc0decc3d05ce3bfa0dccc3f065e0ca42ee859704ba25e410c820e828331040a084a105aa04220a0cc41028230dc0c88c4d10ae128c62383d50759050616a8884821b078c34c81db0536078461f80a7187229fc0c9818d057a0b04088810d188630dc0c087d11076215c40a8dcd0fa6217c1218c4707320e5c7d581c5037206f40a045938322196a18fc195032e096461a429f85e6313c18f8c3b053e143608e8c34853f093c050829f05450c7e024805104b6164c61a818d186e019c05081250f22310437c897485e7113422784430892311c6268c4b18920f44271429f87620ef41e18c470e56311212dc25b031e065c61b8c4d0a1a019c08e831f16f5096e62182510bb207840f18c3f18823854053829f04b61bf437c8fad0e4a22141928c370ca20bca2eccb7b023a0964627450d831e065c61b8c4d00ce143418fc44f03c230fc12280a7063e2b4a286c197189a113c0c78c3700ce2dec050896707d3164c627425984b2310c4cd83e918a22dec0508c39005a26bc0298c370cfa19fc0c88f9b0e6a31342ec81030942128c0098c470b020eb415f8e6d07a23114624811b18950f8e2868c3684b30fa46288b7b0142310c61f824304b20a6c1f1425996f6310c12180a1187200b44d88219043630f40d68efd1df20844623856b0b4a096462443e996f6028462183e9187e1fdc37e901d132342ac61c43e996f602844c88c370322164c62183e913370a7c4cd43e99886313432883e89337077c62043e981420fa419249919886164c5bd8c39005a26bc029829f0d0a31047d1897583be096c61f496792ea259c623459396f6022c1258251187a310c0d68193031e065c61a8c370e5a313408e8c39005a014c4d7867d0d0a0a6c7cd87a103ba294c5b8856b0942311c15f8c4503fa0f0c2c9496780ce21d458384a1005e0afc62249318092093c2b787cd0f22001c5b146db814a2b82335c6db0b0219aa36dc4a100460ebc335c6db188d003e1de856d04a21bc4007866a907302940928838909f10f419b83ee8e37311419a884e8e2f22340d3811f03a21b8c78f86db02111bfe08f829f0dfe0b56358871b05a91bfe084810309461cb4179c191189907c60538243053e047c10c82330dba07c437e86f90dfe3eb438b87250d9e2214169832105e606720eac40308c9042e19b811a801b012c154800d1fae405c811801103a90036005800d02151cee220873a922b090c3c848e780d209247eb48e3989223861e8873e91a30ee46274897826230d2446c571189d222e01688728db7065c36d488780220732439c0a500ad213e2b68c4503fa0ed437888e30b2520fe09886ae904f022c22d482180d22d5229bc41515690a8e2b785370006003415146d1896a3c1a331c6630da1144e2dd8aa4869716042898821075e39b41a548218982144c2c086d707520d2e011834b03ba2ae419785dc9023319c536480f92ce0c744c847bf91ca239c18e88f88f63259418e898e8a2716042898e6d09821b5a3a3c747043e086c62c474798aa087469a45af8b5e1d1c44680cd110d1d1e06380c911c116be417880f019e209a282c4f70a09144e2d78581075e008c2894729824a2d1a38ac78d1a2d1c163828d210812312a382c40b080a31222d7c5810b5e16c434ac6250bb917d60528a8f0aa916be2c086250bba16bc1a584c10751176608e81088b530cd4378458d808603da2aac4051ca114de1278a9087933c7c57886cf020a14dc0a543a3831e030a148cad508b50a2e30f85d51c910a16009839a84d7208446880cd112d085606a8f170c6a16c4145864704d60f241d18555047a326c14282910c620b3c1708215171515562148464879318d42d880d50516191c2f18465082e16a42d686090a9e147412f820e874709cc27a8464850b3c5c1428cc485230b64232428b850a3c5c6628c9b0d2a0e8c06a82850c620b9426684b10b1a12cc1708291059e114478b8555132e0a2c4398cf4851717643a3828b10f6296c510858f06ae0f24664428b84562e2c18a828a8bb31c1438e848d092217d41ab8289126115561d180d5050a18c417284cd095a0b8459a8291059e191428085b10e521abc6ca81e515ee22bc20185e9107e10e41f081910b4a060411985548afb11ac2be84d68aab) (ReplayFast.packedGroup 6 0x1b3c0068c35032a313429581a3022a0f5425a83a7003a018a006c00f1876023462580a90016093444e400b811a312c0548109188e003c61d806b00ce023c6248c37068e06340c78c351886003425083d5074d000e0468c4b0152003c61d812f00ce000c0058c37031a063c61a8c43023a322404b412f811a312c054810f001e30ec0e98a91189a093462181f1212a1a1c3b387c0821f15ac0848c47025e2dec1ea810e828304246238347001e30ec1268247188630f40c7819717e5046e0468c4b18921c1419b84590ec61cdc08d8c38821f0424623808d1896003c61d83a9075a1b5c00e833f06921284624843300c601ac3c68115021e30d45a08c43031e065c61b84f1189a134c509412f8ad6042462381b902820ea436b833f18923114035812e8373003c61d824d0396310c0f881db037105062b58109188e003c61d83cd189e31140ec802f18a22b84034806b00ce30f46248c371cda16940c78694825f00bc5704109811a312c0848c350152063461b8067001e30ec0268193188609340ca8c4d025e2dec1dd873a825f003c61d804d011a312c0848c35015210fc0c68c3700ce064c621824d1fae408c7e98141026204bc031829b008239cc62284a1037b0ecc56c4141811a312c21f8109186a063461b8067001e30ec02680a90326310c1268fd71fa60502084c08d189610fc0078c3b009a02a408484a3189a065c0c88c43186e093415480671fae408c097414187620f6c6278a7b188904be0078141187504260468c4b015210fc0078c3b009a0424621818f186e019c09781bd1fae3f4c46883a0837b003c61d8241187e0424621808d189610fc054800516f6003c61d81e5187231041508716825f003c4468c3a82130234625843f0152003c61d824d111a0032046c109038a30fc0468b7b001e30ec0f28c4118722be40d38c43032630d415081cd049e06f2084c1c5187e02345bd800f187629fc3718f1f0e3241fc0eb81fd186a07946208e15025e2af41508c4d186e040c084818f015a12842518c430586311c1268321075a3c1c19282d305ce008c1a48651050209fc1b68c5083fb003c61d8193188609340c68c37011a2dec0e28c3f03ae30e40d386e320fe1b7c36a8c4f03ca04c462086af00c60a7410281fd0036009c1908c3d1d82070a101c1e51881075e04683dd16f507160468b7b07ba02345bd80a7001e30ec1208c4f009a30e40eb81a704061abc03181fd14ae00743ff82070dfa1be48118791039e07142b58f0d188d081e053800f0d7a30ea101c00f011a2dec129813b03d104be0cb812f1885075e129808d16f6003c0f48203189e07f40eb420382761aba0ebc00f187630e40d3825303d202345bd8241189e31141da8c470276018c00e8f0d0ad6073c373872f0b21050662d8c38811b313c050808d001e30ec0a08c470ae20ef4165824d188607c40eb81db9eea42520a0c00f1876023453f8141189201ac1e881db03e2310c3e39023040630d425a83a7024a00842298c408407093415487c9039a15ac00889ad075907c60c9850c83b70504624806b001e30ec0e98c4d011a24c46288991001e30ec026867d0fce09042f18c3e82830f440a041d9849e0a8a0a0c347001e30ec0e98a7f0dae1cfc791856b0146311401783c300ae19f47c68b53187a050479587fb08fa05845a541418a8e16942c2408d811a074c6268447189205041d883c303b105061798c51011a074c626844b188e050433e84471892015c01783d103b3028c62241d3801e30ec0ca8197186a325c62141c5812a003c61d85710896074c6268195032e30d41548c4282833e340838f9b012a003c61d81410ad62d4c0e781d3187a069400881c5186a0aa46218197189a294c22384a111c507160c68195186e31342238c49068e169410b840105ce1daa0a0cf9b011a003c61d81c5188605046268195192e30d20e2c193031e065c61a872d189a294c22384a11cda31220a0c44718920f4436b400f801e05045bd81e303c2385461f8c35014e064c0c68195188630dc6268067038a312c220852b0fe2255a0e2c00f02822dec0f18e15186a313c08a86af07ba018c00e81c518a21c6c3688c46838b05045bd800f03c6385461a818d186e019c0ca8c4d03c2064c6218c3f014e0764623804f0896255a0a0c00f023a0a7c09280a1186a31446208193031a06540ef8c43186e31346278c39187e090c033802d0282071462581d9188e0ef42258ae083b316041e8866e838b01241e2844117790506007811d186a04946208c39005a077c61f81931886090c6278195189a02842958c4b0fee012437e86f9203a1f9c1018057189231141d880a3882a1192007c141187e07840ef8c4f16f6003c620831f0092028c6268683203a1b3c0508259107230d4625818d186e019c2f18c5107d2113c7eb4141814e05040e28c4103c62dec6278c390092028c18f8685189a3e8c0078c4304861f9c62486730dba404461e821918a206b475e400f82823e6c0078193031e075c61a872d188e096c0828c510cd61d7a0e2c1411f36071437e901d01462dec0ed81d9188d076e0eb8c43025e076c626412f832a064461a872d025d076e027844b12ae1f4c37f889683b305043a5800f03b215ac2c08c5104b630d40c9819518863134328844f048a17420ecc1dd004625420e2c1411f36))) (q (q (ReplayFast.packedGroup 6 0x21da26cc06900ca321a103c437175e10c20f8c643040d03e63f380f9062a0c340f8898f13ea22f431084bd13be033c129c8210c6107c607c83150fce07c426c88bb13f212f44ee825313ee156426089c08ab314cc067858f06ae1562129c4d901f20c3418a84bd13ba18844c688bb0fce354c1a88631059e094a26cc4d9062a12f444684c30336215226cc7e7062a0c3426c88a90eae162c2618cc689b3033c7a887690efa1364261884d13522cd44a744d9828a14b426c462b8c3229d214fc6450c860a7a0f8c8990fce225c0f8862b019e031c25e84c310a918ae315889b097a18c441089de9137130c44d858b033612f442a489b8c561d7244cc30d091e1eb23f3c8970622248c261819b107507c626088970c5603e425e8631059e0c44186898d124227040f887e713b9225e07c831511760c4418a8b350986226c44888151352223625e88b683e307c44fb46d594d63ecc7f041c18daa0702445c16f02d231ca443c25f14ae350464d83890ff21942439c01d12fd213e010801d01ed210645488c5063a226a41cc3b100ad2086167858b961a3d4226dc0a10b1503e6322862101f2147c26d8c80901f197c4ec40f98c420c54188830d0c86130425e8631059e03e46628cf50456203c40b82530f59203e1a88357152a265a07cc4c10c42191407c8521154d201e43187ff8cbe216a3f3c35704a5092612682491bf91b6e36d8a02851b268414647cd954e03e6259818d01f11f264078a0a8f73175c53746058bfe18143058b4a868b0ee41a242db8c720b6a3cec44516751e36202884e8f0b0f1444541bd887e06f20e9c13703a517be27c85ee8bb7151c2ed476b81322e523a5c0291d551d1e0b48df68e7716c46f0451b89e6146a397c3dd05e508062d882008e5b01947444157861e055a38fcb370f711c6e0258ba68393045c0e44719867e0d2424f4717942e287c2858a1c8dff2d7451246ef95ee12fc361464b888e101429587d90c961f0a04bcfad2046221c04b46e7861e0c5410746e5813a22c22d4c3b50b511b7607480dd0a911b6e430819b11851b462de8f148d7b188428f8aeb03262a9a2b9c5bf06ee0dac2b286070a8a3b742b98d468d630c545b3469984ce26d2339c67319b11a562e185088ce71c7c3b741a1814e0682248c0cf0921035606a8d7e8cd72dfc5fb46658a421412328c23d04660c3410b4513893a144a07ec04701f91436286874718ad0fae79483ea8bf303fc15845f59a7a04745ea41ab835619922d9c5b3115d178621f845a806b00d41ae8db900ed176610286071cad17461e78ab8834306843fb4005887e00122e6c1211c65169e06380cd116d166612d85511e72006c07745918a66185c2fb45818b7e22ba2bfcf1302c915ee60b84071829145e53e8d608a27011c6a583848a1b01b43a38d330442350a22ac3eb074d114e00d801f01e10be600f8023146a0be41c2426b84d6114c06480cf1081114e43580c71271113e0678b5a87d3011456043e3863a272a1d0c0a705d216621cbc55700b22cbc1b0436d849a1b6a1b2c4470f090c860218082863f0fac1d542e38a0611bc3ee82e285e704dc68342d78b7a144a16ac527032e1e72169c53b0ac90b2e27c8ace858f175c32c42c18c6a2b3215ec8bf06c90a8e1bc8b8e85430c540c2429f887610dc1a0840084b7008400e80ee83a3074464c8c7d0436323a12cca370a16292212ac2471041094e067824f961a1242118c30f0a3a1782103c25f0bd108161fb8ae484070c3c31c823083fb170c49941f18b822d220edc84510c60c7442641d9815e0aa437241d785520b5c7bc8ec283a700fc2fc41d183a238e410f8dce83a3088410e8dc6839b063c0c041cb8832201a0e2c0a90b9906e60508daa834710742f8412f805e04ba0a0c3bb10e504be1e085f482370efc2aa410f887e0ecc53c41098b4a085a047c6832129023620083fd09ea13aa007c21715fa0842006c57b15e5002e57e8abf0611000e0078c3b011a312c0548003001a31340ca8197032230d46218c370e5a09341548067001634fc22a8aaa80170034626800b16f6000c1d88109188e0454031801d156500360058b7b00060ec40468c4b001a04540318041188a0efc627400d811a312c29584410152003c61d804d001a30d40c9818d188630dc12680671f0900360468c4b0882002c5bd8003076202a40848c47001e30ec047818f18860934154800d0ad60eb436b84a1189201ac377408f80162dec0078c3b011e090461f8203001e30ec00183b11872069c61b808d189614ac2208109188e0a8455e86b10d663da43c781d10ad60eb436b84a11892134c28b408f986e019c396808d189611040058b7b00060ec40548109188e003c61d88751a7e128415083a71882007444c400b8006023462583c5189d000e0468c4b0152000c2208c4d0016074c5bd400b811a312c001843d189211046268109188e0f542714003811a312c054810f00062dec0478c43032630d40978197189a14ac0c7872d001e30ec005813b18820a84555400b80062dec0848c4707aa0234625808f1886065c626852b0152043c005800f1876018c61c801d0082069c1d38c450f9a093c6288c4f0282046a097c00b011a312c054800f187638540f28c39160230fa047c08d189602a4087800316f6002c0848c47001e30ec026824d03fe) (ReplayFast.packedGroup 6 0x49619882cd10a2047e3358125023e2ea2548cebf0b1e1f22528c1dd03d929366ae811f1d0929168278a4c91d323a4600811d1aad096612c8a510a06291252dc25914b520ce419865f106d289e2818a26951f0fbc02d4a7f893a343253ec4d3185529ee090811d19910e8e0c983a28e2b31ac66a80028e0b1c1438a8d1494f300841c24a7589f613f41bf4a6f822e2ed22d5c5ab17a929b627c843894d729ac2b785711d2d29ae704856d1c25266e4cd8bd90ada2f8a2d5ce09077638321e7c3cf0b5528860238384882f105c232499b8ade2b6a474c11f133522b6010801d01e11c5e72c82471c5d139e474871709ce28821a2c8ad06890db60d3836d158d29561f38a54929b3a5c70985711d4d03f602380fd004203c244ec355129907ce31b8b10838707cc0e146798cf22272532c0f90c8d29860cd88f28b4f331c2d38854912703a406e853a892327341f389dc85df0bbc248889294b307746044a4986ee3b82194cb6b13fd0a9e19482a685ef18e417b400581420012468c2d114c90da62a183688bdf019c468444388f217ba1b6c2411dd10766016836c809b01340ec4397805a0e5a1e4c0b307910916122844280df01ac03748f58cbe23d211dc3bd04750be600d82f8922b029c48a471f936e1c7a523c19b12c928fe76c8ee7076e30ca51bceb9181e0edc7584699863a1a6251ac0ff1d3e26d244ec89d13b51ce607184fb05410d8600b873906c10b0631c82c09147077400d88a28e4f097c3934199866206623cac5bd1b2d134626887949447181c30485fb0186287e0ca81930cb528760b084ee8b6f006c2db4a1b861a008400c815d13ad121613e832d02ba0c220afc4850a46057c2784a198f7a15c450bcc6319990a66196862484b309642838a3e81b7036c14c4a158cbe218a423cab1108d284e1ac89d880f70c542e0807a939716f44e548878b7a221a506c0cf145d01ee4a3823d00f6322a4e5c25f1b85170e2e18a96915b2d144568c13077e307a2c3c5e70796161a4e4c89902be0b224e3c8fb01e125fe7ad897e938b0ef41dc8b9c93870df429d49b1804a14ec1b4c3690ac926be2818a5a912b14e444a49ad9e7223ea4ccc3af07bd1e563ca8a468b331664747466588fa19923c9c3d7093d16b66fa85ac82ab352c07984f70f2605546d64985831a3cd221bc3511e6110c66aa811d17fd0fa621883e9086d256e05b80f0923311ac17f871291d31c5c283851114311a7e18a807f09fa061a166c2cd12b50f8e0168b64859b0f8c4c242a784ea06540c8800b059905163198145054e0b0434f48b1964222c2153c999028a27144ce8b351a3612f44c28f4b059e123c4df89c11232271c4ad88e908de099415382de933326640a2499d8a462bac0c78c2c933318cc368869e8a9b22cc2a689c285831b4427d82c08c4f189c28f865a85830c3c160496f81860a8c012457b8af62d44202840b171122960c78624907b0d0c1c147b98082018a3d1cf2908a9124617787a2828b26f40a289c51a36246424889bb1c521a7e45989c3161615360cd885089230d642a688b309221dcc3868b3512b63d2c1678e528a9b0a3478b869e88e3082c2a643078bae11c410586090bf60c1c0c886568e43175c2f3469f942a272426b89c085df033c064883c828b051430e82ef09ea0a3423e851f0f722bac0c784f11b0a16460c984b885df0514177828c8af311a430b853314e90bbe28f8aad0e410a3658584cc84cf110422c4145937a2cd41338d1b130a123c4e0846b138a24644e3895b1166033c13285330c3205142bc82ef15fe2aba133c2670b7618cc5898be5130a27144e0891911d206fc5858265051a2142153c70d0b210a3623580cd051a0a9a315c25f128d099e4dd89bd138a3c5c34f89c106b2135c133848f1445099e2358267166a25ba133c53304ce18aa34fc99909ae26722a6c69f0a9a1cea2c0c1970cad135e1f3835908d62e343b787690f4a1df42cd8ce309ad051e0a38f668a83007c701437b9db23b4c2698da2840b0dec2fe820486f7058472b42058a822294102858085ef0c3c5884205840a0dec10682f7113526861e7860c914b13d4452494d86b226f22a6c54d07f51f362d88df28e43189c3e640e7805e028439040338066087c0d48075129a1f1206dc0e701b515ee2bd8b84933704945da4991866a0d72160c2c101c119ce1ab85330ce525e62998ce48d3713cc34d4975887e0e6a4b3c4cf07f5255e7648e1d0ae23aea4a8c3150469251e18a807f0b8608f2394c72917f1250e394811f175524f61068f268313011c0c44345868a30c45b98ee4868b2a6c1a28c229277099c1328912927306540c98aea89572bfc25541b9941a30ac7768edf037235d221dcb9b09fa190c21d493192622982499c16b02d2000a498c16f02d2318243bc93b10ee250a482c1311ce5238e6598edb08123b32468c06500d631ba458cefb093d22be39e873506c11136027844d1fa91c9e2de85e885570aac17487271f1e053244ec46f13b9226e31b860d1133121424180248a2f29f428b8c5d081635c244bc3930f7904e609c849d01e522363a38b2500a5046e02b874b0056000a055c0ab023521de4a3851112791e563ca8a5889cf141c2818a1a8887110c2734821984a000a3f3c3311d01162e7908e9a80a700ac050812100a515661db8ad9005e)) (q (ReplayFast.packedGroup 6 0x6346c1816b158e382c73685851b6e04240198dfc84f302d45608e07005201441d88a85096a1cfc1d3818d1c16096c6c18167158d09c60888c7f00a22b540908ced0bea02d405081150326063472a86e91b06128470489c902d609bc5428047093a037c07a426f9b06381470781e71c0e011c24e80f504de09c46db8333068200cc1cd8e0b1bfa1cf426986050e9a165c1f941e7866a0e6c3a286870e95044630485ff00a22b540908ced0bea02d40508049022a2c0c0218193031a360c0888e550dd2079c25e89c683cf272470484a100ce38140218b0302ce05fc0be80110366009419981e707363f4c7eb824304a238041528e1283cf0ec42d590a11509004670480671bfa092415b88e71086004c0088fd320da1f141cd82190b56241c5424111831a360c03381931c0a010c70780b5053609d413b826d04f2044407780f50666059c466849d03ce37f412482e9029a268c2698e0b068e38244e48a850ced053617480670a1e0ba4033814d05562bc428a41e7841e08a40f344e18816138440646d38da6067a583c5cd1b052bf62588afd1c112c0621e8e0a95ff10fc205845a95fb128425980051a792bce2aa8e0a95cb0ee47084add826234f256dc3bd1c212b5e1e18e1095ab06542fa40db81b632422dac5b501c1035e06b84cc85eb257428f82f495a71a4442f41b7836e2262566c4cb10c12b2627283fa958f0cdc2048365082601da561c6070c12030a560c49d14e12af614d80ff07620eb408a8d6d025639cc68f812118451af627a86bc87130e241eb8a5692a316f44a84ab985f207722a0c5230a8120862328344824b0494140c8210501260e050905f213915b61c5856d03c229ac6ea8e1113063a9a2b6cc030ada300234bc4cf0a4d06c60d887128b4707dc34b87128403151c100873f1a4d0d3e2dc834f1922168c2f34ab3934e0c221a7c4650b720d3c1eb85b2869f0ff429b834e95630f5c23240d58b720352553c11d02852a46027806b088a3f5a522c18b030e02dc73a46919182066c50045eb8d2217aa521c0e10425217636e8edc89a329142688a42882324944f689e10822217253dc65f04c6259253cca0114df197c5074101866204023c4c1bf0f111e8e3d183a68f8710f420287c28bc30ecc2f042859f363e2c251844b050a2dc2522c4d11489299e6b9886e94bf352408e8bee94b30f141dc8c06948f163c0e84a37803229e251ac5e31de5261e2fe8986939338242258e0e930316942ee49339266260466d49c3999e000a4d8c5b9117e1b644d84909954e242249ac21f1c691ec64e187b090ef14040ac88768c5b18b449a4821800620841108cf092870b3c4a1471984b61c624d0c25b0885062627d80e903123b724c3c60b126908261048f048e3718cc5f246f780820e1231ac4fd00fa32122dac5b509fa18d437b4575866e1c6a106c20d02ad0c0e181827d1b790c0675c85751c350836106830092df0644164495d81f20c5a485c32b0c520b1a469c0df1256123c49348cd89ee2ac2465c0191391025e1548096828f019c0a3489b8c3628d2449c44312dd039e02480e6840b18d4102404d806e013204bc24d012d0e5e1e18396905b0f9c494455f94ce157a156cf2905591ec630388931db91dee06782ff1ca51b5e52d82cd07263afa189c6450479036e18986090a86151406d46ad8c6a2682339c34507be0512335c541035d174629d889a830713d43198ace81cb13d40c140d981b2039401245818c3616022e3c633169516462c888cb08de23322c8c46b08d2234a2c0c77b15d115ee69d811d17a5037e59a8d1b01bd145e3dc81ea894f006c0404453855a0fea1e7c5250b221892188cb17163d0b862918504852f160432c429387ae35fa08cc11900050a064108cde838304dc0f641ab8f6228120cccd291741037e17080de82531c142bd81190a2d049628681190e8103b653d8a6f1741037e07684cb01bd03b631885ff01da0a5a086c10d146d03f62b881aa81db0a4c185831306222f1c356812501be130c07683310502039409b8a5103da020401181a505f23be41d380fd021a08aa092c4c901bf037c31885ff052d047e4ae89d8821b043460283bd1d5104361e183b5180d03b633982cc81bf0a4c06f8a9101d903f66078e851bba3914086802d14be070433f40ed81be011c1498bc70626190c076849d01f903b645f8a5881bf0a4c18980df08a62f1c18583111852294402f812912b629447ef8a570662191426083d507ba14a40ee820f03321404076882d065232845c5865f140103b6420890b03b6296c2538a4681bf13141e78293062603b406f8a57178e0c2c198806303de294401184bd02260eac09283450cd6178c08f8a4d0db62e2c2e3885e879f0a4c18980ed0622190c04080df178e0c2c32284c51812018c77c81ef14a20f3c2e885e300461b5c294834507f6261c0924a91898a2f1c189845307b62942339c7c91d7e2a44485867314b5261e0c68195185925764ae831d130d225e42082cd14b6225c75f4ab1913213aa557ce3f1bae087c64f4a4d9d923aec1de8c108adf15bc2b68e16905b29347228aab14be20b2555cca71d8a102c7584aa98bfa18c252dc9f312c20c744c5425984b2296a553ccc1078a2cb46104aa5981e3b141dd8eb89217242c4f34a9b811a13c2335c1db152223a2149cadd0525) (q (ReplayFast.packedGroup 6 0x383c13984cf0f3a382c0c883f51b06036403380b3034a039a138c0db05e62f5405080471c0e00bc071800f109e03cc261812d1a7a09c41d38e09150a0cd402a89bf0cfa19fc25181070e621cd4707846508060d7c2a9814504e606442678d831cee1e740b58e0b083231fa138c0e301b603cc0968d3d09860bcc5ea80a1008e381c0178049018a003c7068271028626fc33e867f0d0e3e6c39a87670536010c190858d15c6100c0568d830206019c30d82691c161cfc2f08e0884d31cc419b878d0fb20d7c1ae86610a6a11ac7a8826914e50a6e0078e071c1a050c3438767014231fc57f8e090e7e2bca06dc2f317aa011c703800f02ce036c70681c3100231fa0e1cb0302ff05f40b9817e81b72c0c3978bd50142070c06d817d02ff05fc148c2d70c8d036e0238e070e5e2f540178167001e036a0e1c0471c0e1cbc5ea802f02ce003c0b980db98fe075403b868d203a41f47084047808e038c26682a50536105406d8f4b0c6217f415540db81c6011c266812d1a7a0a445ea81c301b63822155c96f04e50a6e152840301c6011c266812d1a7a0a445ea80a10386382470685ab087e00142518e0f053628840a2834104e6382c267879d0e620fc2152c29117aa038c02384cd025a34f40e18e0906fe119470680050946383c14dc5b9042a3d2c53b8d7e81b7383c70884a3077a26fa023c1c31c1212841488bd5008e036c0968d3d000a09e62328e0c81b7038c148804706fe09e453f80db14e10a4609b8074808f09e40718b0317aa0a447068425008e130c4d28a70852312840e18e09001e0eec57e80051c1e34f4295812d10cd09e614884c304f10a460718a3705223cbc2df80b51a7a02dc05d81c31c12133409b8bd50c62187470883bd137e128c70785270592395c29b8d7e85232c0c29f861f11f509e668381ec84eb1a0c136c0a1001e42ac6db41c381c6011c4dc833f070216fc5a483a8821f065469e40e3838638342448b03093a126c70380e304da100c13a8bd503a638247088279021e29ac29481e90d720a9213cc3350e7a1cd45e68db684eb09c4007802f028619fc39a83631c2209be2ab8db681c7070c70682750806038c25f826e84eb070c706849d1c0e09c4244800f04ea12fc09b8bd5005e050c33f873513220d7413bce09066e1cfc70542758386383424e8e0704e212240078d0717aa00bc0a1867d0cfe3e6c39a899106ba382400983371c161cfc25084b5020a34f2138c3b3078238240e98bd484df1274703800f081631fc57b8bd507822142136c26d001e131c25d885684db128426280e283cf1b3c297819e81c7127470381c31c1a122400780e31c12074c39f8bd51c160f040178143080a0cdc13640e3893a381c24d81c31c1a12241d9833503ce038c0968137064234f45ea8c7f005e2a9c205826d965219fa0f3c00f160621942058c7f00860c8435880848387127470381c30912003c232872f07a22f547088e09066a0e5c6db41c388061274703872f17aa122456b80a1038600bc00780550cfa19fc7cd873513220d74704833300260e9c25084b514a634f20e1c02f001e0ec41e880551c1219fc39a899082af037c088c0b5158100ee04f829100ed00a61df8e10801f04540078bd5005234f408b8ced00ea1cbc7038e0d007631fc2058110807700a469e8115022e33b40078bd5007e01d4703872f1c1a074c70483350766037c05480351b0602cc033804b007604460148d3d022a045c676800f17aa01d4703872f1c1a074c7048335076602a4708843f1b6e2f3439b87630a5e116201dce110806021410c81e90f7600ec6db8dfd06b20d6c0d481c280771eec6db8dfd0076155c0d48360806b02dc07780f502ce05cc2448c7f081600d2014c18d001e2f5408a8029032a0426084801900c60f54704804f07ba383421f80a90762008400f80751c0e360c67680b102d2383c29584e118fe04440a6c1931c0904460338319177a0adc7008dfd045221240ab820e821301d47038d8319da02c40b48067032a383c08483b107ba0f547068e111c122724054852b009e138463f803d0222044c0c989871c0a2ef415b8e011bfa21246db82d30a0a155c6cf84d082230ec425081bd1fa61d8c3e04109832a383c67680751c0e00e46c1816915ee018c06f8c7f0302007404d8ac71c1638446db81951c0e155c08481130e7e261c704808d076a16cc46341098072128425a8e0913920cd41da8ad905de22ba03ac3db00823022014c0b5022a003c5ea803f01be39d42628062801f045402881210bea33b405a8ad51c1e00a400784b50dd206343168d83153e39b41d68e071c160f44269864b1c19003e014805115aa383c0908ced0bea02d405081151c1201d46c1800f0022122424e8c2d1c0e2a14017833501be03bc12d804318fe05ac56380351c16100c1fd401181be03ca007c0df0326059c05a80a11582003c08986230589003e0288a851c0e38146c189c91c1202d40248b03094212bc25b81e718fe010c00886ad11aa003a03ac051031a17d2014c05115aa383c0908ced0bea02d405081150bfe18240888c7f005209c414d82bb04ea09dc1368e051582381c13c82ab1c12272403a818d1b0501d60148e0f014205ac5638e0b027e38140148e0f009209bc03a8dfd0492053203ac065041e042410c8e1300ea09447f142ab896a) (ReplayFast.packedGroup 6 0x9c4054803519da06446c182a100ce02c427b83ff032e381415b8dfd0b4a1eec7098e0104a23d7a0a5c22f1c1a10fc0238e07066a013c13382710a0202a401a8ced00720f840078143029219f47c58107037a185c0c88d8300ce02c40b487b702961f2c3308ef508de099429e8f4484e308bc70680a9008e381c0078e0f0a5609b40cf8167026a2f541e0808f0f8109b60238e07001e1b34364901d0172050c5ea826d1c120f5439f426d8d9202e4133800f008e381c366901d02862f547e98e0f006a06f40ab80f1050a04260848d3c84cf011c70383b107661cfc704422f909605aa05cc4a1008e381c7c58f9b037a004c704409f876a3842030cb7109461acc3a28ad8808f00d4676804718fe018403bc16f001101861eb80a2808f011420e808315ea13dc20e85f1008a020c1a083fd00770c544674031806a33b40c68b068013383404f803519da00c40238061094202e4704803b1c0e01d400481311c1634f42038d6f045e01da01dc43f007502e604f803519da00c400783d5096a34f400980af0d563fdc7b7880d00ee034c70384030912010454e4061808e383404f803519da00c40308e0907aa1cfc7058407087a01dc34486930e621d9c22e80b919a2099a05cc3d50e7e382c7068e070fb2133c05c82678a56383a05cc2d511b90186706803519da00c421f80611c0e00ee20583b300750186706843f006a33b401880611c16101c572803a80c3011c1ed80411c1a2b941a08e0d087e00d467680310076100c1a78382808f383401a8ced0062003c5ea88011c0e01843b580470d0e100c20387671c161f04707819115de360c267826680c338345ea83c51c21004e01a8ced001e128425a8a251a7900261a084a1001e00241d883cd07b60f5c7048bd51c1a02943b5843f009219f43b18f8b0736004c1398d3d0966018470740098682128401a8ced001e002413684b51a7a28943558f1f1fee1a0c3b58bd5008201d425f86690f65002600480a31c1900260048bd5017212fc03a4009813e09c4704803519da00c4250800f00120154578867f1fee09e46c1816d15da01dc267840315dd018601a8ced02de14ac030427989420d047048271013e003c01a8ced006201543438767087e19f47c5839b002609cc087427794d63842139c00f00123c7c21f8e9b16e2360c7078a8d159102e63618c7f04e20d04704843f094201040318381080600d4676800f026234f43d980b90d1109c61a08451094200d467683b10b5601043778075097e0e0463f813108061ecc69e868d1f5a35ba136c3b109c6383c1d8873f04da3cb42678279094200d4676800f088212d469e852b0dfd09b61d8873f0942100c20e8c7f04da12d469e426d806a33b40078a2504d31aac7fb87b284cf00d4676816d016219f4083814a846300d4676816f0136003c6ca8403072a1eca0e9c03519da35bc3558ff70f66100c2048e0707b211920cec419038231fc34786cf013600d4676816f0339070e6b78d3c82d705ac6ca8bd482d7070c704803519da003c028826d0cfa1a0c7c586cf02d6059c0b78c7f1b221fe42728a851c1e0a14087416b801e2ac47038e110b52384c2f1816b1c01070e01a8ced001e360c05881691b2a2f5401580a103861b34365901d1f1e01540a5817f1509070e6ca8bd5014200d46768d8302d20676007819c838300d4676840308321ecc63f417f899e3c220b5c0a70339055e251810f831a34f2082cd3d015e2dc2078c4a315b9039e20184070702011463f40e3806a33b400781911b0605a40cf40bb828622ac3e1409988061074580845880c302640078a990ed5011e3b5809915cd00d6708803501c631fc03081670176381c02383b1001e0f4470483350e5e2f543b587b50cfa3e2c3788e130bc638041108db681c7070c030c0e717aa038c0088061008d039e02881ec81b300bc6e840bb806a0f5c02340b99f163e6c1cd80130209023e054800f14761d8a01ac1c1006901265ea800f147500d670680470762038c00780a9011e381c0248bd503a600fc70480df066a03cc73a803502ce02e405d80b51b0634f406c8e0f01ce12847a58527032e08c470288c903b5039e2c581bc81b302a429582851f0d01260478e070152011c1d8800f02861a1c3b380d901ce0124707852b04cd0126024810e81cf100c205832118fd012607188ad001e381c0a1867d1f162bf402481bd1c1229dc1d74049801e381c0a186870ece02a402383b10092039c63f83210a5e100c23040e782d6036a024c00f028619fc39a867d020e3e6c0178049008e0ec407180c510361f3c40e880118fe010c19080f112b6100c0568d830206052c30d82691a5d0366007808f1c0e2c0c0b3880102fe31fa047c0d9011e055c69e408f808e0f3470483db17aa02a41d8800f000a12842518e0f1e96023c29384cf02ce2bc473b80db8322360a06cc0e30021011e1798bd5008e381c06d80e715ae0362073c0471c0e100c1908c7f0816075470640d9801e21440968d3d098626fc7a589bb008e381c25080d9066a09da06cc4a1001e0bcc5ea80471c0e00bc05080550cfe1cd433e8731018a0d74234848d0ed21dd406c8e090e7e382c0738d8304e2139c2238b7484e3064470740e78e623e6c44283650c36129206cc0e3099a003c1798bd5008e381c01780a100aa19f43988271050a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c7038039008e382c007806115223f4c80e80da8083027c0208031008e382c0298e07066e00d467680390012111c00780b918fe036470480611522013c7e9901d0e9a0fb41a980db80aa38b404c8bd481b3011c7058447160602ac00986ab0e9a07541f640b9866e10243d9841307d902ae1d38349003a008421584650852191c0bc857f0a120202027c031008e382c004844700d6013c0309062813f011c70580531c0e0cdc004803519da360c26987470d8207d40554041806a33b40298e07007200240238e0b001e01046c180b102d2134c26e40938812293a045caa302ae070a030c0531c0e011c7058009088e00d4676800f0136028463f8bd5154634f470880af076a0182020c0531c0e011c705803519da003c581818d08ca34f4057804118fe10a404580a1014e2f5470085e504be05e47ef408b806a33b4057804b080600c40238e0b00a6381c19b8009088e1404035800f0de6418c25084a30e9a38241f683a7075a140c2888443155a28c2018c0311b06063c702824304a2027c700403180622f54004809307ba128404c8e09074e007403181311a7a022c0238e0b00a6381c19b803519da003c0b483c90ea202ae0ea836481330024280803502ae128c07881088063022c01a8ced00a6381c01c80471c160024223800f00620ec402a867d07a20264704403180a6381c56b805300a2024c25080351c0e00240558e09074e00c409e846508861332055c00f006a33b401c808b00aa19f40238e0b088e0e2c04cc149050a34f404c8e010bc609da018c0471c16063471d8030813f178c7094093812634f404c8e010bc6384c128814c8133090c0a640938126011c70580531c0e0cdc01a8ced00720024223806b001e02bc6b7839f0d561d3404c8bd503a631fc0f4803d807a06940238e0b1b6e06a46fe82290f760844201859707dd026678f827480a7002401a8ced013234f404f8d6f1e3e1a0c055805317a9027e25084a3013d026604c883f17aa38441de8e09096a0f2a04fc3cb1c11026604f8d83031a002401a8ced001e34f40558bd50056028402a867d1f360a1404c40ab846231fc2138d94813f00240238e0b006a33b400780b109a617343a38bd50d761abc7d681311a7a2dc404ccd6f1c1212841e5408f82ce026415c404188122aea004ce0f011e3824020800915ca383203ac7f7122a1be2004c0411c1e023c7048009013e381a004ce0f00121194020808f1c12109c63f823115b62f52020c00f006a33b4707804117aa00ac05080550cfa041c7cd80471c16023c7048445009e01ac03a8d3d015e040c3c88191032e360c702831b0f9501d60ca8e0e808300d4676804102d2036a020c0d900ee31fc70680a9001202e4055808f1c12036c03a8131008200d409f80e305720214150873914ea3cbc29d863e81c710bc21688b3080604fc7068051008e382c19d8445009e01ac01a81fd030a0c3c0858e1301c611341258df51bf9042e01a8ced1a7a02bc58181971c0a0b0c15b82cd1bfa194c0a2820f197e19c42a040e3808e382c19d804f00d6384c2b682451c0101de01a807719d9036605c800908ca109c08540b9808e382c0478e090676111470380d9073a038c05c80a1014e38042f1856c8173011c705808f1c12111419d80090156381c05c86cb006a33b400781912036360a085c23118fd038e0238e0b011e3824222833b001202ac70380b90ec23834054855481b302ac00480471c16023c704833b088a1cf405cc7350e9a00d46768039008e382c06c8e0d08ca100c05c83ec81b31cd43a684050fb202e61af84cf0aa6051429340ab811e38240238e0b006a02e467640098156002205cc4a1096638b40a58d3c81570ec41eb83db1c1a02a402486cd0a5e038a004c3b1006a33b4703800907ba2f540c881951b0634f40b480d88013023c70383b11c12384406d80471c16383420280a9006a33b401c833b088a013c035800f016205a40048c7f017202ac7008db7032e042c2ab8e050e661d3c15b86610b2e37f40d28229042102e60b480a903ce1d92047c0471c16003c6688e07066e02e470680a9080a023c1d883d517aa38441378b30826b2a1c29340b987a2023e53b88dc808f023c0238c7f006a33b40b78009033a05aa047c04718fe00d4676816f00120f4447080130d563fdc0e08464808f04d420c8e0d0492108420f80471c0e003c581822f02ce023c05c867d02862f545328fde811f04d420c8e0d0492383c2958441037a3824054840304ce1cfc22c83d5011e2f52124c1bd1c1200d467684e3096206441d883d51cda360c5ea85cd099e3cac2ed8526845f02a40078e0f04da14ac0cf41bd826a10647068403008e381c1178d8300ce09c413c81bd032e381412882490486384c70085a50452129c1084279806a08bc6c18067037a04d420c8e0d083e100c0238e070d0206141878271032e381412882491c2609ce2d2821284e30ecc21f804f01521582117c191037b04d420c8e0d008e381c1d9843f0152100c01a8ced001e383c136852b033e11640b487631b063f4c0ab81bc826b08bc70680471c0e00d46768271026a128425884b31c1234f421f83b315b2052e7908d6e826b09c41178e0d006a33b413381351c123cb439f8ac5099e0f546c185cd17a904d60a58bd51dde086409a8167007a08bc706843f009e) (ReplayFast.packedGroup 6 0x149c25084c105e6105c5be800518e101fe714803b00c201fc01d81530bdd074e112864680ff0ffc10581530e59018618a81e680770c5406f81d300c2037c01d82b500fe0c54033806b00d207d427d8f15119e08b41ff8d8883eb1fac3f7806700d60bc43ef87870e4633bc3f44061807607cc173864900fe0864044806700d601a4030847107fe36241148d93065a3c946cd41f38ffa1fca0eac18d1e5a18845ac8452807705ec18a803b03e6075432341f3856a275431c8217056a06340348ab70d16064459141e9819a17220f3c1f303ab037c11241d3844a07ca0e1c09d0b45014e02982d1059e18c430e8b61022a0152029c11500a5040631c8100838302845bb41bd8c82370a0dac65505f906ce28f89851b9106a610480e0833f02fc055860c833b18cc30e8dcc830b066c07589de82e7157c16f416f907606c442640499026012444f80cd111d05b632f89de82d71c641d3416984662d0c0f540db91fa036c26a858082c720ac530888882af21541ac8328829b250c394414b84c636c20a4c1bf1075050e01e84f9134219c41bb897e827b1dc414a41098baa042206cc0d907f902f659a894a815702f405541118b621c82087c01f1195042e214823c80f7221c368807a8213187c14585b10d3a18c2083c193061102760df853504ca07dc351846d050e1c2438180390dea1e948068803044616742d089ab013a05b4204825108923f92082c265037e1a8c38487030f4a403451c864d05d9040e51c8a8305d903de1d48f0f0a861592078c61f15bd039e1d68e9480f7221c12f838900f5038e5dc83b51775036e3ee8ae881b300f420040c98baa080205dc6af0ad102e605080a717e102ae15981128133045c5d6408f877a0f0c765408b87262af203bc3bd1a2500f603b84f5007a081464886d90c1217ec2a282110ba2058c04784de807b022c04c803c813f04b4088409982c21762049c5bb040d00f604584f5007a024c0b0840f1439024e27a819702c213b201ec08b0c6e13d42dd8b1507ea071c2728093007a006c0cb8ab28127071c2ff808f832e0c2201ec4f50b76022c31b8b15038e139432382f707ea0f8403b808f091e065c0ca8521054e0c2455982610c12024c01e8371013d00f62dd85210132179c13084f50a523f7c7ad869b01560f7c1a581ed15be0b3c2e2803d0db602e467a8997051221a42cd40b9902e031c67a403d959a00f42d3883a807b00f43d38707051233d201ec59b007902ae304809f927e077c318409988c60e9c2f18b82812716ec24783f507c22a8440585e9083210541d3893f0b8a2b7c0498631059e078c04c809f0f4e23dc2cd8996813f1c1c14488de81331d040e8850d0f3204341de83c31c8e377c6ce83a11cc9024e062869b0999023e6d7863709ea16ec58a81c7069a0fd41f082f70c1a09844d385231afe18c456f82cf0a42118c26682a3018a31d467a82890e121e9447a8b8a811716ec27a808b0c6e0bec323408b8b76022c1fb84f50126148c03b808b07ee13d42dd8093069a084431b808f1afe187c46a408f80ee16d404583f709ea16ec0498419042206d40d9801f00362afc04740938c6e2c540e3408f85ce18dc28e834d032e0c2c306808f01ee1324077408f8c5e205c4aa8931142e2044126829d15f225f4371408b80ee16ec27a86370c8e0bec27682c908ee120c0478b6d0872118c1c2801b0115023e27a80770b760bdc31b864705f613b404082070036118c045c215042101de27a8637061a2b3a030c4f707a5015659a894b01be248a029cb3500a6252c06f891280a70b3c7a5804f966a197c4b640498192031c487404795ee341c0c04045954a296475a83bd1815010602180b702e603ba01ec4c1082100d62478cc48063002471b894c805339f4742401383222b0c012400f834a0092004c03519da003c00480131c1a01dc054852b18fe00a4703803d08060ae40b3819f0d9a3eb40188e0900920412018c0131c1a01dc63f80291c0e00f420182b9008a021418a8031008e382c581833f01ce0e0c27d8b2a807b00a47038031007a34f4020872b009300c4009807718fe382402485ab02622bda024c0471c160cec80e8fd300263834054803519da003c4ba8099128a2f52020c0130012383429580a9008e382c3b18f18807b00d467680af0052381c01880090026383429580a9008e382c223800f08ba1d8c7d68d6f16e212848518e08805300c400980091c1a14ac0238e0b088e00d4676800f066e101401480df007202a422c87630eca1cdc367835d033e033c49640318012004c706852b008e382c007803d1c1200c470380bb07aa2f5201ec3b1007a00c4703403d808e382c19d80090026383429580a9088e003c20280bb08b22f543b180991fa625d2018c3b1002601dc63f80091c1a14ac054800f07b601243668763011e067a009c0471c1600d4676800f00a6381c01c803100260ec41ee83d117aa38240508055203a2a42009c0531c0e00240238e0b006a33b4007809f0082004c63f84090f66024c34685031f5a35bc0874013813e00c40298009008e382c01a8ced002638240308a91009e3eb40458a848027027c01880471c16014c7038337006a33b401c8009088e01ac0078b030156128425a80131a7a1aac78f804b015e1d340ff866d16f20284700803d17a9013e018803519da)) (q (ReplayFast.packedGroup 6 0x2c2c0e984cc82bf29742dc80df00f613141b781fd0c923d2c30e8f170cae0b3c2b189370b8a15a40398351006a018415e815f018e288c5c680c50ede19ec3d2892911a6290448d41fd8b72326c149856881ef16e452e8aeb193615a4149807b0b7222fc05d809d193608442b186090ad20b940f28aeb07162cd452e81dd0aa6133463b849d06ee02141a7851b01ee1b5c1018309031a15340fe85e3040a2c744f7838d040e37ec6bd8d2b009a38c2103c38b077a075a102c38b10da096407683bd133507f648481d510d9075e4cd8259173e2f7c0eb8bb281ef0e2c0fe80450bc6293406d825901ed07f627381fc81ef30341de8ec6813b027431840bb8b7217b407b80bb0403027456f40f781ee16e445f85e9166a1d7c0f540f78b722d2407b856883ff28444b5831d132903de2dc85e91eaa326c0f782e50b7217b41eb8b35117e17a403d80f703ba1774515861d15d6074c141819316b2133207bc5b90bda0f5c2f48377099a03dc2ee41fd994a30345c08ec683eb0dac1fe851a80f718fc300807a83cf36d42958db2825f04bc5fb4185846a16dc10b40db8ade0c02045c30f041900d659a818513c2036c66280df123a06fc476825f13be00d44f187951616022c1ee885503d63be40cd8951116d06166628633006a278c045807b166a2c2c78b836f12be079c4f241538982272a06dc9df01b60b3c7a58b3e81b72cd401a89e312be186429989df03ea163c4de84c10996037c4ed8855123a03fc0c28263116e036c4ee863709ee1ac447682df0e061c3c15885710cbe054c4f341f5966a257c01a89e30a66156c06f879b0d522472045c61d0c662cd431882e512be3c5c4f2808b13c201ec0fa81e681173c5c4f280df123a2cd44af82630c3a18c41728855059e15ac4de858f0d4e022c47689db0b7a1c9c12f80f90b8a236c38488d1116e1c6c33289bd0c66277c4e6845716162cd44af8f1713ca12440f38a8b00f62782045c4a10115079e42a80df123a0b4413185970c3a273447681e713c20b7c0df87090e060a1c3d2900d113a040c260898913b603840c288b683cf165c06f891d04c621544ef85b9091e3bcc49b89e30b8a14e40f384cd13b6036c0af89dc83cf165c26081e683eb0dbc26680f786de187424789b101ee12041e741e781be014c2dc823903ce07d44f189bd139a12444ee845714821eac3ad8acb081907d613180cd135228a4517407383a62c2c2668c910a620dbc2dc8b35117e077478b80df0422154c486896b11ca01cc0708ef30b8a257c0fa80cd108907d62d1894e80e7037c26683b1009203cc0438003108e01cc0fa8b0512bd07d63b787730f4a1c34147821f0b3a33dc57d8cea80e72284039897083e7064418441e993be248c4c780cd049d057e0af82bc83cf189c0c7895883b3178c14b41d38b72074c6488569093a1ec40308a2283ab0c4407683c5077202645cc41d38b7218cc0e98647093215a20e9c09d1e2e037c18b8a5706fa12544a482111922121429d41cb877a0ed460c409d8bf63242002c005013901d60028074838b00141cf41c3800a07620cfc00503890136002804c830f0014570417b800a1f1a0bcc0050ac1005e002801682e3282c50989e6826727f432f89f48233192408c848f0266163c4fc4133961621643248119091e18743188b35059e05c4312813282e3192478b848f0232037c0cb832d06ea17144fc858f0a6605e40b888f082f305e4490877913f505e600289110fc625ec0e1895282e305c438d88bb161621640cd89f482e305c43ca417783d6006c0ee41718c9204641d8846482a71dd4387861b01fe12ac44d413393d2258c04589f8823327f44e080c781be24842658859098a27747a582cf098227a40758b0f12c62634048c32b0c52242c1538d9e811b0ab41fd4089895e02fa035c21d04423702034c133033d019e75285711d2501962de8234800b01a43e980df0fbe001403286c50e0e234459a87e080cb01a43e980df0fbe019400280c700ce05c2034cb0b03e5001600287d4807703344ef4005807600143f780df044a0bda002c0050fae00ec07080df00ce01ac03280690fbe089410187eb03d20bc43e987810f061db437a88030fea130c3f684370b6500ee0f9800502ce0224048806700d2192431980df0c3a00ec030811915d60dd4139872d1b1a0cbc15685d7011a072c3fd84011b16133c23b852b0a32277c49187e510121e3c07586d2823300ec30e8197058e2cd431980df0a4601fe70c8f29080101860c881868077037c319803b00c2001406f806700d601a46c4821300fe08942d6407f80d6019c0348d89000a175c109406182f205ec0e9403b8bde00ec0c88aea8077063c2f740058076001403f85ef030e054c01d807f000a01ac0328cb900c213042328cb70a561fca030c03b00ca01ac03f85ef00c2063462e800519721fb42518cb1057e32ac08c81d509a2170454a41198bde01940358a93062a0eb45b384cb07aa05dc436811917110756032806b1976155c63d4153807601ac032807f15262f9203fc00500c200ec03f8152830f063c5754153862a01940348a8905b201a4032872d031a315c6468a891e5a075426c84a30fd901fe03f80611a7200141ba81f2800b01fc030803b062a019c0328069032206540cb85ef18ca1a7c0c0818718a63cb469c8c6d1e9a) (q (ReplayFast.packedGroup 6 0x19cc23281d9008a16ec1658a6d00c2065c14b85c500862e3c03b8467109a20ec13281410e3601f45218efb034a00e4106808f147e0dec1db8bed12822ed45fa8bc1047e070443a408f877a038a01cc0b90072038c1e1808f1d9e134c6ce4039947e0dec68f8e71049635b476f8da9088e00e411f857482830ca436d8ad314ce14d41c9858f0c2e15da021c04302fa166208dcf170c3a132c2608013091e037c31989ad1582352c4cc40f585021c14475406581be18cc103817701e9009e0d984c51e960b3c26584c11e2e060c12680df00c2148c27684f704a206cc01383dd07ae28d42628f170a46132c032818301be093403084ed09ee123c26084f10c1606743228155010e24e41d88185099e1c5459c8013028a028408d86851f46050412e832903a6049442941419a5a22344e140278366131478b8523099601940c180df049a018427684f7091e1304278860b033a19140aa80870c823d2c16783b1030a17b40f281df036e009c12889330f7a2ce421f8141014a1a1c3b3852f08bd094601a8145102a22a45878890849f18cc0d781dc8367123c30e8f170306093412780df0c66089c0d9424d8c3a037c31982ad07f9060e0c1861d091e18c417286bd0499060e0c185bb00ca061406f880b08c63d2c18b81df05c218d40db406580ca317c032818309ea18cc06f8be50c3a0bd4127c61d0c620b94126c99d099901964e5825f0f2a0f740c2848f00ca08cc45181ea844f0fac1d44185830a148c57541859e2e18742e38477042611f40c28183044e202c20d41859e2e18742e38213032e063c2de848307fa13b432284f704be0612125c2131c9d040e0df86a30e121c0c3d2900d04ca040a124c48f1df21cec2a781dc843b370463c821d1b9509162978ce6817702ec504423d88ae031a11cc7db01c908d62c780c682b30564072423188ee0392117c27f0c1908ae34d80e484532174306422581da20ea111c4e901c9087e61680e4841f039448185070be508361c7839113dd072e0e5816284130d4c0634207935a39d2102c01f1161080658d80e483eb0f1c06341cb839607d41df83b3196a37bc1108e7083eb07d410083b9195e08846f341cb839608141da8e691bc6088465642059cf237e41108cbc839732cc73782211bd501de07680e30786048403b40e3840a072c26980e28397072c6104205982a0ed460e42019bbe088465441fd868a031a0face6b077239920ebc823103e206c26b88188333190418941458332051442b8b0b1a0106660cc801313da037c59a891f12c2098c67d89f3091e3c5c4f789f10a66075c38487030f2e1e9480685cf03fa07d44f541fd891e27bc30e81bf02061b844c580c7007a131433c41f5961623bc38d8d7283af33ec4f98b0b10ae2cd44b080df123e066400989ed05be2344477871b1171066600989ed139e27ac0cc88ef01be247c59a825f12c2098c32f89f31616074c42b81c3098a348c01a41c38b7a370a0ccc199002627b44e781c303a604244f881bf166a081414341d386b20d5401a84c5018d070e0e18b3512c1070e00989ed13de14cc4e781c30b1e031c06f891f05be1c243cb878906b2131401a41c3802627b406f891f037e29a416f419981be247a0afc61b0bf1051606f80528287356c08e8c0c827b006c00e8550826713d407241198bae195a087c469027a2c1207bc357018d039600989f7023204ca06dc2691add035e21f81c281ab069c33382ea818f004c0a2822a818706644e28206817700d430e88c30eba2cd406f8929019e154c4b58a6313661c2c4f8877109821b1c0a2408d84f624f200bc767002d01fe319866b03b901ee1d7867280e7037c319808c808b037c319807e8027037c022850100f616e452e80131e963c5c0e982cf0a4a148c0c881fd00e60dbc0638c91057a288c01a80c50cf615f4416891a802702ec02281950b7222fc26284c106de132c15e8527069e00640108899120203cc0098c90817701140cb819114ba16e445f807b042a084405d80d506d21b644d889771566030c29380e5021e0c5c20c857301ad030e45f8195098612f42908c29059e158c2b4801306a2031401a87ad19ea246409940bb808a119406a409d81b6255a022c0bb00f616e406f88bf166a030c26084c3097a188404e8c29059e158c52e8c9b0ad2181c30086090a8608441a883a90972027c0c68a9b143e064c18480f70302257432384ff0846011207bc0bb0b72030c2618621098212f461485630c0e29742a183a909722cd450f81930c1201ec45f8c9b0422063418480df0ad2027c1a882cf013a241c022c045121221441668c0d0242343a022c0450a5a06aa022c04510a207a42958c0b024228ca061c15f017616e404e80c3117e2cd452e81dd193607b417284cd149207d204ec1e50139030e1008b3503fa030c19885b901be01ec26682090406119464d8142818708040fe85b9166a29741d680c3117e02ec0ee84cd18ee018c10485e301ee075c72a867108c9075e0eb886d184235ac26d8e2483af082c12c878b0ad21274076811d03ad082e610811d1ad508260fe8a5d0c9e326c2ee4207969e347207bcebb1d6e036c12c40c381ee2cd40af81fd031e0cc40c9838b0b7222fc1038c7706d6132477d8203134e0094031854d018612745248820840f057c10084cc840b098c4b041fd80f6) (ReplayFast.packedGroup 6 0x7ca00bca3d0016005c550851d1ab1005e005848f0c6635642928dcd002e172c0238672802f356400d800b02220384040803d053e0cb400b40478046006c0388700802f008c00d819113ad002e0488017091e092430e81dd04f60cb42c9800a804f190c00a4017865a009c714832708ca17fc32c85e3002d009e013830d0b7a18cc0238a97098a1192023c32d004e0c1c1e9830d0b7a187432c865b0bc6148c28e84ff04f610a432840458b222304021c8951169009e51a81eb146a0cb43e680e11fbe18743188f4d15d601841ee813b0bbe148c6ca8f3d00c61abc3228872802b0cb479e81911009003e179849f099a04ec3184007891e18740138043001e01fc77980070bc6005400bc3dd03d5005600780430519001e3ca800f008618743188007027613341ea8046800f187431882cf091e004c0138043001e3c5c109807f01ca0b940f584cd12720ec477980450bc6046c030805f075e266402d863b015a18f4201804902ce015c0398075002e02a4003801502f2116c3b187610d4a1e7c3a68a8f03f22fb45d18b93178a165408b81bb01a1015e00980270086003c247861d0c620b3c17284cd00fe07ac77985e30236018402f83af1332016c31e84030092059c1a883b11272015a02fc61d01be18cc1f5834307bd016e00780270c3a010c247807f0c66037c0098f1703d63bcc030863105ca13342f1811b008a0ec449c82cf042603941d78999090e0d44032860d04fe006c0d28387080601240b3801700af028402d84030c3a18c417289390c76003c0138043091e01fc06f8f1703d63bcc03084cd0bc6046c02283b1059e084c072805f087e015c22d833d0ec61d847e9874d073a14e4547405f88060ec402f8e271b7638843c2843d0ea5017e20183b100ee025421e805f1bd101de0bc845b048e1d8c7278dc1203a1e1200bc63b002d019630e863105ca24e4007848f075e18ec02184cd004e01fc0098f1703d63bcc2f1899900c2046c02283b10426039409e8551070e06942018065002f01cc03a801717ce2f64054824702f1005e00b8c2b17d22f6c2b880a904a9005e19d8077176e2f0c5c880a9016200dc00b845a80ef0cec03b857101da2fb45e08ba1109a02a41238147006e2f4a03bcba50e863f4c7b48763104e073a03acbeb17ba309c5df8b9d179e30c460f833b016200dc07e407380e6309c2228c1e80e710fc21e8c1c80cb004c01380e50086003c78b80df091e187431882cf05ca133403f81eb1de6178c08d8061075e266409e8387080601240b3853106a201141d889390426028402b809500b610fc21e8de91c42017e6b3847301aa0aa40da8eb280b70c444c1405780b6017c22d8763203a015c84a802b048a07a202fcdf91b8a36fc6f582470475016e01682eb030e1a1434387a10ece116c188884d1076099438b8595037e1574418882f074a20a2024c3b1175e01243de8b39126224cc21f80a50ea60baa024c0df04a1011e06f861d0c62009c00789390086133478b8213091e01fc00980e50c66079402f83db040e0f7440585ed154202140398641148a0184023828103a21434024826b1432075c07f8144808f16bc07a400f80861874009848f01be18cc26080c7161624e4113805b0c1611fc25688a50232195c3fd8075042602e42f1800f15ee011c01cc32915a6291c0b1400f891e004c30e80df09822c2c49c8633044e016c256865711ae01d40218119090218c4305847f004e22943fd80b90bc6019423282cf0426031c07280c300ee213441d808f039a0b6403e800f0071023e36d83290206058a01cc4c1018e12844ae803902ce023c0e08a3f06f6112c2ac8bed176a2fd45e0823f0869030e17c81dd03d502e630e8631059e037c06380130c66034c1bf85130dee16ec1f484fd03aa030c36d8329109a20ec08185ae80eb18cc26080f916ce16f43ca825f0216119202dc61d079d010e25e861d0c623c5c247861d098a0eb4063802701ca004c06f82cf00b62bac2808a1f0992010c28984950f72093c03a879503aa0554237814480eb187426284c903b2145a021c0df0992123c30e84c5018e009c78b805b143e018457585011e9a01142e282cf075a039400986330c92034c23281d90bbe0b2c27c843901722bdc0218467021a18ec0a081670e36290c0aa8b27048601d43fb81a1028a083437c872506460c9407f88fd05d235120aac0df109a20ec132814502aa21f4599887e82ab037c41d8265161220d4081888082830ca4569858f01da213441d82650281034e0638795068a079457b8047039502e630e8013091e037c31985bb059613e45c780430871016e30e84c50026123c06f86331e2e02e424a805b107a1c04590813d045d016e2648939091e187426283ad01721ee431d8495049e3c5c2e3801301be144c06382cf0632122401380e50c660b2c0228061032e145c12f81d9062e24240ea80c302ce213441d805b0372134c6c08d3103ce0f8c5e0405b82aa00dc0bb805b1b4e0f145dd405b8162134c069805b1db6392c35081fb033d05de1dc83bd184e134c5df4155a01e134c6f483b91be1038e06383290db62b4c143858f044902e678b80df0992123c26283ad018e18cc05c81e515ee018c00d82170466063c0238317059611940e540b99e2e132449c848f0c3a13141d680c7004e039400980df0c66)))) (q (q (ReplayFast.packedGroup 6 0x1760088a7709860eb2028c01109861cfc74884c91d460344028857100fe04c409b805d193a27bc7458d551a061adc05d80c308060722028c01109861324361873f1d1601fc748403b9d46004426184c9075a3a4403f8ab91d1500ce5ff80110986046407883ac802330a453b80111d22000c019807b10bd00ce25e8144804f000c0858106802312f41d6400381be014c0018bff166a0142001c0df00a62cf408a803b004e340c04f80b5098a004473a8d4b016e000c0198c9d02fa0a42019c0df00a6027c05a803b004e340c08a84c50022352c73a80b7000636640b38e1f1e9601b404d8a45061e1b9c59a83311c7a374c0198e8080073d2c02584fd0d2e259c00140b581be014c01d80271a060454683409f822a12f42608c2880772a0406f8053022a027c68180b51e9600ec01a80cd16c102d608a84c5166a39ca04fc0b51cea1314683405180a2045406f81210862340c04f80b51caa1ba426080f481ab12f4851405f80be0382065c05704720354065413d800e33d209dc2630c3203dc4bc41398e2a1ef403f888b1d3904ce38a87bd01522ce2097c6110c2627ba07cc06f025e02c407c412f984230742698bba81cf29dc073403b8076248a095c01f14a10236046857a824b12f40b540bf897a04ac05f849e811b023403e807f1795046e08d8091010a02c4609411b8236306c05c8c2281f303e45df411d823a02440428c18823b30bc03e8ed4823702540528ed08233034474a80911d210446186830f02c500a62b580291cda0f3419c83d51cfe39ec0978e80821b21e4441850b13dd042e085891710f5042e288850710dd041e34b8ea080cb13e425e823100ca04d403280e584620392081c4690c2619d2080c209171903f64f78511135d0346068808f01622ffa068c0d1180103e661384d3185d03d67458bff01523a42071c007132d02365e4811d1a6d017e18784fb00ae08c4038808d0312017c4b940d5845a3c2a065c30f0609000e0018e98815b349469584d319b9029e04480748133341404c8cfd0efe33fc04787b9172d026603f83ad19fd01e607b857880df30cc53e8bc080d302440588098804f045c6aa40039d42134c6cc400180262cd403c800101ea125427d80d50006152436e8793040a109c2a481510301000e00080f5092a132427d80d50c3e00342b585830b12029c06f863101c6042400384c5097a178c4b980250a6e085c09a8383093a1bb402180e50806109c0348151000620cc005c741011e009a001c331024a1efc005800300de02b4060cc0d011e3ada056c16710ee032c2698e43194608fc372406f9afa361c634823f0da9000e0018cc31a1e34246858cd300de33ca053c023035e06b44db85e305b500061eb800080f312f41e5400d89921aba000c0d50212125424c8537000201c40c880e4800303d407e8b3501aa187c25e83cb01be13242a5818d0ba604fc00386af0212127424a87f90ad61224232818f08060d9c1658025015a05740608b4b062e08640f8825f001a01e400080f880f3296c0ed81ab0cbe23f44b640018202029c000824104ae1bf437d90231fee2d4c03c8c828203297c6498abb19f103f606a84bd0c3e001c34b84c90d5e042429b83cb01be126424e84950ff203d43d7846506ce0b2c2a5802501fa09f41e988930422041a07ec31704be05a207ccbd7011e385a07ac37306f21192072c0490445038e2ea85df0a6e080c021834281af181c23a865c81ab0f5c0098007132e08d4069c00714f103460528ea2818f01940e3407382660194039405987620162061c38d018d02ee1c780c681730ecc06340b18772031a054c3b7018d02961dd80c6812b0f040634091878a031a047c3bd018d02161df80c680ff0ed4063407d8786031a03dc393018d01de267816480eb13ac072407389da0392038c4ef01c901ae27880e480cb0fdc072406182c2039202fc3f901c9016e1fa80e480af056c072404b89ee0392024c4f301c9011e31b80e4808b004c02340438c66040201ec04b038900e600385ea804f08740138c8704363252013c06b1269005e26486af002e079431885fd07ba0bcc5c78464802f132435784a1166a004c00383dd05e6031c1d68af70d36039423285bb14da17a41f08981007238a40e6801703a2009c5578a4b076a3902013c1ab05c63afa00bc527041e1efc7578eb7076a3b1a00ac2a3037a127a005ce5f1b1e134c730400780162cd4003400b802a002c3ca40158c3a002c01385ed0b96002c08880e1002e09f42478015010e2ebc04089b1003a0a6403d4015891e024400b860b049e07b40058027002e18242b182cf0222037c13080e1091e2c2c50f804306a204e400a80c71e1e00f200ac0df00160444070804302720d4400b80911616287c01386090ac60b3c2f385c504f60844247860b049e09841d884c1098a0f346ac85010caa064400a852301ca0a7c05d804900ae0c440228a1712622ce43de80d712a9015e06f883b03ae283450c886a8093037c076883b03ae283401a4043802e2c2c50f800b004e18242b1811101c2356433981110bce1714247850111ba12c42628e6d023610cc0c885230176058c06f8ad30652010c49880490e29010e0728591008501262ab81bf0449009e0058111002e09ec1088026807b075419481630292038a00bc00b0222005c1088d59065a) (ReplayFast.packedGroup 6 0x1a401583108173132403e8043004e076c02c806700ba162411b87b90c0208a405ac19b1081009e2b584c900ce0cc405c805715ee017401387b90051010e02c84bd01be1cfc02187a280fb016425e80df00fa39b41d5804307d501f62648067066212f403e849f016a02e436b81db0176307c0908d1c817714ac0158121184102e605b852b1d8e008475b40b79d6a3b140478c0a80d30c4403480ec816b13243dc407d897a016424e800f0075019e0d584bd028a131403e898f066212f406f8a051246016426480b500ce03141158697006e3abc763807f169a1e8c75b406780ce1c0c3878965015e216a05ac4bd093212541e580011d72028c7638037094600446ae40a3814604d203ec98f0026265c26480df124624ec3ca896510b623cc040899f00f902ce25e84c101ee00d2001c0bf000500460088002801300240b940b18012057a057c0090d3102ae00481b0814f00240b7409f80120412002c0090009026e004814a8133002433140978156000a04ac0090ef5022e0048a2e810b00245064081801226d203ec00905bd01d6004844e80e7002458c406d80121a9a035c00916b5019e004871280bb078c00140598c5e000a02bc1e5000501560ef800280a7002414440518012049a026c009055d00ee1ef81fc8063274c2838a26805700ac0588091173100ae5d080a51a3d00a6014808500fe3ad2014cead01623aa2013ce1b194e37741b68e628047008c0138085012a303a013cc0b00fa3b12011cead180a024475840218162023c617401f81f200ec778808f1dc5002e00581d0803700246d2401985ca000a004c2cf00072cd4001801b0996001c06f8053004d000e00d84cb00061304089819514ee001c0048019021a03f40ac86908033002400d84cb0006130408980210032064c0ca8a77000e3a0c75f8ad31436022c07040098036132c00184c10226007c53b81dd0012008c01083af0032064c0ca8007005200c403385dd0056022c0ac8503035500ae003801b000606342658089032a13040c9811300320084011801f14ee077401483af0062002403385dd1716142c28881ab00d601cc6ed8ab28047006c2608144803701342648007198a18c4307804d000604c42618a770cde004c00380fb00360514503846900f612a43bb871d1e620d4408d802a8037000c02684c314ee19bc00380f70036283c11a80231da201ec0a240238006013409884c914ee004c66b8a50803703dc001804d0262197c0f680230c6217fc001804d025a04c426184c914ee19bc0f7818d0026097c02881dd046a006c66b88d9010204ca011c003009a04c42648a770cde004c003805503ba064c66b802303563aa4602808f1d610156001804d026207b2028cef9031a004c003825f03ba064c00d8cd70612020444b8eb0809b29dc00186310c4224140958112807703e405280911dbe3b9c2698da88007004c0018a7700760134261812f09960514028865f140227fc09d896480a3037c4918927124a142c03d80f71dd5012e02586b08007000c0b6803a809b2a04001803b14ee037c0268051028a00d432f8923140227fc299810e80a31d5401d404d8ffe00ea001c0e30992000c2628a77009a08d442f404d809a132400184c5097a00ec53b865f10f221bc03d80e6809b1324001803b01be20ec32f80bc800712f453b84c9098a01341d680030e5e014435780df00a601546a7807f1aad015625e84c9009a000c3978a77098a037c02981170131014606f805300a23542001c4bd14ee13141d680df00a6000c02b8e95010a015202bc0df00a6132426284bd016202e46ab8e8d022e127404c405581be014c6a88e87093a014608b8cfe809b037c26484c50246144c0a6804d00060214474404d81be132426281230a26053402984bd14ee0ce4474807f00fa2fea01dc03b1502051201dca7701be013401d8007141e24ac505886304c614cc26584c9006a03dc674404d807629dc00380df00a603fc2508a0f1256282c299810f006a131403d83ad1aa100f67338b8a8077001c4b640338f5224aa011c023003600ca01bc5030a222812019c08b0351004616e82e5031a06540534003800600440038013099629dc3ab81450057132401a80e301ee3cc43b7874914f208d40fa40038022000c0038027942a0152008c011166a00f2008c03700563a8400884c11e9600cc0138057098a00ea01ec0331e96000c0ed87e6806f00ac750801109823d2c0198027043e00ec0258aa900e900ae015801109823d2c01980270006065c7408191032a36646aa80b3166a076c173814f0d761afc04b8fa3001207843fb8e5c80572cd400884c11e9600cc01384c501be000c41d802b032e3a040ed803701e6169c681403780960c3c02b83028057004401b83df1d2213047a58033004e13145ff800301be3a8401d81591582044c6818d550056128c78d80588077037c0018033107600447a584c101e6340c53388551716142c5fe4037802213047a58033004e13145ff8003079a3a2c01780590cfa1cc431885fd0bfe17ec30f8e6d1d320cdc01b8ea10446111c320804b07da159c0ab4037806600447a584c10006065c740813503b6191428e40338996004653b8b350076004401981311aaa04dc68180af1ba600dc53b80030012069c0288e9900ba3a4419d804d007a3a0425181971d41)) (q (ReplayFast.packedGroup 6 0xf9c50840158002038c00380150069003e000800d01c6001c01a800f002b0d640b8865f13a5003e00d81090996003c00a401b800629e2006c0e3000e0034228801b047a203a00dc001006a03dc0018a0102121e5400a400d8002038c01a80f7000604f40068a0113a604245018015002e22f40058a551719005e0008035010a098c59a8964802b000450187f1006a04f447981bf00d601d424580c5000a22f4100898e801b0004071803501ee001c4078015000200d407b813d001a0214131804e801b000401a80f7001a042400b800b07c9005e000803502021dbc3ac8dff18e9005600c800f800200d409e865f11f2218c0df801a801b000c5374009828a040c3814003827a003c1318015002e002403c80028013000c00a8017001e04f4006800900321ffa004c015002e08d409e800f01ee0024131800700320074438883704be0214412894702a5007600a8017001e04f4006c0cd04c6003200bc017000e006440340178982003c09e8003028a033430c826308d203fc03986b50e221ddc0288081016212a4050839902f6407441c802d005e0bfc51640158026038a007c00f0023001c4e8400f966a1d52006c0f70115002e023804a800700d4000c0170c3e132425e84c501be00040078003074e00348518b8f08ca18e422a8261002205ac320836b0456005400380c90f2a1a5c005811d00420ca436d806d02c5002e007800d002e131425e800321462e3c00883a7003a020c30f84650992000431c8455012e08ac39f8015003e042a001c00b002a005c262800f097a001c064802308ca00ec24c8ab5028a04d407280370005008e25e8017098a032400680110992037c007800109f21a544d08b8f0b76036402a80930bc6161a005c00d0022005c30f84c9097a131406f800f000218e4064800b13420a8c5c788ff134e057430683a315a1002e01184bd002e13140648015002213242328087007601140b182110015008e26280010c720c342e181c2802b003426484c5001e015c3dc8014803f04a40184015802a018a006c011097a005c26280df099200342cf803f093a007c01d804104b6126c00084650b76032406c8438803f12f426280df0022132412d83a6801b131417980170022132424e801f0c862a5426284bd01be126c0b583290002044401081bf028a003c12d8007019203645c5813501ca1444006402181be04f200fc0170c3e126c00780010c72007c13e88fb0a8e0f4c453401f893612f426280df0992004424e80ef007e05ac01d80010c72191c00b861f001e0f4c2ef85b11706229a00bc4c9002e015c00b84c515ee12f41d68011000218e40a28ad300f600846f78cb51ce2088400f4021846a004c194401f82c604440cc8b66802f12f426283ad003212f400b80070d2e00041608013098a05145698329006e01ec11a8ee6802f131400f80e50002037c00b80c708c9005e00384bd0992007c0728e6d002e2e2c10f818d0076127401580031cce216a00fc00f0092007c03880070042131425e8e6d08ca07f410a8ab480430004032805b01b1007e0308000802f000410180cb00bd003e24984c501be13241188495000212f40038697001e00440928013065205141e9803702c600340df813c80230b04000400f8bfa131402e80d700ae00e42fe84c500ba035c00084bd09260f4c00b8144801b37945e880a91bd900060038b350001000e00180211dc6024461040039de230cc0528ee68003131419884bd0992007c007800105e60034031822b003a0e9c00181db02163b1c757807f1d6d000e25e8145097a007c264800100c600741d38059001a0bcc02e8af700ce066c1f284fb1dba062c30383150b12005a000c00f003e000c24e84990002008c0768011031a05fc056812100dd008e00f8003097a0f2c00784c900ce0cc40ed852d0049000e00784c900b20cc425e800303b6008c5a680270049008e03384bd0216008c01e402581823b1a001c4bd001e132402c80670662066c0a2802507ca13ec01180030a06050a012c841097a296c007805900ce008c28186eb004e003c25e8a5b00ce016401185030dd6132427d800303b6037c10586d70a96009424b80ed011e01fc60c402589f6127c11480dd04fd008e06f8047043e03941158175055a1c7a007c01f0992016425e80df00ce065434b8465008e012411880130f46028c00780230066076c3e4819b10822f943df81bf0119008e25e801f0d2e012411880a300b2037c02387a3093e04d4156846500ca132403383311aee03740748025035e152c2ee809d01a5007e2648059097a007c34b80490462008c3dc800e804712f402c801f00ce1a5c02380270992065419881fd093a008c0ed852f016d009e06f87a2804708c4024849f01aa1ee4015401f897a132402c80670662007c30186070c16125424b808908f608c423c802314b6076c281802915ee0174013893f00ee210418f8138805304740764027897a0cc403380590992007c30186070c16125424b8089046211e40118af700ba10ec49f8967023e0c7c36b823d11c5008e0118af700ba24fc18f8029194e2aac7638d5d1a2200dc06d401f8992019c198801f0c8213ec24c80270046015c2f64027816a076a00fc4bd0992019c03e8043004e296c0ed80b903fa066c24e8841005600440c685030302007c15081a28057) (q (ReplayFast.packedGroup 3 0xd4029800f00110016003800b01c638a409e8019166a18ac002801111ca25b44b5809f129d001609e882b10c221343e881db03ee00140534011800200d40668263000e38ac381870d0e1e003c0a284690102186c2fb853503fd003e00080350166022a006c001006a000c09e8993000e006459a8265141e217c4b48ebf0c2a03347158099013602ac3818b530e1e1b7c057804d1f1e051473b862104a5002e005800d000e04f400a800f002e22f2007c0010982051401a84690cbe231404a8010801700340038003001e002c00a8a79000213040a2803502123cc43b4877d0036274c502892f1405006e32f8ef713b2) (ReplayFast.packedGroup 2 0x1301be00040718035000604f400280071182006459a80cf10be002c4b44007827a0004084803500322cd42d3800700122184005896a800f00042d38007006a218c4b6800b84c603ac00781448013000429a80190b4e2cd453d8008800b002c0b38e29001a042400240098002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34637 : (runProg 6 (evenMask 217) (s34637,get4 s34637 0) p34637).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h32 h64 h79 h82 h84 h96 h108 h112 h116 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s34637 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4499,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1046,Z1046⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6846 u116 116),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2958 121),Z7578,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4894,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1288,Z6036,Z1288,Z1288⟩,⟨(R u121 Z2125 121),Z6965,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,Z7736,Z3353,Z3353⟩⟩,⟨⟨Z509,(R Z5278 u112 112),Z509,Z509⟩,⟨Z1495,Z6408,Z1495,Z1495⟩,⟨Z2401,Z7131,Z2401,Z2401⟩,Z3550⟩,⟨⟨(R Z699 u80 80),Z5499,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1760,Z6719,Z1760,Z1760⟩,⟨Z2658,(R (R Z7318 u82 82) u116 116),Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5692 u112 112),Z1088,Z1088⟩,⟨Z1960,Z6866,Z1960,Z1960⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7612,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4957,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1349,Z6120,Z1349,Z1349⟩,⟨Z2189,Z7002,Z2189,Z2189⟩,⟨Z3412,Z7760,Z3412,Z3412⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z5344 u32 32) u96 96),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6476,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2440 79),Z7158,(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3595⟩,⟨⟨(R (R u16 (R Z782 u15 15) 16) u32 32),Z5538,(R (R u16 (R Z782 u15 15) 16) u32 32),(R (R u16 (R Z782 u15 15) 16) u32 32)⟩,⟨Z1790,(R Z6746 u116 116),Z1790,Z1790⟩,⟨(R (R Z2744 u54 54) u61 61),Z7372,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4794,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z5801 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z6891,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3207 126),Z7653,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4986 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,Z6208,Z1387,Z1387⟩,⟨(R u124 (R u108 Z2276 108) 124),Z7043,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3449,(R Z7785 u116 116),Z3449,Z3449⟩⟩,⟨⟨Z605,Z5389,Z605,Z605⟩,⟨(R u65 Z1692 65),(R Z6564 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7221,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3647⟩,⟨⟨(R Z885 u20 20),(R (R Z5590 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,(R Z6777 u116 116),Z1831,Z1831⟩,⟨(R u126 Z2816 126),(R Z7505 u82 82),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3841⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4834 u32 32) u96 96),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1235,Z5960,Z1235,Z1235⟩,⟨(R Z2056 u56 56),(R Z6918 u82 82),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3317,Z7702,Z3317,Z3317⟩⟩,⟨⟨Z478,Z5198,Z478,Z478⟩,⟨(R u124 (R u84 Z1435 84) 124),Z6284,(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,⟨Z2330,(R Z7084 u82 82),Z2330,Z2330⟩,⟨Z3501,Z7822,Z3501,Z3501⟩⟩,⟨⟨(R u79 Z641 79),(R (R Z5434 u32 32) u96 96),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1736,Z6644,Z1736,Z1736⟩,⟨(R (R Z2607 u116 116) u122 122),Z7266,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3690⟩,⟨⟨(R u84 Z1002 84),(R (R Z5611 u32 32) u96 96),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z6816 u116 116),Z1871,Z1871⟩,⟨(R u120 Z2908 120),(R Z7540 u82 82),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R Z4319 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4595 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1054,(R (R Z5639 u32 32) u96 96),Z1054,Z1054⟩,⟨Z1931,Z6850,Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z7590,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4924 u32 32) u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6056,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2136,Z6976,Z2136,Z2136⟩,⟨Z3372,Z7742,Z3372,Z3372⟩⟩,⟨⟨(R Z518 u15 15),(R Z5297 u112 112),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1499,Z6424,Z1499,Z1499⟩,⟨Z2406,Z7138,Z2406,Z2406⟩,Z3568⟩,⟨⟨Z703,(R (R Z5511 u32 32) u96 96),Z703,Z703⟩,⟨Z1764,Z6725,Z1764,Z1764⟩,⟨(R Z2663 u116 116),Z7337,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4769,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,(R Z5732 u112 112),Z1105,Z1105⟩,⟨Z1965,Z6871,Z1965,Z1965⟩,⟨(R u121 Z3057 121),Z7618,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R Z4966 u32 32) u96 96),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1358,Z6144,Z1358,Z1358⟩,⟨(R Z2213 u44 44),Z7009,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3422,Z7769,Z3422,Z3422⟩⟩,⟨⟨Z574,(R (R Z5348 u32 32) u96 96),Z574,Z574⟩,⟨(R u79 Z1591 79),Z6496,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u64 Z2462 64),(R Z7165 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3609⟩,⟨⟨(R u1 Z817 1),Z5560,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1814 u67 67) u103 103),Z6755,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2766,(R Z7381 u116 116),Z2766,Z2766⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4803,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5818 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z6895,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3211,Z7661,Z3211,Z3211⟩⟩,⟨⟨Z453,Z5001,Z453,Z453⟩,⟨Z1391,(R Z6228 u116 116),Z1391,Z1391⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z7051 u116 116),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3469,(R Z7796 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z620 u15 15),Z5404,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1700 65),Z6580,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7239,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3656⟩,⟨⟨Z928,(R (R Z5594 u32 32) u96 96),Z928,Z928⟩,⟨(R Z1844 u44 44),(R Z6798 u82 82),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2837,(R Z7513 u82 82),Z2837,Z2837⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1250 57),Z5980,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2086 57),Z6923,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,Z7707,Z3321,Z3321⟩⟩,⟨⟨Z484,(R (R Z5235 u32 32) u96 96),Z484,Z484⟩,⟨Z1461,(R Z6356 u82 82),Z1461,Z1461⟩,⟨Z2342,(R Z7092 u82 82),Z2342,Z2342⟩,⟨Z3517,Z7831,Z3517,Z3517⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z5438 u32 32) u96 96),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1744,Z6664,Z1744,Z1744⟩,⟨(R (R (R Z2612 u82 82) u116 116) u122 122),Z7273,(R (R (R Z2612 u82 82) u116 116) u122 122),(R (R (R Z2612 u82 82) u116 116) u122 122)⟩,Z3707⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R Z5617 u32 32) u96 96),(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1885,Z6823,Z1885,Z1885⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7546 u82 82),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,(R (R Z4371 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4735,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5649 u32 32) u96 96),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6855,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3029 57),(R Z7595 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4939 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1326,Z6076,Z1326,Z1326⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6981,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3378,Z7749,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z538 79),Z5319,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u126 Z1544 126),(R Z6444 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2413,(R Z7143 u116 116),Z2413,Z2413⟩,Z3574⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5515 u32 32) u96 96),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1771,Z6735,Z1771,Z1771⟩,⟨(R (R (R Z2688 u20 20) u56 56) u60 60),Z7346,(R (R (R Z2688 u20 20) u56 56) u60 60),(R (R (R Z2688 u20 20) u56 56) u60 60)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,(R Z5773 u112 112),Z1118,Z1118⟩,⟨Z1971,(R Z6876 u116 116),Z1971,Z1971⟩,⟨(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R Z7630 u116 116),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u116 116) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4975,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1365,Z6172,Z1365,Z1365⟩,⟨(R u108 Z2220 108),Z7016,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3428,(R Z7774 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u108 Z581 108),Z5362,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6512,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2507,(R Z7186 u116 116),Z2507,Z2507⟩,Z3620⟩,⟨⟨(R u65 Z853 65),(R Z5571 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1818,Z6759,Z1818,Z1818⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7387,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,Z3821⟩⟩,⟨⟨⟨Z141,(R (R Z4826 u32 32) u96 96),Z141,Z141⟩,⟨(R u7 Z1149 7),Z5831,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,Z6900,Z2030,Z2030⟩,⟨Z3231,Z7673,Z3231,Z3231⟩⟩,⟨⟨Z461,Z5016,Z461,Z461⟩,⟨Z1397,Z6248,Z1397,Z1397⟩,⟨Z2308,Z7058,Z2308,Z2308⟩,⟨Z3473,(R Z7801 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R u79 Z626 79),Z5420,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1712,Z6600,Z1712,Z1712⟩,⟨Z2556,Z7250,Z2556,Z2556⟩,Z3666⟩,⟨⟨(R Z941 u20 20),(R (R Z5600 u32 32) u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u108 Z1849 108),(R Z6803 u82 82),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2850 u56 56),(R Z7525 u82 82),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z3997 u32 32) u96 96)⟩⟩,⟨⟨⟨Z265,Z4875,Z265,Z265⟩,⟨(R u121 Z1270 121),Z6000,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2097 57),Z6927,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3325,(R Z7716 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z488,(R (R Z5239 u32 32) u96 96),Z488,Z488⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6372 u82 82),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2347,Z7107,Z2347,Z2347⟩,⟨Z3524,(R Z7846 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5455,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1751,(R Z6684 u116 116),Z1751,Z1751⟩,⟨Z2623,Z7278,Z2623,Z2623⟩,Z3713⟩,⟨⟨Z1023,(R (R Z5621 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1895,Z6832,Z1895,Z1895⟩,⟨(R u57 Z2945 57),(R Z7552 u82 82),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4441 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4740,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,(R Z5673 u112 112),Z1076,Z1076⟩,⟨Z1954,Z6860,Z1954,Z1954⟩,⟨(R u57 Z3033 57),Z7599,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4952,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1339 u82 82) u122 122),Z6100,(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,⟨(R u108 Z2173 108),(R Z6990 u116 116),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3385,Z7754,Z3385,Z3385⟩⟩,⟨⟨Z548,(R (R Z5340 u32 32) u96 96),Z548,Z548⟩,⟨Z1553,Z6460,Z1553,Z1553⟩,⟨(R Z2425 u15 15),Z7149,(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3585⟩,⟨⟨(R (R u79 Z754 79) u80 80),Z5524,(R (R u79 Z754 79) u80 80),(R (R u79 Z754 79) u80 80)⟩,⟨Z1782,Z6741,Z1782,Z1782⟩,⟨Z2735,Z7357,Z2735,Z2735⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4784,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1126,Z5792,Z1126,Z1126⟩,⟨Z1975,(R Z6887 u82 82),Z1975,Z1975⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7641 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4982 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,Z6192,Z1377,Z1377⟩,⟨Z2241,Z7024,Z2241,Z2241⟩,⟨Z3443,(R Z7780 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R u108 Z588 108),Z5377,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1668 1),Z6536,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2518 57),(R Z7209 u82 82),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3641⟩,⟨⟨Z869,Z5583,Z869,Z869⟩,⟨Z1824,Z6771,Z1824,Z1824⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7492 u82 82),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3833⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4830 u32 32) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5842 u112 112),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2052,Z6906,Z2052,Z2052⟩,⟨(R Z3259 u128 128),(R Z7680 u116 116),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z469,(R Z5037 u112 112),Z469,Z469⟩,⟨(R u124 Z1424 124),Z6264,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7062,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3493,(R Z7815 u116 116),Z3493,Z3493⟩⟩,⟨⟨Z632,Z5430,Z632,Z632⟩,⟨Z1729,Z6620,Z1729,Z1729⟩,⟨(R (R Z2581 u54 54) u58 58),Z7259,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R u84 Z947 84),(R (R Z5607 u32 32) u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1857,Z6811,Z1857,Z1857⟩,⟨(R u120 Z2856 120),(R Z7532 u82 82),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4207⟩⟩,⟨⟨⟨Z270,(R Z4884 u112 112),Z270,Z270⟩,⟨(R u121 Z1277 121),Z6020,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R Z6952 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3331,(R Z7725 u116 116),Z3331,Z3331⟩⟩,⟨⟨Z492,(R (R Z5246 u32 32) u96 96),Z492,Z492⟩,⟨Z1479,(R Z6392 u82 82),Z1479,Z1479⟩,⟨(R u126 Z2391 126),Z7119,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩,⟨⟨Z686,Z5483,Z686,Z686⟩,⟨Z1756,(R Z6712 u116 116),Z1756,Z1756⟩,⟨Z2651,(R Z7285 u116 116),Z2651,Z2651⟩,Z3719⟩,⟨⟨Z1036,(R (R Z5627 u32 32) u96 96),Z1036,Z1036⟩,⟨Z1914,Z6840,Z1914,Z1914⟩,⟨(R u121 Z2954 121),(R (R Z7559 u82 82) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4453 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4531,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1047,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1047,Z1047⟩,⟨Z1924,Z6847,Z1924,Z1924⟩,⟨(R u121 Z2959 121),Z7582,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4897,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1296,Z6040,Z1296,Z1296⟩,⟨(R u121 Z2126 121),Z6973,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,Z7738,Z3355,Z3355⟩⟩,⟨⟨(R Z514 u15 15),Z5284,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1496,Z6412,Z1496,Z1496⟩,⟨Z2402,Z7132,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R Z700 u80 80),Z5502,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1761,Z6720,Z1761,Z1761⟩,⟨(R Z2660 u116 116),Z7322,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4747,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5698,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1961,(R Z6867 u116 116),Z1961,Z1961⟩,⟨(R u124 (R u121 Z3048 121) 124),Z7613,(R u124 (R u121 Z3048 121) 124),(R u124 (R u121 Z3048 121) 124)⟩⟩,⟨⟨(R u7 Z340 7),Z4958,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1350,Z6124,Z1350,Z1350⟩,⟨Z2207,Z7003,Z2207,Z2207⟩,⟨Z3413,(R Z7761 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u16 Z558 16),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u16 Z558 16),(R u16 Z558 16)⟩,⟨(R (R Z1577 u15 15) u32 32),Z6484,(R (R Z1577 u15 15) u32 32),(R (R Z1577 u15 15) u32 32)⟩,⟨(R u79 Z2443 79),Z7160,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3596⟩,⟨⟨(R (R u16 (R Z783 u15 15) 16) u32 32),Z5551,(R (R u16 (R Z783 u15 15) 16) u32 32),(R (R u16 (R Z783 u15 15) 16) u32 32)⟩,⟨Z1791,Z6752,Z1791,Z1791⟩,⟨Z2757,(R Z7375 u116 116),Z2757,Z2757⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4795,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z5806,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z6892,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3208 126),Z7654,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z436,(R (R Z4987 u32 32) u96 96),Z436,Z436⟩,⟨Z1388,Z6212,Z1388,Z1388⟩,⟨(R u124 (R u108 Z2278 108) 124),Z7044,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3451,Z7786,Z3451,Z3451⟩⟩,⟨⟨Z606,(R Z5390 u112 112),Z606,Z606⟩,⟨(R u65 Z1694 65),Z6568,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7227,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3649⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5591 u32 32) u96 96) u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1834,(R Z6793 u82 82),Z1834,Z1834⟩,⟨(R u126 Z2818 126),(R Z7506 u82 82),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R (R Z4837 u32 32) u96 96),(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R u57 Z1239 57),Z5964,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2068 120),Z6919,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3318,(R Z7703 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z479,Z5204,Z479,Z479⟩,⟨(R u124 Z1436 124),(R Z6288 u116 116),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2332,(R Z7086 u82 82),Z2332,Z2332⟩,⟨Z3503,Z7824,Z3503,Z3503⟩⟩,⟨⟨Z644,(R (R Z5435 u32 32) u96 96),Z644,Z644⟩,⟨Z1738,(R Z6648 u116 116),Z1738,Z1738⟩,⟨(R (R (R Z2608 u82 82) u116 116) u122 122),Z7267,(R (R (R Z2608 u82 82) u116 116) u122 122),(R (R (R Z2608 u82 82) u116 116) u122 122)⟩,Z3691⟩,⟨⟨(R u84 Z1004 84),(R (R Z5612 u32 32) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1873,Z6817,Z1873,Z1873⟩,⟨(R u120 Z2914 120),(R Z7541 u82 82),(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z4337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4679,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1058,(R (R Z5642 u32 32) u96 96),Z1058,Z1058⟩,⟨Z1937,Z6851,Z1937,Z1937⟩,⟨(R u121 Z2963 121),Z7591,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4925,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1312 u58 58),Z6060,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6977,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3373,Z7743,Z3373,Z3373⟩⟩,⟨⟨(R Z519 u15 15),Z5302,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u126 Z1533 126),Z6428,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2407,Z7139,Z2407,Z2407⟩,Z3569⟩,⟨⟨(R Z704 u80 80),(R (R Z5512 u32 32) u96 96),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1765,Z6726,Z1765,Z1765⟩,⟨(R Z2664 u116 116),Z7338,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4771 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1110,(R Z5734 u112 112),Z1110,Z1110⟩,⟨Z1966,(R Z6872 u116 116),Z1966,Z1966⟩,⟨(R u121 Z3058 121),Z7620,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4967,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1361,Z6148,Z1361,Z1361⟩,⟨(R Z2214 u44 44),Z7010,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3424,Z7770,Z3424,Z3424⟩⟩,⟨⟨Z575,(R (R Z5351 u32 32) u96 96),Z575,Z575⟩,⟨Z1592,Z6500,Z1592,Z1592⟩,⟨(R u16 Z2463 16),(R Z7170 u116 116),(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3610⟩,⟨⟨(R u1 Z823 1),Z5561,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u67 67),Z6756,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2767,Z7383,Z2767,Z2767⟩,Z3808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4809,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5822 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z6896,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u64 Z3219 64),Z7667,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z454,Z5012,Z454,Z454⟩,⟨Z1392,Z6232,Z1392,Z1392⟩,⟨(R u124 (R u108 Z2288 108) 124),(R Z7054 u82 82),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3470,Z7797,Z3470,Z3470⟩⟩,⟨⟨(R Z621 u15 15),Z5408,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1701 65),Z6584,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7242,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3661⟩,⟨⟨Z935,(R (R Z5597 u32 32) u96 96),Z935,Z935⟩,⟨Z1845,(R Z6799 u82 82),Z1845,Z1845⟩,⟨Z2839,(R Z7515 u82 82),Z2839,Z2839⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1254 57),Z5984,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2089 57),Z6924,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,(R Z7710 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z485,(R (R Z5236 u32 32) u96 96),Z485,Z485⟩,⟨Z1464,(R Z6360 u82 82),Z1464,Z1464⟩,⟨Z2344,Z7095,Z2344,Z2344⟩,⟨Z3519,Z7834,Z3519,Z3519⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z5439 u32 32) u96 96),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1746,(R Z6668 u116 116),Z1746,Z1746⟩,⟨Z2613,Z7275,Z2613,Z2613⟩,Z3708⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R (R Z5618 u32 32) u96 96) u112 112),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1888,Z6824,Z1888,Z1888⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7547 u82 82),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,(R (R Z4431 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4736,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5655,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6856,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3030 57),Z7596,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4940,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1336 u82 82) u122 122),Z6080,(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,⟨(R u108 Z2163 108),Z6983,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3380,Z7751,Z3380,Z3380⟩⟩,⟨⟨(R Z543 u67 67),(R Z5320 u112 112),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u126 Z1545 126),Z6448,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2415,Z7145,Z2415,Z2415⟩,Z3575⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5516 u32 32) u96 96),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1773,Z6736,Z1773,Z1773⟩,⟨(R (R Z2689 u20 20) u56 56),Z7347,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4777 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1123 u82 82),(R Z5789 u112 112),(R Z1123 u82 82),(R Z1123 u82 82)⟩,⟨Z1972,(R Z6881 u116 116),Z1972,Z1972⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7631,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4979 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R Z6180 u82 82),Z1370,Z1370⟩,⟨(R u108 Z2222 108),Z7017,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3430,Z7776,Z3430,Z3430⟩⟩,⟨⟨(R u108 Z582 108),(R Z5366 u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1659,Z6524,Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z7203 u82 82),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3632⟩,⟨⟨(R u65 Z854 65),Z5576,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,Z6761,Z1819,Z1819⟩,⟨(R u126 Z2803 126),(R Z7390 u116 116),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3823⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4827 u32 32) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1182,Z5834,Z1182,Z1182⟩,⟨Z2032,Z6901,Z2032,Z2032⟩,⟨Z3254,Z7675,Z3254,Z3254⟩⟩,⟨⟨Z462,Z5021,Z462,Z462⟩,⟨(R (R Z1415 u20 20) u32 32),Z6252,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2310,Z7059,Z2310,Z2310⟩,⟨Z3475,(R Z7806 u116 116),Z3475,Z3475⟩⟩,⟨⟨(R u79 Z628 79),Z5423,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1723,Z6604,Z1723,Z1723⟩,⟨Z2560,Z7251,Z2560,Z2560⟩,Z3670⟩,⟨⟨(R Z942 u20 20),(R (R (R Z5601 u32 32) u96 96) u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1851,(R (R Z6804 u82 82) u116 116),Z1851,Z1851⟩,⟨Z2851,(R Z7526 u82 82),Z2851,Z2851⟩,(R (R Z3999 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,(R Z4876 u112 112),Z267,Z267⟩,⟨(R u121 Z1271 121),Z6004,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2100 57),(R Z6930 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,Z7718,Z3326,Z3326⟩⟩,⟨⟨Z489,(R (R (R Z5240 u32 32) u96 96) u112 112),Z489,Z489⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6376 u82 82),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z7109,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3527,(R Z7852 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z683,(R Z5457 u112 112),Z683,Z683⟩,⟨Z1753,Z6688,Z1753,Z1753⟩,⟨Z2629,Z7280,Z2629,Z2629⟩,Z3715⟩,⟨⟨Z1025,(R (R Z5624 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1897,Z6833,Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z7554 u82 82),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4443 u32 32) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4741,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5679,Z1077,Z1077⟩,⟨Z1955,(R Z6861 u116 116),Z1955,Z1955⟩,⟨(R u57 Z3034 57),(R Z7603 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4953 u32 32) u96 96),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1341,Z6104,Z1341,Z1341⟩,⟨(R u108 Z2175 108),Z6995,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3386,Z7756,Z3386,Z3386⟩⟩,⟨⟨Z549,(R (R Z5341 u32 32) u96 96),Z549,Z549⟩,⟨Z1564,Z6464,Z1564,Z1564⟩,⟨(R Z2426 u15 15),Z7152,(R Z2426 u15 15),(R Z2426 u15 15)⟩,Z3586⟩,⟨⟨(R u16 Z771 16),Z5526,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1787,Z6742,Z1787,Z1787⟩,⟨(R (R Z2740 u54 54) u61 61),Z7364,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4786 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1127 u82 82),Z5795,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z1976,Z6888,Z1976,Z1976⟩,⟨(R u126 Z3197 126),Z7646,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4983 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,Z6196,Z1379,Z1379⟩,⟨(R u108 Z2270 108),(R Z7025 u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3445,Z7781,Z3445,Z3445⟩⟩,⟨⟨(R u108 Z592 108),Z5382,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u1 Z1672 1),Z6548,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2521 57),(R (R Z7213 u82 82) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3642⟩,⟨⟨Z873,(R (R Z5587 u32 32) u96 96),Z873,Z873⟩,⟨Z1825,Z6772,Z1825,Z1825⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z7494 u82 82),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3835⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R (R Z4831 u32 32) u96 96) u112 112),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R Z5846 u112 112),(R (R (R Z1207 u20 20) u32 32) u56 56),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩,⟨(R Z2053 u56 56),Z6909,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3260 u128 128),Z7691,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z472,(R Z5041 u112 112),Z472,Z472⟩,⟨(R u84 Z1428 84),Z6268,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7063,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3495,Z7818,Z3495,Z3495⟩⟩,⟨⟨Z635,(R (R Z5431 u32 32) u96 96),Z635,Z635⟩,⟨Z1730,Z6628,Z1730,Z1730⟩,⟨(R (R Z2582 u54 54) u58 58),Z7262,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3677⟩,⟨⟨(R u84 Z952 84),(R (R Z5608 u32 32) u96 96),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 Z1859 108),Z6812,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2862,(R Z7533 u82 82),Z2862,Z2862⟩,Z4211⟩⟩,⟨⟨⟨Z290,(R Z4888 u112 112),Z290,Z290⟩,⟨(R u121 Z1279 121),(R Z6024 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),(R Z6953 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z7733,Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z5261 u112 112),Z493,Z493⟩,⟨Z1481,(R (R Z6396 u82 82) u116 116),Z1481,Z1481⟩,⟨(R u126 Z2393 126),Z7122,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩,⟨⟨Z687,Z5484,Z687,Z687⟩,⟨Z1757,Z6713,Z1757,Z1757⟩,⟨Z2652,(R Z7290 u116 116),Z2652,Z2652⟩,Z3722⟩,⟨⟨Z1038,(R (R Z5628 u32 32) u96 96),Z1038,Z1038⟩,⟨(R (R Z1919 u69 69) u103 103),Z6841,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2955 121),(R (R Z7564 u82 82) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4455 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4539,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1048,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1048,Z1048⟩,⟨Z1925,Z6848,Z1925,Z1925⟩,⟨(R u121 Z2960 121),Z7588,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4900,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1302,(R Z6048 u82 82),Z1302,Z1302⟩,⟨(R u121 Z2128 121),Z6974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R Z7739 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z515 u15 15),(R Z5285 u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1497,Z6416,Z1497,Z1497⟩,⟨Z2403,(R Z7135 u116 116),Z2403,Z2403⟩,Z3564⟩,⟨⟨(R Z701 u80 80),(R (R Z5509 u32 32) u96 96),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1762,Z6723,Z1762,Z1762⟩,⟨(R Z2661 u116 116),Z7326,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3739⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4750,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5718 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1962,Z6868,Z1962,Z1962⟩,⟨(R u121 Z3055 121),Z7615,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4961,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1351,Z6128,Z1351,Z1351⟩,⟨(R Z2210 u44 44),Z7006,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3415,(R Z7766 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u16 Z563 16),(R (R Z5346 u32 32) u96 96),(R u16 Z563 16),(R u16 Z563 16)⟩,⟨(R (R Z1578 u15 15) u32 32),(R Z6488 u116 116),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R u79 Z2446 79),(R Z7161 u116 116),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3606⟩,⟨⟨Z811,(R Z5552 u112 112),Z811,Z811⟩,⟨Z1793,Z6753,Z1793,Z1793⟩,⟨Z2761,Z7377,Z2761,Z2761⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4800 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5810,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z6893,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3209 126),(R Z7658 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,(R (R Z4990 u32 32) u96 96),Z440,Z440⟩,⟨Z1389,Z6216,Z1389,Z1389⟩,⟨(R u124 (R u108 Z2282 108) 124),Z7047,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3454,(R Z7789 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z609,Z5396,Z609,Z609⟩,⟨(R u65 Z1695 65),Z6572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z7231,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3651⟩,⟨⟨(R Z888 u20 20),(R (R Z5592 u32 32) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1837,(R Z6794 u82 82),Z1837,Z1837⟩,⟨Z2825,(R Z7507 u82 82),Z2825,Z2825⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4838,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),Z5968,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z6920,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3319,Z7705,Z3319,Z3319⟩⟩,⟨⟨Z480,(R (R Z5209 u32 32) u96 96),Z480,Z480⟩,⟨(R u124 (R u84 Z1440 84) 124),Z6292,(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,⟨Z2336,(R Z7089 u82 82),Z2336,Z2336⟩,⟨Z3505,(R Z7825 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5436 u32 32) u96 96) u112 112),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1741,Z6652,Z1741,Z1741⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R Z7270 u116 116),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,Z3692⟩,⟨⟨(R u84 Z1013 84),(R (R Z5613 u32 32) u96 96),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1874,Z6818,Z1874,Z1874⟩,⟨(R u120 Z2920 120),(R Z7543 u82 82),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4343 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4691,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1067,(R (R Z5643 u32 32) u96 96),Z1067,Z1067⟩,⟨(R (R Z1945 u46 46) u54 54),Z6853,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u121 Z2964 121) u122 122),Z7592,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z4927,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6068,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6979,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3375,(R Z7746 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z525 79),(R (R Z5314 u32 32) u96 96),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u126 Z1535 126),Z6432,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2409,Z7140,Z2409,Z2409⟩,Z3570⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5513 u32 32) u96 96),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1767,Z6731,Z1767,Z1767⟩,⟨Z2665,Z7340,Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1112,Z5742,Z1112,Z1112⟩,⟨Z1968,Z6873,Z1968,Z1968⟩,⟨(R u121 Z3059 121),(R Z7621 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,Z4968,Z387,Z387⟩,⟨Z1363,Z6160,Z1363,Z1363⟩,⟨(R u108 Z2216 108),Z7011,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3425,Z7771,Z3425,Z3425⟩⟩,⟨⟨(R u108 Z576 108),(R Z5356 u112 112),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u79 Z1595 79),Z6504,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u64 (R u16 Z2464 16) 64),Z7177,(R u64 (R u16 Z2464 16) 64),(R u64 (R u16 Z2464 16) 64)⟩,Z3611⟩,⟨⟨(R u65 Z849 65),Z5562,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6757,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2769,Z7385,Z2769,Z2769⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4813 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),Z5827,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z6898,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u64 Z3220 64),Z7668,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z456,Z5013,Z456,Z456⟩,⟨Z1393,(R Z6240 u82 82),Z1393,Z1393⟩,⟨(R (R u108 Z2290 108) u112 112),Z7055,(R (R u108 Z2290 108) u112 112),(R (R u108 Z2290 108) u112 112)⟩,⟨Z3471,Z7798,Z3471,Z3471⟩⟩,⟨⟨(R Z623 u15 15),Z5414,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1703 65),Z6592,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z7248,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R Z938 u20 20),(R (R Z5598 u32 32) u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 Z1846 108),(R Z6800 u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2840,(R Z7516 u82 82),Z2840,Z2840⟩,Z3881⟩⟩,⟨⟨⟨Z247,Z4868,Z247,Z247⟩,⟨(R u121 Z1265 121),Z5988,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2091 57),Z6925,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,Z7712,Z3323,Z3323⟩⟩,⟨⟨Z486,(R (R Z5237 u32 32) u96 96),Z486,Z486⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6364 u82 82),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2345,Z7097,Z2345,Z2345⟩,⟨Z3521,(R Z7835 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z657,(R (R Z5442 u32 32) u96 96),Z657,Z657⟩,⟨Z1749,Z6672,Z1749,Z1749⟩,⟨Z2619,(R Z7276 u116 116),Z2619,Z2619⟩,Z3710⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R Z5619 u32 32) u96 96),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1893,(R Z6827 u116 116),Z1893,Z1893⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z7549 u82 82),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩,(R (R Z4435 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4738 u32 32) u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u69 69),(R Z5656 u112 112),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1951,Z6857,Z1951,Z1951⟩,⟨(R u57 Z3031 57),Z7597,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4946,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1337 u122 122),Z6092,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2164 108),Z6985,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3382,(R Z7752 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z546,Z5321,Z546,Z546⟩,⟨(R u126 Z1546 126),Z6452,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2418,Z7146,Z2418,Z2418⟩,Z3581⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5517 u32 32) u96 96),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1777,Z6737,Z1777,Z1777⟩,⟨(R (R (R Z2692 u20 20) u56 56) u60 60),Z7350,(R (R (R Z2692 u20 20) u56 56) u60 60),(R (R (R Z2692 u20 20) u56 56) u60 60)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4779,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1124 u82 82),Z5790,(R Z1124 u82 82),(R Z1124 u82 82)⟩,⟨Z1973,Z6884,Z1973,Z1973⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7636,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4980 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,Z6184,Z1372,Z1372⟩,⟨(R u108 Z2224 108),(R Z7020 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3433,Z7777,Z3433,Z3433⟩⟩,⟨⟨Z586,Z5369,Z586,Z586⟩,⟨(R u1 Z1663 1),(R Z6528 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z7204 u82 82),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3633⟩,⟨⟨(R u65 Z856 65),Z5577,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z6762 u116 116),Z1821,Z1821⟩,⟨(R u126 Z2806 126),(R Z7395 u116 116),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3824⟩⟩,⟨⟨⟨Z163,(R (R Z4828 u32 32) u96 96),Z163,Z163⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5838 u112 112),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2035,(R Z6903 u82 82),Z2035,Z2035⟩,⟨Z3257,(R Z7676 u116 116),Z3257,Z3257⟩⟩,⟨⟨Z464,Z5031,Z464,Z464⟩,⟨(R (R (R Z1419 u20 20) u32 32) u60 60),Z6256,(R (R (R Z1419 u20 20) u32 32) u60 60),(R (R (R Z1419 u20 20) u32 32) u60 60)⟩,⟨Z2313,Z7060,Z2313,Z2313⟩,⟨Z3489,Z7809,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z629 79),Z5426,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1724,Z6608,Z1724,Z1724⟩,⟨Z2570,Z7252,Z2570,Z2570⟩,Z3671⟩,⟨⟨Z943,(R (R Z5602 u32 32) u96 96),Z943,Z943⟩,⟨(R u108 Z1853 108),Z6808,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 Z2852 120),(R (R Z7529 u82 82) u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,Z4879,Z268,Z268⟩,⟨(R u121 Z1274 121),Z6008,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2112 121),(R Z6947 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3327,Z7720,Z3327,Z3327⟩⟩,⟨⟨Z490,(R (R Z5241 u32 32) u96 96),Z490,Z490⟩,⟨Z1476,(R Z6380 u82 82),Z1476,Z1476⟩,⟨(R u126 Z2382 126),Z7112,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨Z684,Z5463,Z684,Z684⟩,⟨Z1754,(R Z6704 u116 116),Z1754,Z1754⟩,⟨Z2632,(R Z7281 u116 116),Z2632,Z2632⟩,Z3716⟩,⟨⟨Z1027,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1027,Z1027⟩,⟨Z1902,(R Z6837 u116 116),Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R (R Z7555 u82 82) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4447 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4744 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,(R Z5680 u112 112),Z1079,Z1079⟩,⟨Z1957,Z6863,Z1957,Z1957⟩,⟨(R u124 (R u121 Z3045 121) 124),Z7604,(R u124 (R u121 Z3045 121) 124),(R u124 (R u121 Z3045 121) 124)⟩⟩,⟨⟨(R u7 Z337 7),Z4955,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1346,Z6108,Z1346,Z1346⟩,⟨(R u108 Z2177 108),Z6996,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3388,(R Z7757 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z5342 u32 32) u96 96),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1566,Z6468,Z1566,Z1566⟩,⟨(R Z2427 u15 15),Z7153,(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3589⟩,⟨⟨(R (R u16 (R Z779 u15 15) 16) u32 32),Z5528,(R (R u16 (R Z779 u15 15) 16) u32 32),(R (R u16 (R Z779 u15 15) 16) u32 32)⟩,⟨Z1788,Z6743,Z1788,Z1788⟩,⟨(R (R Z2741 u54 54) u61 61),Z7370,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4787,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u82 82),(R Z5796 u112 112),(R Z1128 u82 82),(R Z1128 u82 82)⟩,⟨(R u7 Z1981 7),Z6889,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3198 126),Z7647,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,Z6200,Z1381,Z1381⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z7029 u116 116),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3446,Z7782,Z3446,Z3446⟩⟩,⟨⟨(R Z593 u80 80),(R Z5383 u112 112),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u1 Z1675 1),Z6552,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2522 57),Z7217,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3644⟩,⟨⟨Z881,(R (R Z5588 u32 32) u96 96),Z881,Z881⟩,⟨Z1828,Z6773,Z1828,Z1828⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7495 u82 82),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3837⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4832 u32 32) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1208 u20 20) u32 32) u56 56),Z5859,(R (R (R Z1208 u20 20) u32 32) u56 56),(R (R (R Z1208 u20 20) u32 32) u56 56)⟩,⟨(R Z2054 u56 56),Z6911,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3261 u128 128),Z7692,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z473,Z5050,Z473,Z473⟩,⟨(R u124 (R u84 Z1429 84) 124),Z6272,(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,⟨Z2323,(R Z7066 u116 116),Z2323,Z2323⟩,⟨Z3498,Z7820,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z5432 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1734,Z6632,Z1734,Z1734⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7263 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3679⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5609 u32 32) u96 96),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 Z1862 108),Z6813,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2877 u87 87) u103 103),(R (R Z7537 u82 82) u116 116),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,Z4239⟩⟩,⟨⟨⟨Z291,Z4889,Z291,Z291⟩,⟨(R u121 Z1280 121),Z6028,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2121 121),(R (R Z6957 u82 82) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,Z7734,Z3351,Z3351⟩⟩,⟨⟨Z496,Z5267,Z496,Z496⟩,⟨Z1484,(R Z6400 u82 82),Z1484,Z1484⟩,⟨(R u126 Z2394 126),Z7129,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩,⟨⟨Z695,Z5487,Z695,Z695⟩,⟨Z1758,Z6715,Z1758,Z1758⟩,⟨Z2656,(R Z7311 u82 82),Z2656,Z2656⟩,Z3733⟩,⟨⟨Z1041,(R (R Z5631 u32 32) u96 96),Z1041,Z1041⟩,⟨(R (R Z1920 u69 69) u103 103),Z6842,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2956 121),Z7568,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4467 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4575,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R (R Z5638 u32 32) u96 96),Z1049,Z1049⟩,⟨Z1928,Z6849,Z1928,Z1928⟩,⟨(R u121 Z2961 121),Z7589,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4921,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6052,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2131,Z6975,Z2131,Z2131⟩,⟨Z3359,Z7741,Z3359,Z3359⟩⟩,⟨⟨(R Z516 u15 15),Z5291,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨Z1498,Z6420,Z1498,Z1498⟩,⟨Z2404,Z7137,Z2404,Z2404⟩,Z3566⟩,⟨⟨(R Z702 u80 80),(R (R Z5510 u32 32) u96 96),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1763,Z6724,Z1763,Z1763⟩,⟨(R Z2662 u116 116),Z7334,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨Z35,Z4768,Z35,Z35⟩,⟨Z1104,Z5724,Z1104,Z1104⟩,⟨Z1963,Z6869,Z1963,Z1963⟩,⟨(R u121 Z3056 121),(R Z7616 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4962,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1355,Z6136,Z1355,Z1355⟩,⟨(R Z2212 u44 44),(R Z7007 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3418,(R Z7768 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z570 u44 44),(R (R Z5347 u32 32) u96 96),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R Z1579 u15 15),Z6492,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R (R Z2448 u103 103) u112 112),Z7162,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,Z3608⟩,⟨⟨(R u1 Z814 1),(R Z5559 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u67 67) u103 103),Z6754,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2764,Z7378,Z2764,Z2764⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4802,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5817 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z6894,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u126 (R Z3210 u122 122) 126) u128 128),Z7660,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨Z452,Z4996,Z452,Z452⟩,⟨Z1390,Z6224,Z1390,Z1390⟩,⟨(R u108 Z2283 108),Z7048,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3458,(R Z7794 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z618,(R Z5402 u112 112),Z618,Z618⟩,⟨(R u65 Z1698 65),Z6576,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7232,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3653⟩,⟨⟨Z917,(R (R Z5593 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1839 u44 44),(R Z6795 u82 82),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2836,(R (R Z7510 u82 82) u116 116),Z2836,Z2836⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4842 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5976 u82 82),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6922,Z2083,Z2083⟩,⟨Z3320,Z7706,Z3320,Z3320⟩⟩,⟨⟨Z483,(R (R Z5222 u32 32) u96 96),Z483,Z483⟩,⟨Z1447,(R Z6352 u82 82),Z1447,Z1447⟩,⟨Z2339,(R Z7090 u82 82),Z2339,Z2339⟩,⟨Z3506,(R Z7830 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z652,(R (R Z5437 u32 32) u96 96),Z652,Z652⟩,⟨Z1743,Z6656,Z1743,Z1743⟩,⟨(R (R Z2611 u82 82) u122 122),Z7272,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3696⟩,⟨⟨(R u84 (R Z1017 u82 82) 84),(R (R Z5616 u32 32) u96 96),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1879,Z6822,Z1879,Z1879⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R Z7544 u82 82) u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,(R (R Z4369 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4734,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5646 u32 32) u96 96),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6854 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3018,Z7594,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),Z4937,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6072,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6980 u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3376,Z7748,Z3376,Z3376⟩⟩,⟨⟨(R u79 Z526 79),Z5317,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u126 Z1536 126),Z6440,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2412,Z7142,Z2412,Z2412⟩,Z3572⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1770,Z6732,Z1770,Z1770⟩,⟨Z2669,Z7344,Z2669,Z2669⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1116,Z5749,Z1116,Z1116⟩,⟨Z1969,Z6875,Z1969,Z1969⟩,⟨(R u124 (R u108 Z3107 108) 124),(R Z7625 u116 116),(R u124 (R u108 Z3107 108) 124),(R u124 (R u108 Z3107 108) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4971,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,Z6168,Z1364,Z1364⟩,⟨(R u108 Z2219 108),(R Z7014 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3427,Z7773,Z3427,Z3427⟩⟩,⟨⟨Z580,Z5359,Z580,Z580⟩,⟨(R u79 Z1598 79),Z6508,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u64 (R u16 Z2474 16) 64),Z7182,(R u64 (R u16 Z2474 16) 64),(R u64 (R u16 Z2474 16) 64)⟩,Z3613⟩,⟨⟨(R u65 Z851 65),Z5565,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6758,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2770,(R Z7386 u116 116),Z2770,Z2770⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),Z5828,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),(R Z6899 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u64 Z3221 64),(R Z7671 u116 116),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z459,Z5015,Z459,Z459⟩,⟨Z1394,Z6244,Z1394,Z1394⟩,⟨Z2295,Z7057,Z2295,Z2295⟩,⟨Z3472,Z7800,Z3472,Z3472⟩⟩,⟨⟨(R Z625 u15 15),(R (R Z5418 u32 32) u96 96),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1704 65),(R Z6596 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7249,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3665⟩,⟨⟨(R Z940 u20 20),(R (R Z5599 u32 32) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,(R Z6801 u82 82),Z1848,Z1848⟩,⟨(R Z2849 u56 56),(R (R Z7520 u82 82) u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3975⟩⟩,⟨⟨⟨Z262,(R Z4869 u112 112),Z262,Z262⟩,⟨(R u121 Z1268 121),Z5996,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6926,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,Z7713,Z3324,Z3324⟩⟩,⟨⟨Z487,(R (R Z5238 u32 32) u96 96),Z487,Z487⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6368 u82 82),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2346,Z7101,Z2346,Z2346⟩,⟨Z3522,Z7841,Z3522,Z3522⟩⟩,⟨⟨(R u16 Z663 16),Z5450,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1750,Z6680,Z1750,Z1750⟩,⟨Z2620,Z7277,Z2620,Z2620⟩,Z3712⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R Z5620 u32 32) u96 96),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1894,Z6830,Z1894,Z1894⟩,⟨(R u57 Z2939 57),(R (R Z7550 u82 82) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4439 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5672,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1952,Z6858,Z1952,Z1952⟩,⟨(R u57 Z3032 57),Z7598,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4947,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R Z1338 u82 82) u122 122),(R Z6096 u116 116),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R u108 Z2166 108),Z6986,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3384,Z7753,Z3384,Z3384⟩⟩,⟨⟨(R u16 Z547 16),(R (R Z5327 u32 32) u96 96),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1547 u96 96),Z6456,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R Z2423 u15 15),Z7147,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3583⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5520 u32 32) u96 96),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1779,Z6738,Z1779,Z1779⟩,⟨Z2719,Z7356,Z2719,Z2719⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4783,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1125 u82 82),Z5791,(R Z1125 u82 82),(R Z1125 u82 82)⟩,⟨Z1974,Z6885,Z1974,Z1974⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7637,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4981 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z6188,Z1373,Z1373⟩,⟨(R u108 Z2225 108),Z7022,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3441,Z7779,Z3441,Z3441⟩⟩,⟨⟨(R u108 Z587 108),Z5376,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1666 1),Z6532,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z7207 u82 82),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3635⟩,⟨⟨(R Z859 u82 82),Z5580,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1822,Z6766,Z1822,Z1822⟩,⟨(R u126 Z2807 126),(R Z7491 u82 82),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3830⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4829 u32 32) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5839 u112 112),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2041,Z6905,Z2041,Z2041⟩,⟨(R Z3258 u128 128),Z7677,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z467,Z5035,Z467,Z467⟩,⟨(R u84 Z1422 84),Z6260,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7061,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3491,(R Z7810 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z631,Z5427,Z631,Z631⟩,⟨Z1726,Z6612,Z1726,Z1726⟩,⟨Z2576,(R Z7255 u116 116),Z2576,Z2576⟩,Z3674⟩,⟨⟨(R u84 Z945 84),(R (R Z5604 u32 32) u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 Z1855 108),Z6809,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2853 120),(R Z7531 u82 82),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R (R Z4203 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,Z4882,Z269,Z269⟩,⟨(R u121 Z1276 121),Z6012,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z6950 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R Z7721 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z491,(R (R Z5243 u32 32) u96 96),Z491,Z491⟩,⟨Z1478,(R Z6384 u82 82),Z1478,Z1478⟩,⟨(R u126 Z2384 126),(R Z7116 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3533⟩,⟨⟨Z685,(R Z5481 u112 112),Z685,Z685⟩,⟨Z1755,Z6708,Z1755,Z1755⟩,⟨Z2634,Z7282,Z2634,Z2634⟩,Z3718⟩,⟨⟨Z1032,(R (R Z5626 u32 32) u96 96),Z1032,Z1032⟩,⟨Z1905,Z6839,Z1905,Z1905⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7556 u82 82),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4451 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4745,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5686,Z1082,Z1082⟩,⟨Z1959,Z6864,Z1959,Z1959⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7606,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩⟩,⟨⟨(R u7 Z338 7),Z4956,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1347,(R Z6116 u82 82),Z1347,Z1347⟩,⟨(R Z2187 u122 122),Z7001,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3390,Z7758,Z3390,Z3390⟩⟩,⟨⟨(R u16 Z552 16),(R (R Z5343 u32 32) u96 96),(R u16 Z552 16),(R u16 Z552 16)⟩,⟨Z1568,Z6472,Z1568,Z1568⟩,⟨Z2439,(R Z7156 u116 116),Z2439,Z2439⟩,Z3593⟩,⟨⟨(R u16 (R Z780 u15 15) 16),Z5534,(R u16 (R Z780 u15 15) 16),(R u16 (R Z780 u15 15) 16)⟩,⟨Z1789,Z6745,Z1789,Z1789⟩,⟨(R (R Z2743 u54 54) u61 61),Z7371,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),(R Z5797 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z6890,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3199 126),Z7652,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4985 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z6204,Z1384,Z1384⟩,⟨(R u108 Z2272 108),Z7042,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3447,Z7784,Z3447,Z3447⟩⟩,⟨⟨Z599,Z5386,Z599,Z599⟩,⟨(R u65 Z1689 65),Z6560,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7220,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3645⟩,⟨⟨Z882,(R (R Z5589 u32 32) u96 96),Z882,Z882⟩,⟨Z1830,Z6774,Z1830,Z1830⟩,⟨(R u126 Z2815 126),(R Z7496 u82 82),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3840⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4833 u32 32) u96 96),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5956,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R Z2055 u56 56),Z6912,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7699,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z476,(R (R Z5195 u32 32) u96 96),Z476,Z476⟩,⟨(R u124 Z1430 124),Z6276,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2326,(R Z7083 u82 82),Z2326,Z2326⟩,⟨Z3500,(R Z7821 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z5433 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1735,Z6636,Z1735,Z1735⟩,⟨(R (R Z2586 u54 54) u58 58),Z7265,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u84 Z1001 84),(R (R (R Z5610 u32 32) u96 96) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1867 u116 116),Z6815,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2907 120),(R Z7539 u82 82),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R Z4263 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,Z4890,Z293,Z293⟩,⟨Z1282,Z6032,Z1282,Z1282⟩,⟨(R u121 Z2123 121),Z6961,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z7735,Z3352,Z3352⟩⟩,⟨⟨Z503,Z5268,Z503,Z503⟩,⟨Z1485,Z6404,Z1485,Z1485⟩,⟨(R Z2396 u112 112),Z7130,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3548⟩,⟨⟨Z696,(R Z5488 u112 112),Z696,Z696⟩,⟨Z1759,(R Z6717 u82 82),Z1759,Z1759⟩,⟨Z2657,(R Z7314 u82 82),Z2657,Z2657⟩,Z3735⟩,⟨⟨Z1044,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1044,Z1044⟩,⟨(R (R Z1921 u69 69) u103 103),Z6843,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2957 121),Z7572,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34637 ok34637)
