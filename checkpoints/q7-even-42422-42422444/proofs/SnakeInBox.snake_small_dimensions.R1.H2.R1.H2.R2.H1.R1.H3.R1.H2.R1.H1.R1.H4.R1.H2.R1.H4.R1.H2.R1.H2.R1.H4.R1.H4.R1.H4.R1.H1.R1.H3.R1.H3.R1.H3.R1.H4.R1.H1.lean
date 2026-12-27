import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s21208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 13690830920) (lf 155653) (lf 155653)) (node (lf 12819226791) (lf 1103500665089097736) (lf 12819226791) (lf 12819226791)) (node (lf 9076798001593970114710) (lf 8191147084731138834454) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293463)) (node (node (lf 352267) (lf 94566456492076) (lf 352267) (lf 352267)) (node (lf 16711622839) (lf 1130496976098770982) (lf 16711622839) (lf 16711622839)) (node (lf 1603336999258325028) (lf 8560181054193896308774) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424599)) (node (node (lf 14563860629) (lf 1026920779055136822) (lf 14563860629) (lf 14563860629)) (node (lf 97926681079912863791333380) (lf 7231790284410349322248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1957999) (lf 15301959780)) (node (node (lf 56628540137507) (lf 9150611997831264501844) (lf 56628540137507) (lf 56628540137507)) (node (lf 13758931085) (lf 7305703363693911605260) (lf 13758931085) (lf 13758931085)) (lf 16577781975) (lf 12214255644))) (node (node (node (lf 1138823) (lf 131955623329876) (lf 1138823) (lf 1138823)) (node (lf 3691421747) (lf 1130512367516958732) (lf 3691421747) (lf 3691421747)) (node (lf 1794139) (lf 8560181045397803286550) (lf 1794139) (lf 1794139)) (lf 3260715)) (node (node (lf 918828891447050372) (lf 918833285130944564) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150620029098) (lf 1130531061228175402) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407277777063) (lf 7969885249331675054128) (lf 131407277777063) (lf 131407277777063)) (lf 3359079)) (node (node (lf 50029725442067) (lf 8855473085556978401338) (lf 50029725442067) (lf 50029725442067)) (node (lf 98531217821735768159698950) (lf 6789149491433807593480) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1080995317913796814) (lf 837769590141796359)) (node (node (lf 102816082665643) (lf 1117012562409160794) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 7231799298206673846292) (lf 16040714443) (lf 16040714443)) (lf 2056381) (lf 1053942375476805660))) (node (node (node (lf 1409392645) (lf 1032288) (lf 1409392645) (lf 1409392645)) (node (lf 1387139475112755220) (lf 1130488178931875862) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510666338508) (lf 8191183115727181119514) (lf 121510666338508) (lf 121510666338508)) (lf 3309881)) (node (node (lf 3288473613) (lf 981883681256456244) (lf 3288473613) (lf 3288473613)) (node (lf 12819325103) (lf 1130511271360757822) (lf 12819325103) (lf 12819325103)) (node (lf 66527500738633) (lf 8781541992974418231352) (lf 66527500738633) (lf 66527500738633)) (lf 3252619)) (node (node (lf 6375596059) (lf 1080981565829988424) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 8560117987306438590472) (lf 1663051) (lf 1663051)) (lf 1666396739890462770) (lf 963886877550231636)) (node (node (lf 97318390292645) (lf 1080992560946430048) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916691) (lf 7969822183543728963604) (lf 14295916691) (lf 14295916691)) (lf 925793) (lf 128651317035036))) (node (node (node (lf 188423) (lf 9150395803058917769260) (lf 188423) (lf 188423)) (node (lf 7010591510958326464662) (lf 1130504671874973722) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859683) (lf 7305766427282834440228) (lf 1859683) (lf 1859683)) (lf 3490121)) (node (node (lf 10182836931262867980292) (lf 8043618185729653817398) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 5033746499) (lf 1130534361642156102) (lf 5033746499) (lf 5033746499)) (node (lf 131407411765419) (lf 8560262135479863541828) (lf 131407411765419) (lf 131407411765419)) (lf 12080734260)) (node (node (lf 15235113123) (lf 1026932871938179148) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 6789077436038792790028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 9224480056518695862450) (lf 119855828156506)) (node (node (lf 3288719399) (lf 1103464381204840456) (lf 3288719399) (lf 3288719399)) (node (lf 9003002018649834291348) (lf 8191048005539336503318) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195149) (lf 12080382004)))) (node (node (node (node (lf 155659) (lf 15435874376) (lf 155659) (lf 155659)) (node (lf 1450033) (lf 1130534357481406472) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 7453313350578433622038) (lf 66526426882133) (lf 66526426882133)) (lf 3490077)) (node (node (lf 1400971) (lf 9150620983040286703660) (lf 1400971) (lf 1400971)) (node (lf 16711622837) (lf 1130512369261789222) (lf 16711622837) (lf 16711622837)) (node (lf 128108474179749) (lf 7231952432688632627242) (lf 128108474179749) (lf 128108474179749)) (lf 3440987)) (node (node (lf 12416376969) (lf 1116992771602710582) (lf 12416376969) (lf 12416376969)) (node (lf 117111747289221) (lf 6272568599774962565128) (lf 117111747289221) (lf 117111747289221)) (lf 69826438324327) (lf 15704612970)) (node (node (lf 10847144912193109417990) (lf 1117009264277127252) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 7969822179145682452492) (lf 5302214727) (lf 5302214727)) (lf 8121032793) (lf 15704342556))) (node (node (node (lf 1204363) (lf 14362083414) (lf 1204363) (lf 1204363)) (node (lf 12550840499) (lf 1130485979774369812) (lf 12550840499) (lf 12550840499)) (node (lf 1558295504352788506) (lf 6493992588950267789338) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211569)) (node (node (lf 253963) (lf 1116991671688036404) (lf 253963) (lf 253963)) (node (lf 9224227823600260169882) (lf 1130511270421233712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076870068535266394310) (lf 7231979461982978293816) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359083)) (node (node (lf 85232590831888008332066826) (lf 1080966173606936634) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1035945575395639430) (lf 6789167505832317108232) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1076488969238724782) (lf 100064618610742)) (node (node (lf 129205167022243) (lf 8855473103149164445786) (lf 129205167022243) (lf 129205167022243)) (node (lf 16174932173) (lf 7231871355800711905300) (lf 16174932173) (lf 16174932173)) (lf 1941693) (lf 112156629106716))) (node (node (node (lf 4630683653) (lf 15301853284) (lf 4630683653) (lf 4630683653)) (node (lf 9002857885867424759956) (lf 1130500273559961622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825498701911) (lf 8560262112390119358490) (lf 69825498701911) (lf 69825498701911)) (lf 3244351)) (node (node (lf 1812111379) (lf 1080962874132398132) (lf 1812111379) (lf 1812111379)) (node (lf 1564861) (lf 1130531062570352702) (lf 1564861) (lf 1564861)) (node (lf 136905372803303) (lf 8781623057767711047736) (lf 136905372803303) (lf 136905372803303)) (lf 3416479)) (node (node (lf 1335331) (lf 119855223881800) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 7969849198544423469064) (lf 58829979607107) (lf 58829979607107)) (lf 2007251) (lf 116557561462868)) (node (node (lf 103915460059277) (lf 131949851967584) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531272257522516036) (lf 7453367392674450538516) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227907) (lf 98967589650476))) (node (node (node (lf 1237127) (lf 918828887084433452) (lf 1237127) (lf 1237127)) (node (lf 9076653869361651826838) (lf 1130514567479771162) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 7231952430489609371686) (lf 15504023779) (lf 15504023779)) (lf 3375437)) (node (node (lf 14295408787) (lf 918834384642572342) (lf 14295408787) (lf 14295408787)) (node (lf 15235326147) (lf 1130534361910591562) (lf 15235326147) (lf 15235326147)) (lf 9224435015574619766954) (lf 1105992)) (node (node (lf 99517413499043) (lf 8634103159368411021388) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058124478159274122) (lf 6051225687487578062860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2007221) (lf 136348502524000)) (node (node (lf 4228243499) (lf 1103473177297993736) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 8191093041535610290198) (lf 48934106488855) (lf 48934106488855)) (lf 3211535) (lf 102266795671606)))) (node (node (node (node (lf 548883) (lf 116561923440716) (lf 548883) (lf 548883)) (node (lf 11216124826914795126800) (lf 1130488178260787212) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332287332425) (lf 7305766419586253045782) (lf 53332287332425) (lf 53332287332425)) (lf 3211559)) (node (node (lf 42334217805837) (lf 6863008549512073887796) (lf 42334217805837) (lf 42334217805837)) (node (lf 1414162721943142426) (lf 1130500274902138922) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074085041038983332) (lf 8560262121186212380714) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3318163)) (node (node (lf 1777813) (lf 963872583295090746) (lf 1777813) (lf 1777813)) (node (lf 1026932878448541828) (lf 7305586267904576503816) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 110621361578709332299202606) (lf 1106046)) (node (node (lf 1035923583015338118) (lf 981902374967394390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 7305766414088694906892) (lf 7449731143) (lf 7449731143)) (lf 1121531563521933496) (lf 1035922479140667420))) (node (node (node (lf 1597587) (lf 126458467762266) (lf 1597587) (lf 1597587)) (node (lf 12282388643) (lf 1130496974890811412) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 7010510430214329516058) (lf 120410684874907) (lf 120410684874907)) (lf 3375413)) (node (node (lf 81605370723245044590002182) (lf 8486421107193269551156) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1548469) (lf 1130522265537675312) (lf 1548469) (lf 1548469)) (node (lf 9076870068535266164902) (lf 7305793459875714990136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162479)) (node (node (lf 102264984453258) (lf 112158642372680) (lf 102264984453258) (lf 102264984453258)) (node (lf 40136939708425) (lf 7305703361494888349704) (lf 40136939708425) (lf 40136939708425)) (lf 16175194345) (lf 100064887291958)) (node (node (lf 8633913990596238000266) (lf 9150666044325327929434) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1966284) (lf 7010528441314304147476) (lf 1966284) (lf 1966284)) (lf 8523735103) (lf 117654187327516))) (node (node (node (lf 10000375941) (lf 136355548954736) (lf 10000375941) (lf 10000375941)) (node (lf 34638441930791) (lf 1130514567211335702) (lf 34638441930791) (lf 34638441930791)) (node (lf 105785658228184424664121374) (lf 7010528450110397169700) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178821)) (node (node (lf 12013707411) (lf 9150611980239078457396) (lf 12013707411) (lf 12013707411)) (node (lf 12685090993) (lf 1103500669115629636) (lf 12685090993) (lf 12685090993)) (node (lf 136355549880550) (lf 7969876249829001691198) (lf 136355549880550) (lf 136355549880550)) (lf 100064618266652)) (node (node (lf 11208532131) (lf 8456503368) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 7969885227341442498568) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023635) (lf 117657073090646)) (node (node (lf 103915460010125) (lf 1117018060370149476) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530437) (lf 7969885233938512265236) (lf 119311307530437) (lf 119311307530437)) (lf 3318163) (lf 126455380754476))) (node (node (node (lf 1188959098322862084) (lf 8486421102795223040044) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 171527639580724) (lf 1130494776941264932) (lf 171527639580724) (lf 171527639580724)) (node (lf 15772475619) (lf 8191183122324250886182) (lf 15772475619) (lf 15772475619)) (lf 3539277)) (node (node (lf 954862087049461892) (lf 9150548930943806783542) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 14161633475) (lf 1130534363923857512) (lf 14161633475) (lf 14161633475)) (lf 15906726093) (lf 14228217940)) (node (node (lf 125906229502117) (lf 963886874932985940) (lf 125906229502117) (lf 125906229502117)) (node (lf 1495237412451287052) (lf 7969732107153134878732) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 8523800663) (lf 126452897923174)) (node (node (lf 7449600047) (lf 1103483072902791176) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 7969741119849947774998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326223) (lf 126456051843126)))) (node (node (node (node (lf 1138821) (lf 13691240524) (lf 1138821) (lf 1138821)) (node (lf 16174686383) (lf 1130496974353940492) (lf 16174686383) (lf 16174686383)) (node (lf 14564384981) (lf 7305793441184017317910) (lf 14564384981) (lf 14564384981)) (lf 3326247)) (node (node (lf 81000834017453136398098442) (lf 8412535051706494795828) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105015911276715) (lf 1130512369530224682) (lf 105015911276715) (lf 105015911276715)) (node (lf 108203214782563847118798918) (lf 8560118009296671146032) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424613)) (node (node (lf 1777801) (lf 1080966172667281466) (lf 1777801) (lf 1777801)) (node (lf 1630279) (lf 7305604282303086018568) (lf 1630279) (lf 1630279)) (lf 132507192058063) (lf 1053936879865249836)) (node (node (lf 32438747488291) (lf 1026938371241181270) (lf 32438747488291) (lf 32438747488291)) (node (lf 1827023) (lf 7969885229540465754124) (lf 1827023) (lf 1827023)) (lf 2056411) (lf 1026919677798285340))) (node (node (node (lf 872488965) (lf 15435874400) (lf 872488965) (lf 872488965)) (node (lf 31339638464533) (lf 1103489670777962516) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224362949183415074970) (lf 8191147086930162090010) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3522869)) (node (node (lf 1695879) (lf 8412670159695316156468) (lf 1695879) (lf 1695879)) (node (lf 69823216705591) (lf 1130507972423172152) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273498697) (lf 7453376419664914595896) (lf 57731273498697) (lf 57731273498697)) (lf 3482023)) (node (node (lf 15944730714125) (lf 1080980466318344264) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933166948361) (lf 7305739390291907379208) (lf 48933166948361) (lf 48933166948361)) (lf 16175177905) (lf 102263910547514)) (node (node (lf 26941055131661) (lf 1117018059967332448) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 7453277320681902964756) (lf 6107619411) (lf 6107619411)) (lf 1040497) (lf 136347495694364))) (node (node (node (lf 13221666949) (lf 7527082324569524437036) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091751) (lf 1130493676758532122) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967062734) (lf 7305703376888051138596) (lf 14967062734) (lf 14967062734)) (lf 3260743)) (node (node (lf 14161240211) (lf 1053941277307781172) (lf 14161240211) (lf 14161240211)) (node (lf 104466222612656) (lf 1130514570432561222) (lf 104466222612656) (lf 104466222612656)) (node (lf 1630363545429098570) (lf 8191327250706466537534) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 128652189450268)) (node (node (lf 11476983971) (lf 131949851967560) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 6124985642184786214924) (lf 129206375243971) (lf 129206375243971)) (lf 2056371) (lf 119856096346202)) (node (node (lf 8707709974640019669132) (lf 1117024657439916144) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406084) (lf 8560289130689348747284) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3227913) (lf 11543756844))) (node (node (node (lf 1188989885118226438) (lf 8412679162496524402732) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416639157) (lf 1130507971080994852) (lf 12416639157) (lf 12416639157)) (node (lf 1876069) (lf 7305793449980110340134) (lf 1876069) (lf 1876069)) (lf 3490133)) (node (node (lf 10256777044239291965446) (lf 1026920777310273590) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 46734412161093) (lf 6789032397843495747592) (lf 46734412161093) (lf 46734412161093)) (lf 16175177901) (lf 14630871130)) (node (node (lf 1026919682631049378) (lf 1053958868151566420) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 121509793849541) (lf 7010528436916257636364) (lf 121509793849541) (lf 121509793849541)) (lf 7986667575) (lf 136348502573176)) (node (node (lf 16040468655) (lf 1130511267736879112) (lf 16040468655) (lf 16040468655)) (node (lf 9076798002144061571270) (lf 6789194535126662774806) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3162391) (lf 126456320278586))))) (node (node (node (node (node (lf 286725) (lf 14227767368) (lf 286725) (lf 286725)) (node (lf 16040452263) (lf 1130522262853320712) (lf 16040452263) (lf 16040452263)) (node (lf 1777753) (lf 8781442895090918227990) (lf 1777753) (lf 1777753)) (lf 3326231)) (node (node (lf 614411) (lf 8486529189186280128556) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 1130500274633703462) (lf 16711622839) (lf 16711622839)) (node (lf 1603338648727093284) (lf 8560262118987189125158) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3473751)) (node (node (lf 1237129) (lf 1035927978309894198) (lf 1237129) (lf 1237129)) (node (lf 117111747289283) (lf 7305577260705321746440) (lf 117111747289283) (lf 117111747289283)) (lf 62129856929895) (lf 15436144742)) (node (node (lf 56628540203047) (lf 1026937271729553492) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832738445) (lf 7969786150348663422988) (lf 14832738445) (lf 14832738445)) (lf 16577781943) (lf 786460))) (node (node (node (lf 1204359) (lf 136353669906516) (lf 1204359) (lf 1204359)) (node (lf 3959857203) (lf 1130514566540247052) (lf 3959857203) (lf 3959857203)) (node (lf 52232909840411) (lf 8560262110191096102934) (lf 52232909840411) (lf 52232909840411)) (lf 3309867)) (node (node (lf 112161729912970) (lf 954862082686779444) (lf 112161729912970) (lf 112161729912970)) (node (lf 9224227824150620029082) (lf 1130534359763107882) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135805324288199) (lf 8560181059691454447664) (lf 135805324288199) (lf 135805324288199)) (lf 3408231)) (node (node (lf 50031738724379) (lf 1035930177333149754) (lf 50031738724379) (lf 50031738724379)) (node (lf 127007486173379) (lf 7453232278088559411208) (lf 127007486173379) (lf 127007486173379)) (lf 1080995317913796782) (lf 837769595577647158)) (node (node (lf 129205167038635) (lf 119855223930970) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972615) (lf 7231817312605183361044) (lf 14966972615) (lf 14966972615)) (lf 2007277) (lf 1116992771199516700))) (node (node (node (lf 2483134469) (lf 126459138850916) (lf 2483134469) (lf 2483134469)) (node (lf 101716973740197) (lf 1130493676490096662) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826911) (lf 7231979445490303877146) (lf 1826911) (lf 1826911)) (lf 3359035)) (node (node (lf 3288473609) (lf 9150566944242804670516) (lf 3288473609) (lf 3288473609)) (node (lf 12819292335) (lf 1130512370872401982) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642313) (lf 8191264197013148352568) (lf 66528037642313) (lf 66528037642313)) (lf 3449251)) (node (node (lf 4228112407) (lf 1117010363385823304) (lf 4228112407) (lf 4228112407)) (node (lf 50032947060803) (lf 8781478916191355863048) (lf 50032947060803) (lf 50032947060803)) (lf 2023669) (lf 981901276059746388)) (node (node (lf 97318390292621) (lf 1117021358502264928) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 7231979442191768993812) (lf 14698602707) (lf 14698602707)) (lf 3187075) (lf 1117024657037197340))) (node (node (node (lf 319495) (lf 810742499382820908) (lf 319495) (lf 319495)) (node (lf 9076653869361651925158) (lf 1130507970409906202) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 8560262117887677497380) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 10182981046450943836164) (lf 8486340043499488362550) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 13356277955) (lf 1130522267282505802) (lf 13356277955) (lf 13356277955)) (node (lf 9224444023324234498250) (lf 7969903275824812474438) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 12214919222)) (node (node (lf 1351717) (lf 1053954470105055308) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 7305586270103599759372) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2040053) (lf 119856096591962)) (node (node (lf 4228259887) (lf 1130485978969063432) (lf 4228259887) (lf 4228259887)) (node (lf 1761367) (lf 6272631657866327261206) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 126455917625396)))) (node (node (node (node (lf 286731) (lf 16107044936) (lf 286731) (lf 286731)) (node (lf 62125695672337) (lf 1103463281961631756) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287348809) (lf 7969822184643240591382) (lf 53332287348809) (lf 53332287348809)) (lf 3522845)) (node (node (lf 1663115) (lf 1035922480751755308) (lf 1663115) (lf 1663115)) (node (lf 2039993) (lf 1130514568285077542) (lf 2039993) (lf 2039993)) (node (lf 9003074085041039229124) (lf 8191183124523274141738) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473755)) (node (node (lf 14563860617) (lf 102261024423994) (lf 14563860617) (lf 14563860617)) (node (lf 125907840311429) (lf 6789077433839769534472) (lf 125907840311429) (lf 125907840311429)) (lf 69826438324303) (lf 16107266160)) (node (node (lf 88859811120685952352403462) (lf 8412697199984778100822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 8191183108030599725068) (lf 6375989323) (lf 6375989323)) (lf 8121032761) (lf 16643981340))) (node (node (node (lf 1335435) (lf 125358687682646) (lf 1335435) (lf 1335435)) (node (lf 12148170915) (lf 1130488178797658132) (lf 12148170915) (lf 12148170915)) (node (lf 122610379350171) (lf 7305649328194964455450) (lf 122610379350171) (lf 122610379350171)) (lf 3244337)) (node (node (lf 385055) (lf 98964502806580) (lf 385055) (lf 385055)) (node (lf 1548475) (lf 1130512369932877872) (lf 1548475) (lf 1548475)) (node (lf 9076870068535266394278) (lf 7305766438277950718008) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441003)) (node (node (lf 85232590957989897477251082) (lf 1116994970625966138) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1035945575865442438) (lf 7231889363602151653384) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1974385) (lf 100064887046198)) (node (node (lf 6862972516324592599178) (lf 1035947769519194202) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1687756) (lf 7453232284685629177876) (lf 1687756) (lf 1687756)) (lf 1810621) (lf 112158642372636))) (node (node (node (lf 9463472261) (lf 136354877866086) (lf 9463472261) (lf 9463472261)) (node (lf 9002857884217955877012) (lf 1130504671606538262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364451415) (lf 8560289133987883630618) (lf 69825364451415) (lf 69825364451415)) (lf 3277119)) (node (node (lf 1812127763) (lf 1116991671688233012) (lf 1812127763) (lf 1812127763)) (node (lf 12819308721) (lf 1130534361105285182) (lf 12819308721) (lf 12819308721)) (node (lf 136905372803301) (lf 8781650079365475319864) (lf 136905372803301) (lf 136905372803301)) (lf 3383707)) (node (node (lf 2617548835) (lf 125351037239368) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 8560145008904202862600) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007219) (lf 1117009264881107028)) (node (node (lf 103915728511141) (lf 136347898544224) (lf 103915728511141) (lf 103915728511141)) (node (lf 1531272257522515988) (lf 7969876226739257507860) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3252619) (lf 102266124582956))) (node (node (node (lf 1368199) (lf 1026915279751938092) (lf 1368199) (lf 1368199)) (node (lf 9076653868811560468630) (lf 1130525562596212762) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772459235) (lf 7305739406784581795878) (lf 15772459235) (lf 15772459235)) (lf 3440973)) (node (node (lf 12147925125) (lf 100062001168438) (lf 12147925125) (lf 12147925125)) (node (lf 13624729795) (lf 1130534362850115672) (lf 13624729795) (lf 13624729795)) (lf 9224444022773874507946) (lf 1138760)) (node (node (lf 125905692565667) (lf 1026932873683042380) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 6493947545257412608012) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 136348770959456)) (node (node (lf 7449468971) (lf 1130494775062216712) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 6789149499130388987926) (lf 52232641372183) (lf 52232641372183)) (lf 3244303) (lf 116560447045686)))) (node (node (node (node (lf 548899) (lf 13690994764) (lf 548899) (lf 548899)) (node (lf 1369155862660497424) (lf 1130493675819008012) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 66526963769429) (lf 7453340372176197894166) (lf 66526963769429) (lf 66526963769429)) (lf 3227943)) (node (node (lf 80999653353768227677749252) (lf 7527091336166825705524) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105016045559963) (lf 1130504672948715562) (lf 105016045559963) (lf 105016045559963)) (node (lf 1892455) (lf 7231952435987167510576) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 14563844233) (lf 8486484160886587736122) (lf 14563844233) (lf 14563844233)) (node (lf 1026937276495052932) (lf 7969669054559328321544) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132507192090855) (lf 954857688331354156)) (node (node (lf 8486322024707295297670) (lf 1026938369496318038) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 8191210129628363997196) (lf 7449862223) (lf 7449862223)) (lf 1121531563521802424) (lf 94566456066076))) (node (node (node (lf 1597603) (lf 128657491050586) (lf 1597603) (lf 1597603)) (node (lf 12550824099) (lf 1130500273425743892) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029675210) (lf 8191102050933888303130) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424565)) (node (node (lf 1433739) (lf 9150503893848021368884) (lf 1433739) (lf 1433739)) (node (lf 1548461) (lf 1130525564072607792) (lf 1548461) (lf 1548461)) (node (lf 9076870067985174806694) (lf 7969876246530466807864) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391)) (node (node (lf 119857170497674) (lf 963886874261880904) (lf 119857170497674) (lf 119857170497674)) (node (lf 57730333745223) (lf 7969786148149640167432) (lf 57730333745223) (lf 57730333745223)) (lf 132507192074417) (lf 954865384644313146)) (node (node (lf 8633913991695749628042) (lf 1080983765792981082) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1728595) (lf 7231889370199221420052) (lf 1728595) (lf 1728595)) (lf 8523604031) (lf 125351037239324))) (node (node (node (lf 11074117765) (lf 16107159664) (lf 11074117765) (lf 11074117765)) (node (lf 34638441930775) (lf 1103500666028621846) (lf 34638441930775) (lf 34638441930775)) (node (lf 105785658223678075989245982) (lf 7305676355290286866468) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162439)) (node (node (lf 14161191059) (lf 1026919679543509044) (lf 14161191059) (lf 14161191059)) (node (lf 1548473) (lf 1130525565414785092) (lf 1548473) (lf 1548473)) (node (lf 136355549880548) (lf 7969885257028256448574) (lf 136355549880548) (lf 136355549880548)) (lf 116557292929052)) (node (node (lf 11476967587) (lf 1053967664244621384) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 7969903241739952013320) (lf 120410416455883) (lf 120410416455883)) (lf 2023603) (lf 1117010364392734806)) (node (node (lf 130303739076749) (lf 1117019159881777254) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 7969903248337021779988) (lf 121510599237829) (lf 121510599237829)) (lf 3449251) (lf 128654404042796))) (node (node (node (lf 9740205138888510980100) (lf 918828890439909420) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1405189058262908980) (lf 1130496975964553252) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 15504007363) (lf 8560118003799113007142) (lf 15504007363) (lf 15504007363)) (lf 3375445)) (node (node (lf 10256632915856606773254) (lf 8634058111277509328950) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 5534653800828964536328) (lf 15235375299) (lf 15235375299)) (lf 15906726061) (lf 14362402902)) (node (node (lf 125905692565637) (lf 8855401042256591503444) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980293) (lf 6272640659568023879692) (lf 13758980293) (lf 13758980293)) (lf 8523800631) (lf 126452293746699)) (node (node (lf 11879702699) (lf 1130504670667014152) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881991) (lf 6494019608349008805910) (lf 122610110881991) (lf 122610110881991)) (lf 3178773) (lf 12214845494)))) (node (node (node (node (lf 1204357) (lf 117661971955796) (lf 1204357) (lf 1204357)) (node (lf 16174686381) (lf 1130500272888872972) (lf 16174686381) (lf 16174686381)) (node (lf 16711885015) (lf 7969876227838769135638) (lf 16711885015) (lf 16711885015)) (lf 3162411)) (node (node (lf 112711552835717) (lf 8486322028001467220020) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911276699) (lf 1130514568553513002) (lf 105015911276699) (lf 105015911276699)) (node (lf 108203214755541699262988326) (lf 7305766433879904206896) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457381)) (node (node (lf 1777849) (lf 1116994970223116346) (lf 1777849) (lf 1777849)) (node (lf 56630687899719) (lf 6789140484234552836104) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058031) (lf 819754097288069172)) (node (node (lf 90067113590792198824411146) (lf 1117010363788755030) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 8560262104693537964044) (lf 1958095) (lf 1958095)) (lf 2056379) (lf 1035926877187244060))) (node (node (node (lf 1409359877) (lf 15704342624) (lf 1409359877) (lf 1409359877)) (node (lf 1387139475112869924) (lf 1103490770289606676) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832853205) (lf 7010591495007622332442) (lf 14832853205) (lf 14832853205)) (lf 3178809)) (node (node (lf 1695919) (lf 8634031088580233429044) (lf 1695919) (lf 1695919)) (node (lf 11732412989545260630046) (lf 1103490772705525816) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66527500755017) (lf 7969885253729721565240) (lf 66527500755017) (lf 66527500755017)) (lf 3359091)) (node (node (lf 1279038238836817932) (lf 1117009263874179144) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259970569) (lf 7453313342881852227592) (lf 57729259970569) (lf 57729259970569)) (lf 16175145137) (lf 117656804573256)) (node (node (lf 24741897609229) (lf 125352782102624) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 7969786154746709934100) (lf 14430150867) (lf 14430150867)) (lf 1040481) (lf 8456503324))) (node (node (node (lf 13221798021) (lf 7822230229749414133804) (lf 13221798021) (lf 13221798021)) (node (lf 101717107859607) (lf 1130494776270176282) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967029966) (lf 7969786163542802956324) (lf 14967029966) (lf 14967029966)) (lf 3293511)) (node (node (lf 7748434236364146507923) (lf 9150666023434607001652) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 1103500669249847366) (lf 1597507) (lf 1597507)) (node (lf 1630363545428901930) (lf 8560262132181328658494) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 136348502523932)) (node (node (lf 12013854883) (lf 136347898544200) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 7231790286609372577804) (lf 129207314784459) (lf 129207314784459)) (lf 1859795) (lf 1035947770123173978)) (node (node (lf 8707709976289488437388) (lf 1130480481410842632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002018649834406036) (lf 6272586621870053474326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3260681) (lf 100067638165556))) (node (node (node (lf 9195012228) (lf 8486484153190006341676) (lf 9195012228) (lf 9195012228)) (node (lf 12416639157) (lf 1130514568150859812) (lf 12416639157) (lf 12416639157)) (node (lf 1603338648727339076) (lf 7969876236634862157862) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539285)) (node (node (lf 84023517546408279781031942) (lf 1035927976699232310) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505183301) (lf 7305541231908302716936) (lf 55530505183301) (lf 55530505183301)) (lf 15906676941) (lf 1106016)) (node (node (lf 1026915284114751620) (lf 1080980466318442580) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121509793849485) (lf 7969759128750899150860) (lf 121509793849485) (lf 121509793849485)) (lf 16712130791) (lf 136348771008632)) (node (node (lf 11745452199) (lf 1103490769484300296) (lf 11745452199) (lf 11745452199)) (node (lf 8191327264458147414166) (lf 7305703369191469744150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3211543) (lf 128655343566906))))) (node (node (node (node (node (lf 548869) (lf 786504) (lf 548869) (lf 548869)) (node (lf 16040583343) (lf 1130525561388253192) (lf 16040583343) (lf 16040583343)) (node (lf 53332287348821) (lf 7231952421693516349462) (lf 53332287348821) (lf 53332287348821)) (lf 3195163)) (node (node (lf 1155211) (lf 9150611975841031946284) (lf 1155211) (lf 1155211)) (node (lf 1515701) (lf 1130507971215212582) (lf 1515701) (lf 1515701)) (node (lf 128108474425509) (lf 7305703380186586021930) (lf 128108474425509) (lf 128108474425509)) (lf 3490135)) (node (node (lf 1515671) (lf 9150639002936354357302) (lf 1515671) (lf 1515671)) (node (lf 125907840311491) (lf 7969660047360073564168) (lf 125907840311491) (lf 125907840311491)) (lf 69826572574827) (lf 15435874315)) (node (node (lf 10846928735012479320070) (lf 1053958869493825620) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854107422429315212) (lf 8191147079233580695564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1117028512710705334) (lf 15301640220))) (node (node (node (lf 1335431) (lf 14228111444) (lf 1335431) (lf 1335431)) (node (lf 3959873587) (lf 1130525561656688652) (lf 3959873587) (lf 3959873587)) (node (lf 1558297154224275530) (lf 8781623039076013375510) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522861)) (node (node (lf 918828891447050372) (lf 98962489540660) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9224227824150619963546) (lf 1130504673351368752) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108608413863) (lf 8191327243009885143088) (lf 128108608413863) (lf 128108608413863)) (lf 3424615)) (node (node (lf 50031738740763) (lf 1053944575842664506) (lf 50031738740763) (lf 50031738740763)) (node (lf 963883583311200390) (lf 7969741112153366380552) (lf 963883583311200390) (lf 963883583311200390)) (lf 1080995317913600174) (lf 954863185621057590)) (node (node (lf 102816082649251) (lf 1026940570264436826) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714439) (lf 6272640663966070390804) (lf 16040714439) (lf 16040714439)) (lf 2007229) (lf 6443040796))) (node (node (node (lf 4630618117) (lf 131956697071716) (lf 4630618117) (lf 4630618117)) (node (lf 99517816152213) (lf 1130494776001740822) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 7305766421785276301338) (lf 53332690034775) (lf 53332690034775)) (lf 3506491)) (node (node (lf 1204243) (lf 1026919677798645812) (lf 1204243) (lf 1204243)) (node (lf 105015844192430) (lf 1130514569895690302) (lf 105015844192430) (lf 105015844192430)) (node (lf 132506789404901) (lf 8560199078488010473528) (lf 132506789404901) (lf 132506789404901)) (lf 3187075)) (node (node (lf 6375596055) (lf 119853210615880) (lf 6375596055) (lf 6375596055)) (node (lf 58829979623499) (lf 7231979435594699227144) (lf 58829979623499) (lf 58829979623499)) (lf 2056437) (lf 981901276328181844)) (node (node (lf 103915460059301) (lf 128651317035104) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569875) (lf 7305766418486741418004) (lf 14698569875) (lf 14698569875)) (lf 3195139) (lf 131949851967516))) (node (node (node (lf 581639) (lf 819749698637578284) (lf 581639) (lf 581639)) (node (lf 9076653869361651925142) (lf 1130511268944838682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 7231916401692590342182) (lf 7181475939) (lf 7181475939)) (lf 3195211)) (node (node (lf 10182981059645083369476) (lf 8633913996089433210934) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 13624713411) (lf 1130525565817438282) (lf 13624713411) (lf 13624713411)) (node (lf 9224444023324234498218) (lf 8560262136579375169606) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 12214951990)) (node (node (lf 55528894341157) (lf 1117004865827766348) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634058124478226456714) (lf 7969669056758351577100) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2007269) (lf 126452897726560)) (node (node (lf 7449485359) (lf 1130488177992351752) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 7305649325995941199894) (lf 52232775721031) (lf 52232775721031)) (lf 3293453) (lf 136351522422836)))) (node (node (node (node (lf 548875) (lf 16643981384) (lf 548875) (lf 548875)) (node (lf 1369121227842879504) (lf 1103464381473275916) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 66526963769431) (lf 8560117995003019984918) (lf 66526963769431) (lf 66526963769431)) (lf 3195173)) (node (node (lf 1155085) (lf 1053936879261270060) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 1130525563401519142) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074085041039229092) (lf 8560118005998136262698) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490139)) (node (node (lf 1220745) (lf 102263037689914) (lf 1220745) (lf 1220745)) (node (lf 1026937276964839618) (lf 7010438362724686807048) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826438324271) (lf 16644104312)) (node (node (lf 127005875364007) (lf 8634058128869695373398) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 8560117989505461846028) (lf 7449731147) (lf 7449731147)) (lf 136905775456473) (lf 1032220))) (node (node (node (lf 1597579) (lf 14362329174) (lf 1597579) (lf 1597579)) (node (lf 12148170899) (lf 1103472078591655956) (lf 12148170899) (lf 12148170899)) (node (lf 122610245066907) (lf 6272640667264605274138) (lf 122610245066907) (lf 122610245066907)) (lf 3260721)) (node (node (lf 647199) (lf 7822338320538517733428) (lf 647199) (lf 647199)) (node (lf 12685107381) (lf 1130514568956166192) (lf 12685107381) (lf 12685107381)) (node (lf 8781695141208057757862) (lf 7453340390867895566392) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506539)) (node (node (lf 85232590957989897410068490) (lf 1035940071326974024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 48933166964805) (lf 7969759126551875895304) (lf 48933166964805) (lf 48933166964805)) (lf 62129856913457) (lf 1116992772206690358)) (node (node (lf 8633859947400709554314) (lf 8855491117547673960538) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16107815116) (lf 8781397857995132813332) (lf 16107815116) (lf 16107815116)) (lf 1126034063100707004) (lf 116554675683356))) (node (node (node (lf 11074084997) (lf 15436071014) (lf 11074084997) (lf 11074084997)) (node (lf 9002857885867424645268) (lf 1130507970141470742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 69825364451407) (lf 6272640672762163413028) (lf 69825364451407) (lf 69825364451407)) (lf 3350935)) (node (node (lf 10134659219) (lf 98964503003188) (lf 10134659219) (lf 10134659219)) (node (lf 1564857) (lf 1130512371275055172) (lf 1564857) (lf 1564857)) (node (lf 131957033582820) (lf 8781695115361749106744) (lf 131957033582820) (lf 131957033582820)) (lf 1138716)) (node (node (lf 2885984291) (lf 131948912312392) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 7453367386077380771848) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056439) (lf 981902375571374166)) (node (node (lf 97318390243469) (lf 1053967665586847844) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531270608053633044) (lf 8560172037099036901396) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260675) (lf 119858310889516))) (node (node (node (lf 1630343) (lf 94566456295468) (lf 1630343) (lf 1630343)) (node (lf 1515577) (lf 1130531060154433562) (lf 1515577) (lf 1515577)) (node (lf 15369789635) (lf 7453313359374526644262) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 14295408773) (lf 9150503894947532996662) (lf 14295408773) (lf 14295408773)) (node (lf 14161600707) (lf 1130531064717836382) (lf 14161600707) (lf 14161600707)) (lf 16175177963) (lf 13691347020)) (node (node (lf 125906229436579) (lf 1053954471447314508) (lf 125906229436579) (lf 125906229436579)) (node (lf 182524098199620) (lf 7010501415318493364236) (lf 182524098199620) (lf 182524098199620)) (lf 8523817079) (lf 9060728928)) (node (node (lf 4228243495) (lf 1130496974085505032) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151174) (lf 7305658333195195957270) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687) (lf 117659958689846)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125358016593996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879702701) (lf 1103473177566429196) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865737) (lf 7969849206241004863510) (lf 66526426865737) (lf 66526426865737)) (lf 3260711)) (node (node (lf 81000833945388945089052676) (lf 8043600170231632674868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916399648923) (lf 1130507971483648042) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731273252903) (lf 7305739412282139934768) (lf 57731273252903) (lf 57731273252903)) (lf 3375461)) (node (node (lf 14564139157) (lf 8634058113476532584506) (lf 14564139157) (lf 14564139157)) (node (lf 8412670172895966150788) (lf 6272586614173472079880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192090831) (lf 981879286095626284)) (node (node (lf 1400875) (lf 1080981565830070358) (lf 1400875) (lf 1400875)) (node (lf 1695947) (lf 7969876222341210996748) (lf 1695947) (lf 1695947)) (lf 1121530463204868280) (lf 819754091852234780))) (node (node (node (lf 7158066364012550996100) (lf 14630764634) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550824083) (lf 1103486372243030036) (lf 12550824083) (lf 12550824083)) (node (lf 9224371956933029675162) (lf 7010528444612839030810) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3473717)) (node (node (lf 1695883) (lf 918833288486420532) (lf 1695883) (lf 1695883)) (node (lf 12685058221) (lf 1130531061630828592) (lf 12685058221) (lf 12685058221)) (node (lf 1908841) (lf 8560172056890246201400) (lf 1908841) (lf 1908841)) (lf 3309935)) (node (node (lf 119859250946186) (lf 116554675683400) (lf 119859250946186) (lf 119859250946186)) (node (lf 48933166964745) (lf 7010591485112017682440) (lf 48933166964745) (lf 48933166964745)) (lf 16175194289) (lf 963872583899070522)) (node (node (lf 1417261) (lf 1117012562812010586) (lf 1417261) (lf 1417261)) (node (lf 5839167571) (lf 7969759133148945661972) (lf 5839167571) (lf 5839167571)) (lf 69826438225983) (lf 128649974775836))) (node (node (node (lf 13221601413) (lf 16644030584) (lf 13221601413) (lf 13221601413)) (node (lf 31339772698647) (lf 1130525562327777302) (lf 31339772698647) (lf 31339772698647)) (node (lf 122610177982670) (lf 7969759141945038684196) (lf 122610177982670) (lf 122610177982670)) (lf 3211591)) (node (node (lf 10403111059) (lf 9150620987438333214772) (lf 10403111059) (lf 10403111059)) (node (lf 1548465) (lf 1130531062973005892) (lf 1548465) (lf 1548465)) (node (lf 1925227) (lf 8191246185913173721150) (lf 1925227) (lf 1925227)) (lf 116557561364508)) (node (node (lf 12013838499) (lf 1117018059967332424) (lf 12013838499) (lf 12013838499)) (node (lf 129206509478091) (lf 8560262102494514708488) (lf 129206509478091) (lf 129206509478091)) (lf 2056419) (lf 117656804900950)) (node (node (lf 8707709976289488486564) (lf 1080992561886003306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311307415701) (lf 8560262109091584475156) (lf 119311307415701) (lf 119311307415701)) (lf 3178761) (lf 131952938975276))) (node (node (node (lf 9740205138888510980100) (lf 954857685445673004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 171531867463734) (lf 1103478676735262756) (lf 171531867463734) (lf 171531867463734)) (node (lf 15772442819) (lf 7453340380972290916390) (lf 15772442819) (lf 15772442819)) (lf 3424597)) (node (node (lf 10256777031044682629126) (lf 9150566945342316298294) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8338874188302428700867) (lf 5682227753418909384712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177957) (lf 14362435670)) (node (node (lf 125906229436549) (lf 9150548947436481200212) (lf 125906229436549) (lf 125906229436549)) (node (lf 14832738507) (lf 7305658327697637818380) (lf 14832738507) (lf 14832738507)) (lf 7986798679) (lf 1080992562758418538)) (node (node (lf 11879702695) (lf 1103486371437723656) (lf 11879702695) (lf 11879702695)) (node (lf 119311441649815) (lf 6789167513528898502678) (lf 119311441649815) (lf 119311441649815)) (lf 3195157) (lf 119859250413626)))) (node (node (node (node (lf 1335429) (lf 14227865684) (lf 1335429) (lf 1335429)) (node (lf 131953275027628) (lf 1103486371706159116) (lf 131953275027628) (lf 131953275027628)) (node (lf 16711885013) (lf 7969885235038023893014) (lf 16711885013) (lf 16711885013)) (lf 3195179)) (node (node (lf 94567463469188) (lf 819754096684089396) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015911211163) (lf 1130522265135022122) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777123) (lf 7305793455477668479024) (lf 131407277777123) (lf 131407277777123)) (lf 3506533)) (node (node (lf 972878684649324680) (lf 102263037886522) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 98530627489893313900199942) (lf 7231862342004387381256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411994831) (lf 1116991672695062580)) (node (node (lf 90068884478223274941366282) (lf 1026940568519573594) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 8560289126291302236172) (lf 13893198023) (lf 13893198023)) (lf 2056429) (lf 1116991671687872540))) (node (node (node (lf 2483101701) (lf 16107044960) (lf 2483101701) (lf 2483101701)) (node (lf 1387139475112869908) (lf 1103503964429336596) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832853197) (lf 7305739400187512029210) (lf 14832853197) (lf 14832853197)) (lf 3227961)) (node (node (lf 113261375733894) (lf 9150539922645040398388) (lf 113261375733894) (lf 113261375733894)) (node (lf 11732696719070832476190) (lf 1130514569493037112) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66528037642341) (lf 8191246182614638837816) (lf 66528037642341) (lf 66528037642341)) (lf 3391859)) (node (node (lf 2080595991) (lf 981902372551442504) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745161) (lf 7969822176946659196936) (lf 57730333745161) (lf 57730333745161)) (lf 1085498367919587504) (lf 9060483144)) (node (node (lf 26941055082509) (lf 1080990361923141728) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 8781442893991406600212) (lf 14698586323) (lf 14698586323)) (lf 991345) (lf 125352782102556))) (node (node (node (lf 1105927) (lf 8412526040109193527340) (lf 1105927) (lf 1105927)) (node (lf 105015642841255) (lf 1130496975293464602) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610177982670) (lf 8191183121224739258404) (lf 122610177982670) (lf 122610177982670)) (lf 3342663)) (node (node (lf 1220629) (lf 1080962875072053300) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 1130525565549002822) (lf 4765294659) (lf 4765294659)) (node (lf 1630361895557480490) (lf 7969885260326791331908) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9329164316)) (node (node (lf 15235080355) (lf 954875277631717452) (lf 15235080355) (lf 15235080355)) (node (lf 129206509461699) (lf 7969660049559096819724) (lf 129206509461699) (lf 129206509461699)) (lf 1859763) (lf 1035947770391609434)) (node (node (lf 1433647) (lf 1103463281693196296) (lf 1433647) (lf 1433647)) (node (lf 9002984002601856041108) (lf 6493947550754970746902) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293449) (lf 117659824472116))) (node (node (node (lf 106507) (lf 1053936877919010860) (lf 106507) (lf 106507)) (node (lf 136901614297269) (lf 1103500666968145956) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603338648727339044) (lf 7969885243834116915238) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359063)) (node (node (lf 963870385950048390) (lf 1116992771199860790) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042054213) (lf 7969624018563054534664) (lf 55531042054213) (lf 55531042054213)) (lf 15906676909) (lf 1138784)) (node (node (lf 1026919682161262724) (lf 1117009263874277460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14832738501) (lf 6789194529629104635916) (lf 14832738501) (lf 14832738501)) (lf 16712130775) (lf 11543085084)) (node (node (lf 12819226795) (lf 1130512367248523272) (lf 12819226795) (lf 12819226795)) (node (lf 9076770979996205891734) (lf 7453277321781414592534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227927) (lf 136351925076026))))) (node (node (node (node (node (lf 286727) (lf 15301640264) (lf 286727) (lf 286727)) (node (lf 8781505959783715651750) (lf 1130531058946473992) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106603593) (lf 7305739397988488773654) (lf 48934106603593) (lf 48934106603593)) (lf 3244315)) (node (node (lf 1269899) (lf 1026915281496997932) (lf 1269899) (lf 1269899)) (node (lf 16711622837) (lf 1130511269750145062) (lf 16711622837) (lf 16711622837)) (node (lf 130307766132901) (lf 7969786166841337839658) (lf 130307766132901) (lf 130307766132901)) (lf 3359067)) (node (node (lf 1777815) (lf 1053942376819408950) (lf 1777815) (lf 1777815)) (node (lf 125908377182403) (lf 8559955857719852957704) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574823) (lf 15704580202)) (node (node (lf 10847144907794593103878) (lf 1080980467258097748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 7305739392490930634764) (lf 1695823) (lf 1695823)) (lf 2039929) (lf 15435874332))) (node (node (node (lf 1597575) (lf 119861129461846) (lf 1597575) (lf 1597575)) (node (lf 12282405043) (lf 1130534357749841932) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275482) (lf 6272631660065350516762) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178801)) (node (node (lf 253969) (lf 1026919677798449204) (lf 253969) (lf 253969)) (node (lf 9224218816401005428890) (lf 1130507971886301232) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 131407143297191) (lf 8560262124484747264048) (lf 131407143297191) (lf 131407143297191)) (lf 3457383)) (node (node (lf 50031738707987) (lf 9150666026733141884986) (lf 50031738707987) (lf 50031738707987)) (node (lf 1035941177349128326) (lf 8781397851398063046664) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1080995317645164718) (lf 981884783653765174)) (node (node (lf 129205167055019) (lf 8634112174264247173210) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040845519) (lf 6494001592850987663380) (lf 16040845519) (lf 16040845519)) (lf 1941725) (lf 136347495497756))) (node (node (node (lf 2483200005) (lf 136354743648356) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424759972) (lf 1130496975025029142) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701915) (lf 8191210137324945391642) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 1543675923) (lf 1053941275965521972) (lf 1543675923) (lf 1543675923)) (node (lf 12819341497) (lf 1130525565012131902) (lf 12819341497) (lf 12819341497)) (node (lf 136904835916005) (lf 8560262128882793775160) (lf 136904835916005) (lf 136904835916005)) (lf 3219847)) (node (node (lf 6375858207) (lf 1035947767908483144) (lf 6375858207) (lf 6375858207)) (node (lf 58829979639883) (lf 7305766411889671651336) (lf 58829979639883) (lf 58829979639883)) (lf 2007267) (lf 116557293027412)) (node (node (lf 95119232770189) (lf 1117024657037197408) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 8191210134026410508308) (lf 1744981) (lf 1744981)) (lf 3219847) (lf 136347898544156))) (node (node (node (lf 1122439) (lf 8043618180232095678508) (lf 1122439) (lf 1122439)) (node (lf 9076626847213796245654) (lf 1130512368456482842) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 7305703377987562766374) (lf 7181492323) (lf 7181492323)) (lf 3293515)) (node (node (lf 12147925139) (lf 837769594705231926) (lf 12147925139) (lf 12147925139)) (node (lf 14161584323) (lf 1130531063375659082) (lf 14161584323) (lf 14161584323)) (lf 9224444023324234301610) (lf 12483387450)) (node (node (lf 10773132750418740527108) (lf 112158642536524) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8634058123378647646346) (lf 8191029985643268849676) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2007253) (lf 128652189450336)) (node (node (lf 3154468903) (lf 1130493675550572552) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 7969732112650693017622) (lf 52232775720983) (lf 52232775720983)) (lf 3162383) (lf 12080627764)))) (node (node (node (node (lf 286739) (lf 1032264) (lf 286739) (lf 286739)) (node (lf 11216124826914795126800) (lf 1130485979237498892) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 8781478923887937257494) (lf 66526426882121) (lf 66526426882121)) (lf 3162407)) (node (node (lf 24740152582149) (lf 1116987274044571692) (lf 24740152582149) (lf 24740152582149)) (node (lf 1414164371814629402) (lf 1130534359494672422) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9003074083391570215076) (lf 8781541985277836836906) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3277151)) (node (node (lf 1515669) (lf 8043744288718243676218) (lf 1515669) (lf 1515669)) (node (lf 954875284410613892) (lf 7231799291609604079624) (lf 954875284410613892) (lf 954875284410613892)) (lf 110620845065368920025317422) (lf 16644137080)) (node (node (lf 819750800901554310) (lf 9150566962934502342742) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989319) (lf 7231979437793722482700) (lf 6375989319) (lf 6375989319)) (lf 1121531563521933528) (lf 1026915279751708700))) (node (node (node (lf 1335443) (lf 14630518874) (lf 1335443) (lf 1335443)) (node (lf 12550856883) (lf 1103473178103300116) (lf 12550856883) (lf 12550856883)) (node (lf 122610245001371) (lf 6789149501329412243482) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 647215) (lf 8412634130898297126964) (lf 647215) (lf 647215)) (node (lf 12685107373) (lf 1103500667773452336) (lf 12685107373) (lf 12685107373)) (node (lf 9076843046387410583718) (lf 8191210153817619808312) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539307)) (node (node (lf 120409073868947) (lf 1117004865827602504) (lf 120409073868947) (lf 120409073868947)) (node (lf 57729259987013) (lf 6789194527430081380360) (lf 57729259987013) (lf 57729259987013)) (lf 7584210993) (lf 100064618856502)) (node (node (lf 8633913991695816810634) (lf 1053962168028708954) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1966286) (lf 6494019607249497178132) (lf 1966286) (lf 1966286)) (lf 8523735135) (lf 116556688949276))) (node (node (node (lf 13221568645) (lf 15704506474) (lf 13221568645) (lf 13221568645)) (node (lf 1499191) (lf 1130512368188047382) (lf 1499191) (lf 1499191)) (node (lf 69825364451359) (lf 7305658340891777351716) (lf 69825364451359) (lf 69825364451359)) (lf 3547567)) (node (node (lf 10403094675) (lf 8486529193584326639668) (lf 10403094675) (lf 10403094675)) (node (lf 1564849) (lf 1130514570298343492) (lf 1564849) (lf 1564849)) (node (lf 136355080093924) (lf 7305793463174249873470) (lf 136355080093924) (lf 136355080093924)) (lf 94567328481308)) (node (node (lf 2886000675) (lf 136347495694408) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 8781532959386884407304) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023651) (lf 117656804655190)) (node (node (lf 130304007577765) (lf 1080989263351119972) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531272257522401300) (lf 8781532965983954173972) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3285391) (lf 11543511084))) (node (node (node (lf 1122313) (lf 8412634126500250615852) (lf 1122313) (lf 1122313)) (node (lf 66524279136309) (lf 1130534358689366042) (lf 66524279136309) (lf 66524279136309)) (node (lf 15369789603) (lf 7969822193439333613606) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 14295670933) (lf 963870382258569270) (lf 14295670933) (lf 14295670933)) (node (lf 15235342531) (lf 1130534363252768862) (lf 15235342531) (lf 15235342531)) (lf 15906726117) (lf 14228185172)) (node (node (lf 99517413499013) (lf 1117004866230616140) (lf 99517413499013) (lf 99517413499013)) (node (lf 182524098199564) (lf 7231862344203410636812) (lf 182524098199564) (lf 182524098199564)) (lf 8523800679) (lf 9329164384)) (node (node (lf 7449468967) (lf 1130500272620437512) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 7453232285785140805654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293455) (lf 12214599734)))) (node (node (node (node (lf 1106053) (lf 128656551526476) (lf 1106053) (lf 1106053)) (node (lf 132503030849709) (lf 1130494775330652172) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769417) (lf 8191210135125922136086) (lf 66526963769417) (lf 66526963769417)) (lf 3309863)) (node (node (lf 81000834017446539126980612) (lf 819754094670823476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103916399583387) (lf 1130511270018580522) (lf 103916399583387) (lf 103916399583387)) (node (lf 61029808136231) (lf 7969822198936891752496) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 1515657) (lf 981886981804605498) (lf 1515657) (lf 1515657)) (node (lf 1026937276964839556) (lf 6789095448238279049224) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132507192090799) (lf 94567328907308)) (node (node (lf 58827831877675) (lf 1117010363385905238) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695943) (lf 8191237151226128269324) (lf 1695943) (lf 1695943)) (lf 2056427) (lf 954862082686615580))) (node (node (node (lf 1089541) (lf 15301640288) (lf 1089541) (lf 1089541)) (node (lf 1482805) (lf 1130507970007253012) (lf 1482805) (lf 1482805)) (node (lf 9224371956933029609626) (lf 7305703371390492999706) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3506485)) (node (node (lf 1433735) (lf 954862083492184116) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 1130534360165761072) (lf 1564735) (lf 1564735)) (node (lf 66527500755045) (lf 8781532985775163473976) (lf 66527500755045) (lf 66527500755045)) (lf 3342703)) (node (node (lf 981886983751221386) (lf 1026937269984591944) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 57729259986953) (lf 7231952413996934955016) (lf 57729259986953) (lf 57729259986953)) (lf 16175177961) (lf 981886982677020730)) (node (node (lf 26941055131685) (lf 1080989262411497568) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107603027) (lf 7231916391796985692180) (lf 6107603027) (lf 6107603027)) (lf 1040505) (lf 131948912312348))) (node (node (node (lf 11074183301) (lf 810742495758942252) (lf 11074183301) (lf 11074183301)) (node (lf 34638307581975) (lf 1130534358420930582) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967062742) (lf 7010555471708161441828) (lf 14967062742) (lf 14967062742)) (lf 3227975)) (node (node (lf 12013756563) (lf 1035926878798266420) (lf 12013756563) (lf 12013756563)) (node (lf 1515697) (lf 1130534361507938372) (lf 1515697) (lf 1515697)) (node (lf 61030076604459) (lf 8560181067388035842110) (lf 61030076604459) (lf 61030076604459)) (lf 117656804573212)) (node (node (lf 15235063971) (lf 1080990361923141704) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 8781623031379431981064) (lf 120410282221763) (lf 120410282221763)) (lf 2056403) (lf 117657073336406)) (node (node (lf 8707709976289488486540) (lf 1117021358905032810) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510330671253) (lf 8781623037976501747732) (lf 121510330671253) (lf 121510330671253)) (lf 3211529) (lf 136350985551916))) (node (node (node (lf 1188989884648439812) (lf 954857687458938924) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 171531867463732) (lf 1130500274499485732) (lf 171531867463732) (lf 171531867463732)) (node (lf 15772442787) (lf 8191210143922015158310) (lf 15772442787) (lf 15772442787)) (lf 3473749)) (node (node (lf 10256777044238822162438) (lf 981884782781349942) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1613893) (lf 6124949611188743929864) (lf 1613893) (lf 1613893)) (lf 16175177933) (lf 14630838362)) (node (node (lf 810742502000967812) (lf 1026937269984690260) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13758980237) (lf 8191102043237306908684) (lf 13758980237) (lf 13758980237)) (lf 7986798647) (lf 131950724497520)) (node (node (lf 12819243183) (lf 1130507969201946632) (lf 12819243183) (lf 12819243183)) (node (lf 122609976533143) (lf 8191120063133374562326) (lf 122609976533143) (lf 122609976533143)) (lf 3227925) (lf 12483035194)))) (node (node (node (node (lf 1597573) (lf 125358553464916) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 1130507969470382092) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 8191246163922941165590) (lf 136354006221012) (lf 136354006221012)) (lf 3244331)) (node (node (lf 112159649513604) (lf 837768493180338228) (lf 112159649513604) (lf 112159649513604)) (node (lf 102816351084699) (lf 1130525563669954602) (lf 102816351084699) (lf 102816351084699)) (node (lf 135805726957799) (lf 7969876242132420296752) (lf 135805726957799) (lf 135805726957799)) (lf 3539301)) (node (node (lf 1269787) (lf 8634112156672061128762) (lf 1269787) (lf 1269787)) (node (lf 98531217785703672605851654) (lf 6272640657369000624136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411994799) (lf 98965107228724)) (node (node (lf 90068884532267569981440010) (lf 1080983764853325914) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 6789077440436839301140) (lf 14966972619) (lf 14966972619)) (lf 2056413) (lf 98964502642716))) (node (node (node (lf 4630585349) (lf 16643981408) (lf 4630585349) (lf 4630585349)) (node (lf 1387137825643986964) (lf 1130534358286712852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832804045) (lf 7453313352777456877594) (lf 14832804045) (lf 14832804045)) (lf 3277113)) (node (node (lf 1140957193) (lf 954862085505450036) (lf 1140957193) (lf 1140957193)) (node (lf 12819325111) (lf 1130534360702631992) (lf 12819325111) (lf 12819325111)) (node (lf 62129454227529) (lf 8560181064089500958776) (lf 62129454227529) (lf 62129454227529)) (lf 3506547)) (node (node (lf 4228112411) (lf 117654187327560) (lf 4228112411) (lf 4228112411)) (node (lf 12101532535098123534404) (lf 8191183105831576469512) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 679987) (lf 9060728904)) (node (node (lf 1351104630041640972) (lf 126452293746784) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 7305739396888977145876) (lf 14295916739) (lf 14295916739)) (lf 991329) (lf 1053968763756265500))) (node (node (node (lf 73735) (lf 8486313016404165951532) (lf 73735) (lf 73735)) (node (lf 105015642742935) (lf 1130500273828397082) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338137) (lf 7231979450987862016036) (lf 6510338137) (lf 6510338137)) (lf 3457353)) (node (node (lf 46732801187861) (lf 1116991672091082804) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033730115) (lf 1130531063107223622) (lf 5033730115) (lf 5033730115)) (node (lf 13355938164155175485482) (lf 8560181070686570725444) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 11543863340)) (node (node (lf 12013887651) (lf 954875279644983372) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 6272568601973985820684) (lf 129207314768067) (lf 129207314768067)) (lf 1728691) (lf 1053962168901124186)) (node (node (lf 3288719403) (lf 1130484879457419272) (lf 3288719403) (lf 3288719403)) (node (lf 9003002017000365523092) (lf 7010456384819777716246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765) (lf 119858847760436))) (node (node (node (lf 221195) (lf 1116987273641721900) (lf 221195) (lf 221195)) (node (lf 1515703) (lf 1130534359360454692) (lf 1515703) (lf 1515703)) (node (lf 13134550210374361710628) (lf 8191246172719034187814) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408215)) (node (node (lf 1237141) (lf 100064014630966) (lf 1237141) (lf 1237141)) (node (lf 55531042086981) (lf 6789068426640514777096) (lf 55531042086981) (lf 55531042086981)) (lf 15906480301) (lf 15301927012)) (node (node (lf 1026919682631049348) (lf 116556689047636) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15906480325) (lf 7010555458514021908492) (lf 15906480325) (lf 15906480325)) (lf 16712130743) (lf 12080021532)) (node (node (lf 16040452267) (lf 1130514566271811592) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061472918) (lf 7969786155846221561878) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277079) (lf 12483280954))))))
set_option maxRecDepth 524288 in
private def p21208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe545114d93809a33e2108c2110161363e026807a800f06e404080c100d635c42cb86df0fa61f6428580071a56292a681c15d00ee0804035859b14360b14127825f1a06362e2cc8cf69b0b032c12c4d03949207ac0408ab30726340c6b88a5e9a07051403080cb1b0a17f468185cb027217ac51980b1017e04344f74d85828a35b603080f29a0717ec2e386050252108c556808b01b70e5405e4077840201ac06d81511b1601da12cc25901612aa6035807a954b17f42e7c6c10bd509662e785ec80ef080406d8053010a35b4035815d0b360b1405e825f1ae209640da8076842317bc1088a778ba218ba03bc59900ee298667b8a4b945229ac0a28a40945304f40a08a5480ef093c2cc85971452297c5488a49019601dc68d83a3155a363c5594a43800a0c7a03bcaab00c22a940a8806b0aaa15340c884a900f627bc07985f90b86175431d8271046e05f42448aa9007e0cc403b4a298f920e1c00380c3145233e44f64a29818601ac2cc859700f627941ca8d0313fe186e26b8832800f07942cc8597041a355c313800700c201942e18a47149e186c68d819d09ae29423e4c07f0102297212cc15100a616842ac85451aa209240bb40db840202146b6806b02ba16842ce859b0ab2155c2a281d51b0a0b14127825904be091c05e8d711aa2036c53b8a430f9228a411c8a9314962a9453081eb1b2528a62ac855701b628cc5148a2b03ca364e09e8d929b2b142442f4d9380fe0e1c04285570aaa01840658d570186365c6ca8d9313e5365e04285570aaa277c6c9c04b072a0e5c0508d0b07020bd2521ca431b2529de53b8a431ad206dc52f813d149135a652e813d148d290e521813d14b129de2d0859d03aa354453b8d691b2529de52f8a7714922a9451980cb1b2935460428d509b2b018411c827101e6364431d4d69810a06dc52e8a4700c2032c04e8037009635a44f64d938b4216740ea808514ee290c52c80cb013a018401b804b1ad2279a6c8c6c50bf1363e26b84231065354e03880b11aa617526c6c3eb01f5362e12c818e9b0b00742d0859d040202146b68d8383aa02726bfc59b032e1ffc28487f89af3165c3e987d90a121f426b6c59b0b2e35b20aec5a10b3a166c2cb815d1af202146bf8abf04020b3c0ea8d6d82b206ca55fcd7f14fe2a3c0a5806302ba06d42d0859d0b362afc05380ab059e2adc0ea81fd1b020b1255fcabf059e2ada2e7c5cf0bfe03ca55fcd7f14fe2a3c0a58d79010a05740da85a10b3a166c2cb820903c207540fe81b3005e34ec537807f1ada35940618a09059a2afa6b6c59b03fa165c6bc8085036600941c380bc9acb07840318d569a0f35943074abf957e018c0818a571a0e095409e8d6c9aff35e46b88a6f1b0a093c6c18a0900be05740e68ab7038e2a8c0ef8d7f0b8617e43078d5b151e097c52b8d071b1304f40794d7f9af205740e68ab71b06282406181c71546077c0da8d7e9b0b35e40ae81cd156e360c50480c300be071c55181df036a166c16282cd04022afc547814f041a189c31585c30b96183c2ec818504aa361452b4d87807601c26c2c05f01fe01c401d8a3e9b0735e40298cf89b03093c6be4d7f8c4e08326bec20d1a2e06126bdc6c50c1d35e60ae82cf1aef16842ce859b0b2e075c0ed808903fa054c0d9415d9aba2a8c1678ab702ba06e45138085036e29fc6bac053013935ce36286529ae3166c2cc8135810e04d26a5c5590a9a01a403582671a9535be2e185d500e135b607981851ad717fc35986149ad3030c6b3c0f300e217e46b2c6c50ba917d636385f49ac714ec10e4d6186d60d2a6aec59b0b2e02246ae4d3d86ee0d92683c0c5019634f23e6c08b1a0d1f2e2e8861682bb1b7c2cd87cb0b321f343be813502b9357e30b80b10ba217ba6acc59b0b3235626aec1fd035d05fe67b8aee82f305e400e817e9ab7053c0c24d5981aa04da6abc20d016235563138d538d8a179a6a8c0510139353e2cc8597071e0e2c6a6cae11a362ba26a5c59b016e0b126a4c5990fb21f3422387ce9a8f01ac1008d4582a2063a6a1cd4310fd013e027807a9a8716dc2df8880809f16742aa8545009a013c2474d41803e00cc0bb4d3f809e33e243fc88f0b7621fa69eca6f1a77166c2cc8d39810e04da0aec12314dd056e0ad815d0ac134d62b48d349a6f15d418d83ec9a6b089c1244d338afe158c14085929a63158c1148289049134be2b3822901de0922696c43d0b5919d636186749a570e6405e428f851e191634686930c891a1e36586868ba70fb41a28681084a174c3444d2987da19cc33ec6cb0cf918ce36186328433086405e4d2783fa06aa692c1fb0359348e2038d21876a0f2268fc2a31a2a3476044815303fa06b268dc08b073a0bac1b44d19841e345e30786c50c4d0a9e2cd82af054d34562cd82a69a270fdc22a4d11856616b2687c6b30bfd34361568229048d342e05a80b900693426036839d0649341e1cf83689a0b0e6422a4d03884233dc67f45958ac61652680c4d3099a15ec2c943ff81ce05a401a43fb87fe15441fd4cff93fe108c5024cf581160b9467a4cfd872e01b4171832699f70e5c1d74cf980ce01ea67bc39908b133d61b9839506c133ce1cb832499e305d40b6803499df05640d546978d921a5a676c0d9026533ae1df83c1006933a622283b90849339e205831b067d) (ReplayFast.packedGroup 6 0x2b64745c39701793a262cd80890b2e07fc0d980330b320e841b44e87851a108c091812500fe017c2cc859706320e3c1cd8e85153628640458365017e00e405e836b012a07746d84e85873615542a685970112381c0ff8e838a4a14a429884ae9d0317ac6e980749cff165c29284a70a6a2aaa73ec5570a9a0c642008599152a291c54f8aa307d616d44c84e4f9a7a2892718cac7143e108c7274a19953e28642118e30921f0fac4874e7b8d922b1273cca4d14a239de72b83509c5b16d471645f18be202c272cc28d0b2e166c72c4e7594aa108c5284e739ce607a40f58ac3094e2b2a739ce17152a2a642538e2a9ce3172c1c68aa29c4338ac7104d4d8b32165c6a64e6f8b32165c5618ac71a36108c5624e6d8b96108c54f4e21952a07ac5654e058f9216642cd8e21122e04b40658e049c4338841468a47153e16d41f584529cd70dac1b24e6980be03d2733cdf71bc629ba732ca23144e108c1a8c4d706a138ae0f48e2a9b3317ac360865705b600cc02f83311b320c7a731ca651cc300fc19880729cbf0f8c72ec0cb01e9396e1b48a9a9cb3135c2d88924894f165c2534e5783d20a340088013025a0d240cf4e55866e369e02f8da69ca7346c5724dad9b5a2b841c48ae89ca3179c05845d98bb21b0431582129c9f34f45624e4d9c5e078c54a4e4b8f9229740a78d5e941f16642cb838b071e283a6b7cd6f0bcd35560588d55042539262cc859707160e3c5628e479a362b0a722ce4503de07c45424e45951e07b45654e439a7a289a03bc07715c9390619583af0a7612aa71fc599152a2a6c2da84231355389e24b8e269c7b16d414682bc9b77135c48a4d5f9abe061a364c4d71b75062636481889c77135c54a46c99a2e084a35ec6c90d7a150271ccdc7158d17962f286169c6f017c71ac03d00e10aee14682ba9c672a8c70a8a7e9c6334f454d4e2f83d2077c55344a7894e14a2716c4d715c9373e2cc85971b9d38ae0f88aa29c532a541298a929c4f0cc418f4d99892606426b3c05f1a9e1a4430b8185001e000c6b34d4f80be17743008d9887270e4c6a745cf8b9e0622712c53b15d9388e55382571491188e34886229c4338845374e1582a63852710c28d1545387e0f98a808cbb193432e41c3810a165c2cd81c3035d36c66d880b09c3b054c0bb4e1b8bd202c270cca91051a2a9a70bc0891c0d38562cb859b011207040d84e1380be02fc04980731ba6178a079c0cb01e538462df89509c1f11144dd4e0d80d63512703c5970b36381a2f2c6910bc9382e252832a839b02140e68d749c130b3c52f4e0782b207ec0d94e0594aa16d452b4e0383ea063a6f0cde113ad38062a685571bff100408383f89bfb14d42924d4583ea35126fdcd7114c537e62dd88c69bef165c6fac84f1be716ec41d4df1844608f26f7c19f0c3e187436086c70c2618a46f6cd9f1bd7124c6f4c2130a5614826f3cac5071a2b2a6f2c33b007e01d26f0c5bf1389377e2cb8205073614c429247d5841237840ae80070fb21f546ef4de394ba135c5344cff99fe27926f0c205059a352c36f8ddc889f04942278a6a9bbf16dc3eb4ddd873602f26edc1df03c22a026c6c3a708b103160308a9f153203140a28d8c9b9f0e3c1c58dce9bab0e541b44d65850a05da509cdd5142628622e5c5990b2e2a6c68d8a988b87018c0f280b10bd6172c30985e70b86189c2cb8d9f1aca124c6bf884f0a0f141c1094dd9811207f42cd8597035e06d46b24dd78b32165c1b28a2106d600e404a4d7980c6356c0c4849715311f562cb85550a9a1f646bc87d30956132428287d49bab06f40dc8a729ba71b042ec4dd18b32165c4ff8d1b13f9361e0318d869b9f2a2c68d8a889b9b01840588aa501f5190e36586429b97030c0608d3d13b528862cc85970116346c1b283771441372608b89ec942706dc5094dc78b3615642a682cd04ce0b126e2ca8b092e2b626e1c6c70bc1370669e8a169b7f093c6ad4dbd8b32165c52d8a69092e346c5334dbb8b5e26ba6dbc0831b76018c6898a9f028236dc6ab4dbb818636e608189ec9b6f344c54f84230282020c03181b50b8e02c406180c113da012c50c45c7836a020c031859b0bd217ac2e385cb0c0a19943098189030e093c0078013058a04a41a580b306d602440518a188c230204031814f1b3e067430886c70c39173e2e786129b6b018c6cf4d138746344a6d9c5051355346654589ff1b3e030c68c4db18bce1b142ef404b810a012c04e4daf8b36165c4918505123d34f61ca8d3c9b5b0e341c88ad88ba3183c30b85c30ba2175432d8a429b57172c6d4c5eb0161369e05885e70bd6170c2e585d50cae290e52180749b4b1b0432b4da380c601945444da1829206ca6cfc14f030d34f604285990b2e34f26cec2e107d60c82689c5991a25365e01781b29ab316642cb838d0722340e5568d1b155509660438d5880ef346c56e400780ee35dc6ae820102ba166c0038a911432079403e80c1058a093c12f8a47018a340c12c8d711ad1096603082589a0716641c98cf7153d031606280cb1a762972507ca671a3629a2003cd0302ba07ac04080771aee3574100806b0b360b14127825f000e283c6cb81b71426166467b8a25072605146cd8d9313b5366e03080c30162179c2f585c30b9617542fe8d9980e200040794d978b2e1b7c3e980bd09ae)) (q (ReplayFast.packedGroup 6 0x7742cd844d03e606c404c89119a7a3a6204cc1b5004215342cb8599024e346c045836905ca0e4c0a0807f00be166c2ab80b10bce1b142ea8abd0b6a34f404c891d088a37fc488409980fe017c05885e70d8a177c2cb808b0b320d941b581230132375c50b8a1b092e29ea55ec05f15c2398456b444d80422a8c22680bf14310ade093808b00420e4c0a0807f00be16642cb8327056e01ac70b8e6d1c5602c467a8395152e36641b443278116165c2cd80bf143206cc01280da856f008415b8e450b2e1664093808b0726050403f805f0b3602c42f386c50bbe0c9c2268a29836600cc6ea464b8072025a226c5b500420e4c03f8141056e391402f80b10bce1b142ef854d0b2e16640938d1b0aaa12cc045859b1cda2a0424b8923024628641ca80391cd60252193c08b00fe16642cb859b154606bc0d981b50066054c1b38a7f06d60ddc01e8097144d049e21180210726050403f8ae9089a049c54d8327158a08040fb862f1a2d0c9e2118127153611340ee802115d20e4c0a0807f00be0a342da832703ea2ab406180b10bda0af6359864b05790c9e010842315d216d40938a9b051a2a2c193825704a228a2193c2b70ab215342cd88e704d604141314127889a0774010842315d20e4c0a0807f00be07f40f98ac5155a16d406180b10bda1acc32582bd00420e4c03f8141089a077402f842303e62ab406180b10bd21b1c2e285e70d8a17540598e0715162ba40fe8ac50b6a02ec05b812714f6124c6e28cfd159e00fc195832700ea0f8c16d8339002a2b8c0c083f51b9a39d253dc0b10bde1a4435a852f0a2118be0618e38889b00842118ae9089a2a6c0f58393028201fc02f859b0c5e02c40618aad059e2b141468a238b6a1ffa317c02108462ba42268a9b03d6050402f859b0bd61b042fe8613144618bc5624a238bda1acc3258abd15d11136010842315d20e4c0a0807f1446113453d4a23818602fc55681c31445345e54585c315592af60f581411c7929ee02f85970b36022470381b315160094019814903de357c24983271b8918be162824f14f618bc5454a7b80be356a514ce75020a2af2226c0b50042108c5748393028201fc02f85970b36381c0d98a8b02a607bc53d80b1007a35ba010c07f00be16642cb8021089a28a40458d1b07423a241b48add153e0b94569803f066234f451280bf15be07740fc820315662a340dc814f033601d46e9861e95bf022c1d085990b2e3a1a514c44d004201fc02f859715ca0e6c51481dd03f2080c10281ff15662a345638a9f0186053c09f8adf15ba345c1a38dee9a2f0e6c02f85970162357c2f384930d8a148467e85d50a622b4c6f28aec95bf0e6c2cb83891abe124c24a85210a622bb2514c39b089a2b94010807f0b2e166c29285350a622acc2f08aed153e2b7c51480690dce02f256fc1df0186165c294849300be2b5456e84a7151a053c6cf8d5f0c260d1c360861f033d2b5606183891ca9243648685e6959b084c68b8d5a8c5f097c0798e74889b01fc2cc85970282108c31780b3017607740fc8203040a07fc2268a951cde2b145538a8506ca0dcc1b480c31d260b6c74b8ac91217124c2988520889b18bc0ff820303f2077405d80b308460504010807f0b32165c74a8d1b06ca34f41b9836905b63a0474c844d0a62242c56a8acd06762b7a56ac33706622b52226c05f0b2e14842498e97089a2a2274bc05f071e36ac74b4e99818602fc50d4e9780be195c309831f0662367c5434e818846050403f805f1432172c54b80bf00720e3c7404e9583fe080c0fc81dd0176017c54d8aad1516030c226852b0a3614c45738e9315b233f4567803f0676176403a4e9381860e3c24a8e54889b053c2cb85210926061c6af8613089a1b0432482bc9d030cc474080b09d230cc46d3490d8d8a14843138e5a8c5f108c0a0807f00be165c1cd85250a5214ac29a84930bc2243454d8aad0186077c109862b0c5e1b0434886130bde367c0588a8b071e129c56c490d8b32165c747490b8b362434223890a9c730b3c55645e18b2e166c04481b3004a066604480bc831300040394021824a06240cc8021016e08142f08ac68043295403f85970b36008456382c5049e38e41678e1715662a7c06181df1a9e366c34883870c5e149472dc52b042500862cb859b051a178454f8025004206ca0ccc123024a01fc02f81991cb607740fc820503fe38c454a8e49154e02fc01c81b91b62024a72dc39b0b32165c72d8e8f81163a1e1b480270179396e1cd85970a52124c29285310a6a06642118189024a01fc5628aad15ce030c6e38e17094e2a6c56c81df071e39520ccc4230b32165c2cd828d1d0e00940108027016e02e40d98e5a8313017c2cb859b00d206642f08ac7040a0b14127825f151a0e6c29285290a5614d42498189156517861468a9f0b9302240ff8ddc833301a402f85990b2e166c2118e87033239bc10282c5049e097c1cd8e910a4a14a468d852b0a6a124c5458aad0313030c0f08188833301a47438423024e048c092807f00be16642cb8319071e3a3c1cd8e911c622b1405f803901160d941b4836b05b602542f185e10d821b1c2e485e9002a06640584e91873615542a685970b3608146ef82c50a52097c2574e8f80d20e6c7428a9b152a022c746c20501793a1e211828d1d0e39b404481ff1d12) (q (ReplayFast.packedGroup 6 0x17a436386650c3a181401085990b36284c6a6828d029e395c1a587370256066c1b58091036a028c5134e43804216642aa854d0b3612cc7198e43092e1d6c48989ab051a39862da8e5f83322a7a6d0c39b1c8a36841cb8e2a9b4304fc03f805f016217b4359868f004216642aa854d063212cc6d08a8d151e393e2da845313560c6c4a44da1827e01fc02f80b10bd61b0430980bb016a00842cc85970b36393c24b891313560a3415c85b5153e36840c54e4f827e01fc02f80b11c8700842cc859b15de284c71ec28d0b6716cc48b4e398caa38d6363866486cb022c1b24189831204b2719c5990b362b7457085b5122e1d841468a99033307cc0cc4e3180be02c42f386c50baa01d40018d5e8d931b2454a44538b6a114a715c0210b322b745708e278b6a20d2711ca810386285a703ca1f03862a526ffc13f004201fc00882e1025a0a341934aa581622a9407a4def863237ba6fec5550a9a165c0ee8e829bdf15542a685971d05375e0fb86509b8316642cb8daf81160da26a5cd4b017924862cd8daf124136ae0f281ef1505369e03581f50179366655181c3144d2b3e2aa854d0b2e2b3a6c6c20315bd36161cf84589af3080c2534d6f8b320e1c22c4ae38b322b4c22e83e300be39745714d1780be124c6af4ae395c2344c52b4099827e01fc04c4ad387460e9c5704acf83f214942948533095d2b2e2cc8458948b017c2cc8a891a260e8c5228e5f08b92a1e0d881b5041929ee02f8e2301f22922521c0890bce1b142ea805f0b2e166c0d981531c6a29c2511c2e100be02c42f586c10cae16645114a29874602f2227c05f089d286e0f8807f027e017c05885eb0d82195c2cc8a9b150228a454c8d130746286c5234a2980be16641708a23892e0c841f18d048043362c0104a1b88ba032c12b83e31b99284e2f386c50baa38dc71947fb84ae359a3fcc1e303da2a0a2e1c1ff0bc10d0e2cc8d8c864f0c647428a9a8243165c0fc8dfc8133032c12b8dcc804316642aa854d0b2e166c010809915de048468d8add064e0d0c0938ac70a5e04941678007151a12cc24b87f88a5f2bbc0f5839100fe017c2cd80b10bd61b042fe852f151a0804162824f04be03cc52a452f83d60e4403f805f029e113e24b8d5e824f0d0c03f813f024d0d0e05f8e4e824f2bbc0f585970b32346c56e83910116017c05885e70d8a177c0938ab31a7a0e544918a24824f165c2cc8d1b024e2bbc56e839103d6017c05885e70d8a17542f586c10cae24445778add0722017c546849714850c9e010809915de165c2cc81211a362b741c8808b00fe2a7c7038a8d03de125c193819f158e04fc1a1432781322a7c09080c3064e07cc5594343824e165c2cc8d1b1b4e2b72093c5970b32346c56e833119ea2b4a090c02101322bbc5728121018602fc5598a25059e2b1c0e1812686032a3457785550a9a165c2cd8add09660af624b891e838707cc0e14121804202645778ae5071a01fc08f805f0b360484563819f153e07ac26b82bd151a0804162824f04be292c6c28e74857b008404c8aef033e2a7c03f811f0b2e166c1678ab3109e170c22787fa833f017c2cb859b0112381c0fe8d5d151a06cc16281b503de052412781850c1e1b14313820d059e2aca090c02101322bbc0908e17024f396454f412180420264577838d00fe04fc02f81f1016217a4363861d151a048454f84d7051a053c0cf412181320084577838d00fe04fc02f81f101620484559852f03e23552090c0890bd21b1c2e285e70d8a177c04c807f00be165c2cd81f3038606bc0d98a25036a052401c864b01260d0c090801481330084093809906020af450980bf1c622866100865094270264010812706020af422681eb01160e4c0a0807f00be16642cb80b10bce1b142ef8a19000e2a9c5098e30924706e44914a19824e0c04488c1f50ca10af60a0807f051a19440fa89110ca207d40f4839300be02c450c85ed0b6a0af250cc39303d2017c05885e70d8a177c55b808b0b32165c7218a1383720e54491ce6b0c950c0604c81270042284c1808923017e38c40fb891092470084093809914260c04226808b0b32165c05d836905ca0b6c0ee8d1b0726050403f805f0162179c2f586c50d82175432b892303ee286474b84971cc22a1a491c021089a017c7378a851c4e2b02180c08b0b32165c05d836905ca0b6c0ee854d1a3615542598393028201fc02f859b051a0c0405880bf1442390c2da8923092e3702180c59b144617ac36086570726017c5708ad706020cc4225831c9433113454485c31555284e09386518b2e166404583951d0d0c062cd87fe8133008404c83011c2e2a5416780068603008404c844d024e022c1c9814100fe16642cb83010ca202ec0ee81fd03e60da47378a85154e0b9424b80c31d222b02328c301024e022c2cc85970b3628a2226c15d15950c0604c85970b32049c68d80210726050403f805f15462a0454a81ef06020c9c6d582b6860300845518a8103de049c04585990b2e02ec1b482e51d010ade30981ef0b360b141278d788133049c04580210726050403f805f0b4216642ce8597056e02ec0ee836506d20dac019801f05b60b9404c8e1703ea39b454b8a91007e0cc40618a19016202342f381d70d8a177c32880970602284c23c817a8133049c04585990b2e0adc05d83690066) (ReplayFast.packedGroup 6 0x1b142ea865315862a140a78d170a4233f42988ac11bca2b22329c07f00be02c42f486c70c3a18141cd8079004216642cd828d0e6e04b4007819b036a06e40db865300be02c42f386c50c4e165c68b8de88c370e6c30d85c31529186e4888327073601e403f805f03c602c42f386c50c4e170c2e58a811cb601fc02f80b10bd21b1c332839b0042165c2908d17075a004c6b04327864e04ac7178079004201fc02f85990b3602c42f486c70c0a187430d8a85051a1cdc096800f033606d40dc81b70ca7285c6ba8a708c3717ac36086130bce1b14313839b00be165c6f64327863201e4010807f00be16641cd8e851bfa2a5409f80b1135a17a419b83310d8e2a8454b86050cca14c467a8dff064e17861a5836b075906260da8d5680f304ac01085990b2e062403c8ab703d62aac1fa85b3872e07c430d8a9083e307f42f041eb800e2a0c55b85990aaa153418c8497096620c203cc189025601fc02f85970b360e6c10285e1058a14a4548824f092601e473f8a831b16079c55981410b9d01e61028adf155a0e6c2cb85290926377c55a805f066e0b8418f80790ca50626095802100fe017c553813f03122adc0f880b10bd217ac2f685ef0d8e1b0435986910c0a187433285fd0d1e1ad40f58aab07ea16cc70b8e77152116ce1cb806d154e2adc0f8813f00422a0c53d8ab30a23114c2da83e319f614ac2888493065507ae0958aa7027e01fc02f8189156e07c405885e90d8e1994010859903d6385c5488a3319ee049a0f5cd8b156106260958aa7027e165c1cd81eb1c2e080c73f8a910a4a06242988337156907ae095839b154e04fc010807f00be16642cd87f9150602c42f485eb0d8e1b0430285fd03d62aac2e18a7b1c3216cc55941eb82562a9c09f802100fe0c647428a911c32062409683350192032c0f54d03851a095c47043f58b32165c68140a587c60fd404c8a56800b01fc02f80b10bd21b1c3328021006e001401c834b1aae289c1b581b50149355e03f805f1aad29ee2cc845d07ee0f8c53d4abf9b66269a558c3190a9a15542598599154e2a0c55b8ab3149316d424b89aa831301fc02f812b1c5e02c42f486c70c0a179c36285d5032a008470c8188935b01fc02f80b10bce1b143138597150237ac71840c586322a7c54d8a4705c203141f586030cba0c724d4c5990b2e26cc4d68509135128ce553852f156d28a67228dab157d082605d80b50b2e166c0d981af029206d46be41eb94922ac40808a32825700842cc8597041204ac0358e1703ea07ac1c38a291cfe38b422680bd0ec6142c3af4e2d872600846b78adc94530e1c0fa83190ca204846d641eb83d60b3c488cd8b0ec107ae16781eb025607d470b806b0412008403f805f142639fc73980b10bd61b042fe8a29122238846e64a29889a194451480bc9c4316642cd8e3a9b9b16645518a9515c716d43b180bc94270e641cd84510a1a26342978adc931b0e5c561452f8b32166c14685b5122d14361cd839715c111461cb8a9883d704ac0fa8e170042166c22882c5049e097c4c6812102ba07ac2868acb0a5d2636228812b03ea166c162825f049e385c010839b02ba07ac28683990a5d143618c854d0aae110c200850c83d7114409581f50b360b1412f8e17004201fc02f8a470ca207ac52880b11c3e38d42f4450d80fe16642cb80cb07d626344c8850d1b99114609581f51c2e008403f805f1426048471080b10bd21b1c3328ae31c5a01fc02f812b1c2e07d450981211c4202c403580210b32166c2288e3b851a1cdc05e4a138256385c03f805f14260e6c71080b11c760e645634e3b8bd21b1c332839b0256385c1cc8126942704ac0fa8e17004201fc02f839b1c4202c42f486c70cca284c571ca95089a194470f8ac4942701fc02f80b1004216642cd8e3d08a317b4359868f004215142cc854d142616d422885c10b7e26cc4da82d70a761642514c87b158924460fa8e1700d600842cc85970b362b7422e8ae3122236ec14689150e6e135c5148ad89b770f8c02f8a9907ee39745234add8b32165c2cd8add153e2bbc68d828d1b762b92716c5e90d8e19940958e171b16049e010807f15de2a7c0938ae51c3f0b841a8452f8a5e2a7a3b0c13f02822b1a03cc6c50baa01e23aec76103ee05741c9838d0ca236b46898ae482570b3c09540038bce17ac36286c10baa184c02f8071000606120cfc19f153d173e2e780b08d93079c6ad412b804216642cb812b0d920e1c0908de70eba391a364c12b0d9236866c58ac68d9304ac01085990b2e05046d08121089a1d74561806d1a362b1443d80bd03e61b2243dc5990b2e022471d875e8ebb113454285990aaa15342cb859b0632125c259875b0eba269c48989ab017a14140f989a9152a085c0cb887a9b4304ac542802100fe017c2cc85550a9a165c1ca839707362b1456184b31c8a113417084970162269c4d585eb0a0a1b044d486570a760c7c19b8ac8825700842cc812b070e11641c385990b2e1d841c98aef07220e347298e328ec30e1c090412b9b1600842cc859b1b4204840958a8d151e16d448b87610ec602f41468e1e825704fc03f805f1b42048472280b10bda1acc34780210b32165c2cd8e430632346c0958e41051a245471689169c8301b472f806d027e048401085550a9a114c1f18e40825704fc03f805f0162)))) (q (q (ReplayFast.packedGroup 6 0x2ab41c58ab280f3081403c8adf15360e2c0934077800a00842cc85970b3601dc0c48393040e0a3448a89170a1605fa103c00503120e4c6b78ac6831301dc0028387031201ac6bc820315be081c56183891589081e1c380211c41062603b8005015a02bc1c3805f0b3206241048e49150a2b1c561845d07ee0f8c52680cb1cd217e42ff86c50d66175430a80711b3e00fc2498206856f0a343fa420980ee0a342cd80210b321fd20c4c18900ee00141c38599071e082422c8ac6841300141c78389025600841468d6f032a16842cc859d0b362b9469e81d7144a06be0dc8866831304ac002859903120fd41c58cf715650626002812b071e362c5594077800a16640c48393035e0e441c68cf70b32165c03b41af8b3205fa0cfcd59156d062600280790312172c1c58343153d06261c781279b162a7a03cc3870b85003e2e18a90800b04ac0108079000a003c0ae80071452049c037c05f00de16642aa854d0b2e166c3fa8835106614240cb84d70a0a20c468c8d1b0965049e0958005001e001c514815d00f2008403f811f00be16642aa854d0b2e049c0f88a81106a20cc2848505106212cc18c85cb1b6e35a405885c70421049e002812b001e001c514815d00fe017c1cc8127016205040cf4127800a166c05d82c5049e01e41cb812b001e001c514815d0bd61b0409385e1025b017c1044127856e2a02007c00500421664102839b001e031603586f90179003e2cb8005040a01e400781df018a0e6c292852b00fe017c6c58a8d02823552062c079001e077c002859b040a0b14127805f0b2e356c30786c50c4e084c009c52b07361492007c0050b360814162824f00be0e6c6ef8adf03e22a8400784a704be2b2c54c83370189003e03c8005040a0e6c0f88ddf0b2e14a42498adf1536166c162824f00fe047c02f85550a9a2a046c584af1bb6173c6db8a4a800b01e4095802100fe017c2cc85971222001470b8e4d016217a436386050c3a19940c481af024e003c2268ac31a362b1443d84d706a20d3c009836b033a06d40dc80a3143d003e5098e4d122201fc2cc85970b360a3448a8737025a003c06480cb033606d40dc81b71442141c73c852f09ae2b746898ad8824f06bc0c4891100fe017c03c812b000a385c72680b10bd21b1c33285e70d8a177c01085990b2e049c2268e1f158a022c69e83951246287a093c1af0312244403f805f00f204ac0028e171c9a02c42f586c10cae17a436386650c3a181401085990b2e166c1468915122e1cdc0968011001e03240cd81b5037206dc22985070a5e1424093832107c61172283ca3f144e29fc02b809c88a7166c2cc8021051a1cdc48b807f07320e540938e650b6a027451f805714fd06be0c4891100fe017c03c812b000a385c72680b10bda1acc34785eb0d8217f401085990b3a2a8c54a8327035e284c54c845308ba2b742da85070a7a2a8429689b28a0f01ac7054453954600841f18dbb08a62b72193c5a105b106be0028e17152a0624488807f00be01e40958e4d016217b4359868f0bd21b1c3028021023e166467b81051c090626488807f00f204ac0028e171c9a165c1018189035e0e6c2948d79092612845618e55159106be101806b004216642cd828d0e6e37720c4c2031c2e165c1cd85291af2124c2508a991caa2a82002c911004201fc02f85990b2e0c9c72280b10bce17a42f586c50d8e1b042ea86050cca184c0d7800503122b0c542844d1a362b146cf835109260b7c103ccfd15810626488807f00420a3409680018002029602f8070800b06bc488807f00be0c9c72280b10bd21b1c3328079004216642cb8005158626345428a951a362b140528cfd15820b7c1a5836b0755029604480b10bd21b1c33285970b36124c6af8149002606c41a581b506d6084429583ac800b06bc488807f00be0c9c72280b10bde1a4435a85ed0d661a3c2f586c10bfa00840028a8f1512291403683970a222a32002c1af122201fc02f83271c8a02c42f386c50c4e01e40108599040e02240c489ad016e02ec24980050a0e20d2002c07900fe017c05885e70d8a17546a68ae1000a33f403a8ad706720cac0528aea840f06bc193812b004216641038aa30b962a64509834100da286c5718adc935b022405885e70d8a189c2cb859b1abe05245434189811201e42cb859b031106be488807f00be0c9c72280b10bd61b0430985e90d8e187430285e70d8a175403c8319035e26b41468a85089a125c6cf49ad8a9a1554259802100fe16642cb859b122a245c39b812d1226003c0648509033628fc55e81b503720164329c09d144d06be2a683270aaa0c642598e45122201e4010807f00be16642cb859b035e2a1454a844d0112125c4d38d5f13560524282861b836206d410841af80420c9c2a68555063212cc488807f00be391405885ed0d661a3c2cc81af151e2a042f08acb1c9e2a322f0c0bb148506be193891100fe017c72280b10bce1b143138079035e396c2a68555063212cc01085990b2e178424b8abf13511786010831900fe017c05885e90d8e19942f386c50baa166455e8cf515d20b842f041af864e15342aa83190966244403f805f1c8a02c42f486c70cca01e42cb859b016a02ec1cc83950c3606260c481ae8c372a8c09384971c7d0c9e488812b00fe017c2cb83270736186c71780b10bce) (ReplayFast.packedGroup 6 0x7a40f38a84800b01dc54a40039ae20084002859b04020b1412f80030b322982002c0210b32165c2cd80130116001412c813700620da405d8dc6800b004c04580750006029c0558021000a16642cb859b14b6297c0588a5d03fa0b140d9824f006604b41b440b180ea001452f8a5b0b2e16640098d1b068200846fb85550a9a02c40ae84b31b7a35fc3e88d3d1aed02c600180a7015600842cb859b040a0e841628525049e14ac0bf40139ae201d400180a701560084002805f0b2e166c52d8a5f002602246ae81fd036606d416281491b01004e0028003014e02ac01085970b3604ac52e8205058a093c009817e80eb0b3c0104071874e2b3a001c003004201c450c8d71000602c42cb85991a360084002805f0aaa153452d8a6714be078403a815d09660e4424b8e4b0e0a3762058cdd70041000e0018e17016235c4002812b14ba077c0378a5e816335c401080030b360804162825f049e385c0028a6902561f24520806f14be366c1c383891af2299a001c00300e335c40618021000a3822001c0031ae2001452d81e103de297c0378a6e800735c4001800514be29a452d80710716362c5354071800a29a4041802100be166c0588dd90bd604ac52e86c1040a184c6df82c480070084002805f0ab215342cd81f7058a0b2c127826704b229a452d808300061d740584021804200146fd4021804200142cc8071019a385c0908d8d024e361400741278b2e166468d808b000a166c0c4812714cd06262cb85990116166c0c48127000a017c2cc8a5f14821f2453780c3072202c42f586c10cae0e546e082db05ca2994198831d07c60fac22e8a6a8313001402f825914be1f2453780c3072202c42f386c50baa0e546e082e51cc503360388005019a003c1cf819e819b00843fc85970b3201c468d8341000a03341fa8a671512030c12c81ea819b008403885970b32022c2cd80cd024f04dc0188dd4819b1fe403a8341000a017c5378a5f14b636f41c880c3072a37041728a65066238c42e8800b030d01d62cb85991a36001402f83a11d12370401882e51a76299452f8a6714b6297401f8331018601d42ea86c50c1e367c24984950a4214c45364071824e070c0c48127004239146b8800514de04ac52f8a6914ce296c041838d00e2050c0078d13148101c60618089000a37dc02f85970b3602c42f385eb0d8a1b042ea861300e2290412b85cf030a140c0a4861a80e3030c0028071019a361c515407180da0224002805f1c6e01c452c8037007e054c01a82e314c9062609381890387385c6b8812a818b031452b4189824e00847228d71063215342aa84b31b5a00142cc8a6f14d2296c0c484970106001452f80c3144629ac2da884c824f00141cd8127038635e46b88a66838700841cd81271ae2070a0f5c7fb149d070e3fc80050b32297c5348a6714b6030c0e1845d07ee29040f1c1430ff5070e00285c314ba053c0418a5f0186017c2cb800f14d6283c0588d171219049e6b88126833f00142cc8459001d049e1cd8021000a16642cb8a5f14d2078c0418127040614a424984a114da2b540c4ccf7001d049e010800514be166422c800514b637bc0ff8a5d029e0e2404181e30186017c2cb800f14d63a4c6af890b14d904867178e4d152100860028df70b32165c2cd806f0242298c2268087026e00c401084d71baa2b12010c121004207cc54a412180de048470b81f5024d048609080050b32165c2cd8189033e022c68d836914ce00c409b419f831201bc0908d71000a299c095806d03310626090859908b215340378555063212cc7228121000a017c2cc8597001e06241a0808b06d200c416d82e51a7629945378a6b1b7a0cc41c885b5063e1dcc32b86c10bd602c405f8d3d1421062603781211ae215342aa8319096600145378a5b14d604ac2da8497011207cc3b880bc825700147334121824202ec0378e17024f35c40028df714de19446f14121800a0e6405d80b51bee16642cb859b024214340938137005e06cc22884d70ca20e5c56c4127872e299a090c0bb0ca20014007806f1c8a35c41c380bb016a00146fb85970b3629bc52d8a691bc6020c0e181b31422052405f844e818b135c52340af9546125c540407783da2a02037c39b0241008600285990b2e166c5318a95010e365c09b400f8286051c52a825914d500162cc859700420014061800f00de3a640428d3d0c5e01dc0ae81eb0b662aaa03bc20507360b346a5406f859e003e0378021000a02fc00785990b2e01dc6c58a1f089a2b1c69e8e7a80f32a1422685990aaa15342cb84b31586125c4d340778b36166401082b700df008400280c3001e16640378d8b154e2adc7138ab280df008400280bf001e36646c58e0700de01ac70b81f5153e37342da8397142639f454f85991c02041c4c883e5153901be00280bf1c46362c0078d990042166403780771c6601b47138e5e80ef16642aa854d0632125c259875b1cc226aa037c021001e16642aa854d0b2e0e5c2598e2b092e269c4d5806f0a0a16d419b8e25135101be2cc8946801f001406180210b32166c1cd8121001e0adc5534005804204ac0028387015e01dc03c815d000e067c1c881f100de39c203cc077000a0e1c09580210b32165c2cd8205058a1494127852b00f22b7c06280af1b16049c0bf8dcf151905fe02f8acc824f)) (q (ReplayFast.packedGroup 6 0x22c1b1434f81160d9a1a4c59709c9064e0358192832301ac0c841b3811206ca0d5c089035506b604481ac868f022467741b1811206c2151c59b05450d0e2b1858e8657159c1ed43298b3210d2193c59709d10c962cc8436863f166421c431d8b3210ca07ec06901f9027e042809e8147021405143018aca122a16dc56509210b2e2b2848e857b159c1f042bb8ace0f7215bc56707b10aa62b383de854b165c27342a18b2e13aa12fc59709c509262b48248849b15a412642478ad2091a12dc5630b2109662b185928413166c15442078b360a920f8c59b054107ae0438cec8267021c0994131810e04c20f4c06d06510746036832a838701b419240138682004a0d7c0031ba1067e2b48d0c83370bac684418b800628220c4c003140905fe0018a02826f000c4ff412d800627f2095c00313f1049e00189f2824b000c4f74121800627b208bc00313d5042e00189e68213000c4f140fb8006277a079c00313b5033600189e4818b000c4fb40b18006281a057c1d10b59029e1028ddc813b11d401a40998186361a047c2b303a901e609f806304ae03ca03bc085013901c622c845b078610e2027c0c31acd010e0f68063027e0aec0218d5a808f16ac16c40438c261b04324402180422fbc1298c6c8043095c1288c0880270b3c002cd71002601e400980051c2e01bc7334013802600140108aa71c2e2a54562800313ee16842ac854d0b3a165c021810304ca011c22684d7009e29e40ea81b70fa5013e00189f700d6363a023caa71c2e2a5403585a10b3a080c0c7815114f207546c581b71a922b1a021c01300ed0086001808f13ed004e010804700250086021828d008e001470b8071000a168416c8021003a013a038c0030b32282467b8070809f385c02780850b42167401081511b050086001802113fa080c03585990a9a166c2ab818f04b6362c4f18cff140a1004487404f800627bc2d085990b3a075c67b804e8087001470b8043008f0014037813f008e0264047c06b0ab2153455482d7003a023c7014099800627fc72c8a08808f001470b80030b4215142cc85590a9a166c4f6809914e6040c5238117021a01840658e2901e62a4c1238265146217e402382390d8a224444a85f30246038204cc11700d615642a68d45011f040c132407b82a205ea010c3a51af10016010800500f3000c00989e4804316640108ac519ee000c4fb8a850b4215142cc85590a9a2b1c211807704c62ae46c9810d14f2091c51b8239112a09540818a4c80ef000c08b89f680eb07fc29440218b3233dc0104071800627b467f852f1409008600285a105b200840388117000633fc50285b50b3220d2038c003022e2822010c5970b36008404481ff036600946ee4021800a000c2d0802100e227fa010c0050086004c0104071822e0b62010c59919ee000c0108a04809f000c2cc859b19fe06bc4ed4043864e000c6e44013822e0c9a002c5970b36001404481f30366009474580050112166c2cb81f30366009400980bd00de29bc52d8a630ab215542a684b314ce125c021826b1482095c48185b5073229aa021c01300e2298a009c59b000a165c04481f3036600947458005032a013c7038e1514f2010c542806300de379c2268ac500fe166c2cb808903e606cc0a48ac305c2125c0098a4d019600542e286c70caa36746d04013800627dc002859b0b2e02240f981b3004a34ac009404f8b3600142cb808903e606cc0128e8b0b3600142cb808903e606cc012806f009e007403d404f9a56013a038c59b000a165c04481f303660094695806f0b3600142cb808903e606cc009804f8a9a155425980030b3227ac50489fd19fe29245024013805e00942ac854d0aae042413180fd02160fe2007cdb1012d00162aa854d0b2e166c002800f1cce04fc09e8761158a2a1454a844d149a344c26b84b3158601e424b8125123d003e0278a630286003c0098a40809f04fc09e8761149a004e6898070800b1f2400185590a9a004c135806f1cce01dc027800513ee2b14542844d149a135c03a8255022e2ae203ac5990b2e166c47288f302461e82002c5590a9a09ac00285990b2e166c1468075151629445748063029e032c12b88e711ca16d42848ae503160e8c22e861707c61a4430080fa80eb15642a6826b000a0c64047807504ae396452b408f851a16642cb859b0e421c8c47088e5068e108c06284d70692032c5478aef15a6053c22e83e3013203ec2ff86b30b9a188400a819b006e023c0da8652809f01dc0378e670a9a15542cb859b0966013c5628a851586113424b84d700f2247c09187be809f15340378555096601dc7338559002609ac2cd828d009e2a2c5288ae91b8a095c471404f80ee01bc73380131b16013a03ace59151d013e03a8067009d01de0378e670ab21534009826b0b322a545408a471546095c03b831919ee166454f8e6d0b6a23da03bcaa30aaa153454c84b3015e16c448140758ab2153413580030b32166c4f589e313ee33fc6814013802601bc733810300e9013e14685970b36013c26b89250b6a0c02027c54d0aaa12cc5708aef0846013c2cc859b051a14bc4898a8f092a2bc2027c53b009e133203ac0030b3215542a685970b3627ac4fb89ff14120a3426b891519fe344c25982bd13f9008621180030b32166c71e89f68027000c6dc4005800a) (q (ReplayFast.packedGroup 6 0x21436783ef0db231c412982c518ed0fbe1da808b0112021c1f78be117ee19fc0cb81b90d7a1b1c600846104a20a8236cc0b304aa095c1628cae8d9f2e2c5b3825516ed109e059802b031d0a3e1f180b508aa089404387170d9e1c4c38a8123076e1114620842717c2094c14740718db202d404580870dca01c419246e5887a02d41d546cd8e5616ec39843e187c21b2e24783c88d8b13d42d646c3864e0a8427685268c2f0a2c39086170d8616f435d86ca8d83113431a46bb85660214044821b0e091ade110823c8c2f0a2c39086b705161c8408286170d761b3416686e502461be421d875d0de21bf408d870108261b0235dc2d7036a021400c802b059a1aec14686ed1aca1dda35dc1b5003200ac3d04617820a0a2c39081b50db2006401582d7059a1aec37281970ef61c9c30b86c48dcb02cc015818f0112021c5ed8c2d186a095c3724701810a02245d88b7902721b32376c1bb036e2dfa362c2d30b5a022c00c8089005605ec07084f50b7a1dd235dc2d3059a0b5c059802b031e06d404580850032022414281770d9a1aec376828d0d8a038438087768ddb06d400c802b02ee021404487670e0215942d684fb0dda02445b98b5f04ae2de2362c1970d891e863bd8d650e4d1dee0428087037606dc5b5477796da06e462b47018dc20594380477388ca11f236cc0b301160b1400246c78d8e1b623b5c5b70edd1d9e6288be304ae31323b0c34508491c8e045808708761c8a3aec02900321d6e14280f08e73139c33d4727810a02240438b69184e06e46144723877a0c7a082c6bf005203f408286b50e431dac2dd877a893b12742b0470589f2075a365c5b70eed1b263b182b90e4d1b1e091875e8d8b16fc3b346c38b7e1c5a360c08501120a345bd813917691afe2df86fc8c8315a432043c387860c7a35dc5b70e611ae62be82588d6f16dc39c46b58afa106c12c46b383f605640c846b1903e2044354c2fb1005057e0af81610ac11a9e0a88190871b0e34170849700c91a96041838b0a151a8614e81308d3713540d6469983e607040a981aa8d1b01a4346469388ca1202348cbb9177a135c5d7468f976a135c5eb468d80da0fea342c42306951a0604481fd017901860308aa48cf3016c01a466f88e6160c2b040a1859613ec27e80a08cdb0a741b446658afe09f412c4663857e08bc0f846618512092232fc46308f9196e1da8405079510de21b86948caf03bc14282488cab15fc265825a8ca713b42d6462f8516096218bc62f06e10c36186801f062d1946172830e8c9f0d0c2a7836288a31574165436f88a20dba326c43b077a0caa325c2291a291926142824c8c8f0eec1954641856216b231fc2b1049118f6235825e8c7310f41ad831c8c5f10e4334462788de00d2312c2170179188615785ac8c3f037c09d461d83460d22308c1a303e1183e111829080431844010860f18e9129e25380628853119426e4063876e10a2005c0630cb636943e58da90016061a30dc01b02ed050e21e831e80ab015404f413f827e04f430d413f827e2f7c0a28c46827f050c09f814717c1186e0a0813f182d185e2b4856502f91856238825e8c27184c65083391939184e1988335193d18460108c128c1f095c12a8cac8c1b0354098442d89fe0e120f5c42d03d5182e06b8229026118260a182571ad9164e06181e7029e164a302c0cf026118060bc817b04560922070c4ef01c10366098813501b20c7204ec47701390bbe17782ed0ac101e612b80791ad6061216ac2d50b5917fe0a58e371a0e06122fec227048d17e627883268bef11ac180425183f214cc10e404384a2010a29cc5390b5917ce05d83aa8bdf14ec1d741cb839e072c193855d02ae11ac124817c8bdb145405e45eb807602922f4c2550195178e228836c81c311ac19340938126038428685e28b6b13b419343dd8b6a0f722f3c43f0655178601c80a48bbf173c1d745d1872e0eaa2e7c5370b5917361c1809e8b970b8c18745c78ac616b22e2c0f51b2217ca2e1c2050a4d164e0dc80390b2516d630a83f704e116ce2448312892312441f045b1870616b2174cd91019509a613485e285cf13cc0eb41d385d20b9c2b040af83a602ba2c9c1290c3e09a66e980a484c309842a98268801f01f4007459180c6357a1ffc0eb07fd163e03e8e128a8b166c68f454180fa192a1a6c1e70c2106760018cfe80e7017c039418580c6061204bc07d012d04a6040819c80ff01fc094409380fa024a190c083069901960328320830f018c0c340f580c203d207bc06101ed03e603080f88697020c1a5409580fa0252297c6c30d4914b636186808a4b1b0c34c45118d8218f2286c6c10bed142e3628e508a0f1b1435844eb8d8a198a274c64f0c8d139e327863889cb193c31244e38c9e182a253c6930d1912463498684891f1a4c33c448d8d2619ba245c6930cc11176349860888a71ae435344518d7219b2227c6b90cbd113635c869a87bf1b2c1ef44398d961aa221bc6cb0d4110d632686b688671a4435a44018d2219021fbc6b30c7d0056363801487eb1b1c30643e18d7e15021efc6bb0a8100562e2801487bb018c36440cb819601846c443db80d6380a1ecc2ad1a610e8e1568d2e870f022469243698112349a1b3c06d19e50d8604583608143021405043638aca1232125c5690495063e035818e86a3) (ReplayFast.packedGroup 6 0xccc6628c0d18e62e34041814507d602fc1d7800900023262004c06b18e601a46068027002e0c3c1b98cc500ba14d466681ef00120e32199c027002e0b1c18983fd05a31c342df86fa858f0184006806d00d20f545df8b9f08321cea087c061004e005c1e9837d061d018605c8061021e0b1c168837d07550b46036806705a22ce419c8cb085a30cd41968b36858f043c030806d00ce2f0459e8cbb0ea20cc4659410f80c20034221868d01720eac1be843f058e0b44145810e85a301b40338b0517a20cc45e542c780c202e438c83aa821f1a0c314874080c30b4400683330a72000c221868d017201b40358069075e1d24352806119422b6c60e8c7d018607842e78145058d018635284430d1a1d2400183310e2e043c10840018186078428580610baa0002352c4430d1a1d2403486a5066e1cec61146a588861a343a480b9075601b4035806900ba328460e8c7d0eba030c0a281e106e60e046718b990d4a00e42ea80a48e931bcc20586fa8a730ccc036800d08861a3403485391976302c39dc3eb0de514e6036800d08861a340348335180e0f9c3794333801a110c346806d00ce0ccc59c8b3d07ca1bca199c10f00da019c07d8b0315fe27745828333160e02e41d782d30b9d0b4605b806d00ce1d241688539160627745828333065a2c1c39d8b008a730b443a480b70a720cc419b83350b262f545e5873b8a760dfc688821c8a7301b416b8bbe85a314e405c806d0ec60b4439d476385a202e4036806716722cf419985ef168114e63a480b900ce043c3b189f10a720eba3b1c0b900da1cee2f7873a8ebb1d7466e833d19bd1d7619c833b19c91d6e1988337066a338238bc75515a10b1e3fd82c719a50dfe05c837f0e2e0eb2314c40f080e1d2a134c0c300da01ac6278b75007a06f4134854087eb0fd43144759865a2cc23abc01700ed1d5601380170ace15941894751804e005c1be83d7061d1d2605c8067004e3704009c013026d1d165a0832f166d0036006873f867e19663b485b70ed9002632c8da51a1e36a400480f48e7b11a41b147198046005c21f875a8e2b134c268846905951a3e2dd877889631b9c098449385c20e2405c849308b611641f184210e2a0192256c4b10a9e12b2006c33f0019191e21f86468b27009c00b85670aca0c4c51c421181720eac1d7853b086a19fc2c98bcf176e030c347821117920d361ba86e6842301ac5d4849703de0e440348ba101720eac1b583af0a5602dc02e8023004a020c170834d09aa135c5d981ad036a0abc10886ed027a04cc5d1468f80d62ea45e7849703de0e441b5852b016e00943478bc905c20d3426a84d703662eca347c06b175214ec5db80c3179e07bc1b580b7004a0dd41bb85cf16b60acc0d58bb3037236d42f285408b2714ec1b9838106fa173c15587190b26046c5e94593855602dc01282b30356046c5dd8b5d0d1e164c5da471980d62e9c5ac82b300d62eb45d580b7004a06ac1528ba50372135c38c473b8e760cf419a8cbe8e7732ec19b8cc68e631cc419d8331197d1cc6658833719691cbe2ec80a48b67009c00b85b2801b16fc386400b80160034032472b8046005c30282ad01e11ca618e81328e4f10f4389472186b6097a38bc027002e13dc27a83108e2b38e41a547018172009c3804713804604ca385c16509051c0627b84ed06a11bfe0f781e1168614cc59746f989ea0c02320c43d0c811bbe2bf86e98502096a371c4fd0b591a0e341840508221cea341c73d080e1d3a1ddc40b08221bcc1dd86ee87fb02e434143bb80da01a41dd83fc8d07132c1d7433f85160cfc12c833f0df201a403683fb0af615fc37986e90dc61c0c18d86828df302e435c845a8ddb166405c83ab1a5a19fe05c83af09ee0eaa19fc41b0cfe1bb437c84cb092612d4201841d067d1be605c83ae8ddb19fc05c83af09921c0a33fc28b0cfe1bb439485bb0e5d1bb605c841b08b61a0c12d857b0dfa1bb418d86f88dfb1d542dd874e8df31dc42dd87648ddb1cfc2dd873c8d0701b40358069197a307c12a8c7e8cff15fc12d4619855a16b2228c4fd02e21144123459188d212ba227c017004a05f415a817a867f1ba4381833f06361bca19fc6f30dde1bfc1da82fd1a6e0cfc2278682892315d42488d36886b02e433f400b83c2002a0c3c14b03de061a03fc0c9027201fa219c15b031d0d36190850f0866199a105c4970106135c0a78591030e0d3430c820b086a143a331c2ab0cc51b9e2cd82ab0b591b9617e846508f51b7617d84c108f51b6625c846308f61b561b686cf891a1a72328c3630602016c32846cd88721362364c50308ce136235fc0710d7e170437e46c7996e2d0c1988cc08d872c84634833118d51afe35d870a8d7b021404484fd02e2076230bc41d04b101c603886e687df02d4059808b0112153c2bd86c2851f0ac412340718d7e1c8430b86b500e21d442dd8756832715ec12d407187c61b3430b8105016a02cc015808700e21154147857b03260b1435e83ef084e0ae436481230db9109e6578c1704aa31da147c61704b2107430b842707c602d403884550d9a0414043828f0daa1d243a2844502460fbe6208be104aa30ca147c1050c2e1b34038828f04b6109c12c840307c602d422a83ef0d7b1af43ac844b0edd1af622284490ec519fe29883ae87df15e411281050166))))) (q (q (q (ReplayFast.packedGroup 6 0xcd41988717000602e41d5867f0b5a01ac1be82cd04fe31ec66882570e59020600685bf0e7e110c1f5868d0e9d018605c806d00d2009c00b83fb00c20c3c326845880930004024800d07d2037405c83ab00c21a0c3a78741087e0cac2a883ba80c301b403483fb0c8e110c19f8211082210543b4404980ce28040358b2502fe005400080b9075619fc16682d3169216b412b827f050a10fc39286d101be1c6a00ac09501020054301865d001a019c59b82dd0e8a01a4585806b164202e403684350d8e0e4424b806507c60fac22d8b3e802b02e41d5800d00ce020404a874501720ebc0358b2100d22c2c00080c70c122cd44f8812700922be400a83750592173a024c38301720b242ef4015801a019c04a8b3b0712020c1b5800101022cdc02482dd0e8a01a458580c700d62c844f881270172017404680150cfe0e141d785ab0dfe14ec0308b2f162e030409e8e1a810300040338069012a2c2c063806b164227c4093800d01720f5457c8041058e0dac1b9837d16760e2417083af002a17ec30480ad166a051409e8b3f162e07242e78b4109261254381401580fa01ac0338b21016e01740128e351b860054040832102962ca426a8b1b035a06d40e0809701822cba056c09500ce00040358b2100d22c2c4f882c7001a0dcc063860901ea2cd41f183e907d62cf459f833f1a0a107c1de814303921bb204ac00d017201b419b8095017e02b43988b8d07020eaa056c095018602fc0068331015a324c1ea8b7c815b02e42f74095800200ec04a80a481530dfc3aa80b9016e14ec1d6821d06fa344204ac00d066e000401d80b9016e01b4035806900ba00942ea85d709d6370c04a873118e6303406383ab06d60dcc1c08cc5171a0e241708321012e020426a81b5035a323204ac0950bae370c2ea8507000200ec00680b9016e01ac034802507aa02a45f58b6107560ebc21a836b06e614ac29d8c0f012e30245fc8391092e079428784d7036a13540d68bf481530dfc3aa85d51b22000401d800d00ce049c05c806b00d2031c08783ab075e10d41b9837d0b9e078c07a80f7015202b409e8181187e0724010418186d617542758d730bae01ac02e82e10696019400a842103021c4c61741e3801a02e405b8023004a0f8c1f5833f083e0f4415582b3026206ac0a182a508aa1c1c6658cc309ae322a087c06700020374072c069023902660a283eb01e90256006833100d631a42ee8a770baa141c6bd80b9016e01b40338025075e10d4295853b0d8e324c1c8849703ca083c6da850f036a1a6c644400d800202e4036806b001a039463580950e620ebc21a852b0a76330464a81e50186176404c4095801a000403680e5157600ec05c802306fe0eac1b5837d07022e1c05f80a50bae370c04a8139096230f2072c00d000202e403682d703c6046c0878ca1067a328c1d5806d00ce04b41ea8b81017e1d5405c836b06fa03942eb8e37071a3162072c0bf00da01a45fd80c700d6319c01d80231b8617d404a809701ca04e462c8c3703760a4c64285ff0d42095c64d410f8236078c000800d07aa043c063806d00d609a4199833d190202642ea8d910c120b3466b4333859a0cca134c10f017209a41d5438d8912113c2ef426986d6031c061803b00da02942ea85d71b22370c2fa80e504d218241c682cd17210e360368025012a025c09c8115036a06e41c68c2b0cda314a072c017004a16cc244817d078e08dc072410f818600ec0368069002e009460e833d014a30842eb85dd1b8629dc1ea8b6307fa0dac04b81b5037a043c5f243fd80d201b40358bed03c202e40138017075a0c442958489041e06f45f243d5802e0e0404f438d80da01a45f28c61018e18220f1c00d05ae0b34036806b00d2046c30980c306660ce460c8c7903c6333a199c0c300da01ac0348c1d18fa334c0f1c1e103c50a4e036802303c207b40f38c9b0d423212030c7270b9d0036036806700022ce40068060810302040a7801480c301b403380610526104420a828b0ed10a4e033806d01ba008c149833302662c62199c06700da0374149833315f6100c4fd812d002e027c03b84ff071a0e0c1ea874d0246188439a43d589fe191c3a181230c421cca1c6c6d70c8e1b4a199c06700da01a458880c70e262c6409e85c501c50a4e201806d00d219343a083fb08860cfc108c747082e1d2a071c0410272038a105c50d0c0d0726011829302610036033806d00d22c4459c800d00c3046c5a8400d87ce0026205840f067e1da2000c061023602e41d783ab00020024006806d00d601a4033805d002e049c4f88b3916422c2c59b838f0e8a05141f582dd086a14ec37f86c7165e125c032865d04222be42e683770b9e2cec3ab820b03922ca2108c07d03c203042f8400180c2046c000806100da04445df4115837a025a005c46906010006198800d071e002403080b900da01ac033805d066605141f581150e6231a41d784350a761b1c64984970186002c000411580c20024198833708060454001859304222f32199c069180a04545d042c781720eaa087c48902f50026030811b0eaa00340368067004e005c093810f06fe0b1c187837300122efc199872b0b590cce0368cb9088630f419284230ded002603380610012044457f4009801a0e3c0138017058e0c3c1c08373017201ac034805d066e) (ReplayFast.packedGroup 6 0xdbc31a452185fa24c2287c2ab0b8d14362b186e689c7037c1b8866b0ce219d427183cd0c3e0ecc08f83288843059417f8420870f16dc06f888710e6198c23282ff10ca012431a8637089a123c1c340818066007c040450b88ce142426c43378b7e0cda283c5b711a514163d785bb0f5913ae4af85bb12b913a643b85bb10e9137e3e085bb0f69002600480f489bb1eac2dd87a889ab1ef42dd87b2868f16fc1a344c392c616ec4b644bb911a241c0b28221047d12c64b285bb12dd129e4e885bb137112664b085bb12d512566fc88d889270aac11782bf054511d604882ff062e10a2179c48d06e1020617982e501011156360823e886b1a7434f84e7091e10d411f445183aa113e0eb809f80a6027a21ac53f0799108607a84138d9e0dc21a5c34b0b7616fc4c44025804a0f8e1ca83aa87a30e4c1e2c9d7073b16ec4e143938b7e16dc4e2436d8d5a12341b6438788f616241e7437f8f8e16ec3dc437b91be16ec465435388d213141b142a7878a04bc194429f8b3608bc33740af85d60e741a8409b88520a7c46940018002026c012c001087a0dfc2b2802481370abc2cd821b03aa075c1d4837b015e36bc2a5803102660a9a012c43d06a60abc2cd808b1a22086c2a581d503ae07c404d82c1017a00940be437f8b361882199c57b0965058625d8842826b160425940fb8892262a031c2e5002f107415b4001800203ec1fe80fb070e06541a08135002e05842dc85bd125626d403187c682c30dfc2db87c3124e018c4d84135870e03ec09a8d1b032a0d041ea826b066605841dd84b507260f442dc891d13461eec4df812307c61b221e8c3d113910e4e2dd85c106ff1f144d9806312510cce1bf833308521abc27484130b7224744d183930f75104e48c87b7133e0e4e091860e86ff16ec2e087c5136624a44e7812307c610a207dc38701f6022c159821b07520ddc6d7837f0726076a1fec3fd0b7216ec4bd43fd930e17044bf4387855e166c1c383fc881b0bf44ad43fd87f20fee1fd83fd0b7216dc4e343fd87f627242de89ca87f716ec2e085bf13b10fe61ba85c684d709ac2dd85c113a90f561ea88c90b7223321eac5bb0b8223721c9c01f02f907162be83f880c7048c03186450c1d04d61d081ff07a903ee0b08565028e346c1b581b507f602ec0ee81fd03e607fc09a8daf0062007c17982e501e233e416581c7038a0dd42e780cd01f606246d1812501e6372c1c989110082003a1fdc1b300660ea46d7416182c206cc05d8daf05e60b9418043e3894e1ab20b0c16102a60d8a1eac1b3006636ba06ac26501aa04ca1ddc4c708d20eea005c4c700150f461c6899f137a1edc4a683b708ce15bc14f80df0d5619d429783cd07960cb424c43bb8af612a21d6c63304810e9e282850912ad0e36282850913790e26206841712650e1e0d0808b07523a1a1bfc02502a618940ed42d38636126214fc4670a12137a12bc0df0cb501b617e8d228003000421e806d065108960e184b280db152421e85991a21012613786b680470c2c0b982ca802f01b42dc85bd11bd00060008377087a166412b804901160d4c01181470c1a047c0ca8341044a0a7c00b82d30666119426e86af09d2183c19ec91d0b6e246a199c9bb0b7226da169c9c50b6e270a14fc43d0b32158c688426b938a16e44e04225913e2314463846509ba1abc2748291043e089444b826b0afe0cf212bc43d0b320abc2d6800106a6022c19985630cb107b620884130f4d01a6208841312a90006000835306ee10f42cc8049075e005e034821b002d051e0ac81fb036501b646e85b711b5005e159801680d3006c098405d8822104c2028942802f076c0a9817c80030ddc21e83530b32022c0da82af025e0a7c14e85ad0666150c2b1836b002e01a403580f104d60dcc1c3837f00da01ac033805d0ac6095c0a380df0db61b44169826f0001051e51e8a35147228bc51d89dd028e01140f6838f017e003a12bc06b00d228745058a0d142a037c12b86d0870f1c7c2db871c86ff16fc3a542d380d601a403382d30da227d44f4825713c10d2e4be85b712fd0d1e2db87ba867b232c19bc5b711990cce0d080bc804707f4350802301790c86208841311510b8617d86d880f307b403c404f83c2013a071c0c901c50b763ad875c85a700e42c742cd8516185a05cc2b10cad02de05f8540804f165c05b8069004e166405c8daf00d6371c002410f8452043a163c4ef0c790a4e15a86bc85130a2c35a427f83f60d1a134c4f909ee028a108c39506c9083e00e801f035a02ec1a841e3872a0d420e4c3a7037f07fc05e418782ca06fa0c0c151031d04561178262821f0ab40f8410988d613bc1b140f585fe1a4a056c8070986211a054c2ff05fa200204bc15302f5025616282ab1a2901860ac838680770ad422840158512096a006c4f108ea0d6412f40098efa1e140b2877e8007148405d8522800302e4035806900ce0004006800302120054004833500760cc419b8a5317e2306c611837f07aa02a45b28bff017e0eac21a836b06fa30942d68497012a2f9c08a85e5030d0026034806701ba2c4c1968b0f00c21bcc1f28008812b1224227408d887e0aa2041c3b7079102060bb82ca8093159468840038006005608d80148007003400a80810006110c1f5868d05161d4a001c00d0102012400a82d3067e)) (q (ReplayFast.packedGroup 6 0x10fc1ca8daf05e2018a00bc001077a10ec024801700c6078a00bc00100920dcc21d83bd002d047e0b287ce8093012408ac2110137026c00040f58896111c4cb40af9a2a0a8c0fe81ac8137159c27b843f0dcd01862258992809301843f2804900c2000404d8567087602bc373409b8002018421d85670dce13e427a84f7013603d40b284650ace10ec37384f7068212c404884810b760bec4a740f58876159c37384f5094d026e1a0888f12de27440b2809108ca120417d895a80c3018404d85b70f3d026e03080010876159c37384f50682141c2db846509ee13e445a8863012222ac17d84130db901861a380010b6e0ef421d83290ace1b9c27b84f50e0213e408f82a70682018404d820f0b7e259c44088ff0122059407a409b88ca159c37384f709f216fc4b38881137e02440b284b70902197c17b869d0552117406e813a810310ec1de82b70c9a0b9402c8310803b13d423484c50601000600e84f70002166c15583f8800300041a5400985fa1b94365869c8003000400484f7042101864e885bf13750006000801d06ea0452012c95b0b76253a000c009000200940408daf07520d3a012c001004a002404d80611be60d044d789cd11b20edc06f84bb0c6218dc343848f084a0f2c22f89c48137009404d85b70739026e6f08025803a08f400e80010556026c012859b038a16ec1ba85c70b16253c0ca84a6838b0074000809b004a0dd40e2858a8137009400480010476026c11ec5650699026e2df85b7137622040b28589013508ee2db834106ca0d3c05d8033010206b41c388190122108442440018012000410841c58556166c1ba85c70482256c0cac16505fa026a012c59b066e0074155837506f500761088009801214e40048505003a00940048341032a11940e28165047602443548480847713dc27541c589f213a20cac4f5130616ec4bb40f5844209bc1b7823a803b009427c84f7001213d4134834110b622b445d8797117e22e40488465061a228c17d8371172e19a42d786cc801300941a0800909be13dc2d38495003a03d42b784c281eb13dc27a85a712d2024427182f912a5007627c852e80130d0400e800901ea14d401284f509aa03d400e8009004a169c1a0809109c60be427a880681eb009427b84dd003a002401284f709ea0d0406f80f50932059404d82fd032a0bcc2db892e832b13dc27c819500c223a449682210a82142a0cac5b709ee24ba07ac4f709ea25ac0b285210137037c21a86928013009400e8009013616dc17980af89f21f5a04dc02509f21f62004c4f7015e13d427c8341013603d40ca879100121e4a0cac2ff09f20d0406f81950b6e071436a82ff08ca13e423d84b5047a1aac28587d0847b18cc33a83cf079a100c29f859504da08f20e2c36d0a45065627c8195111501861178663057e15fc140806104c5065627c834105c221b207ac4f709f221c4439850b0d5614942c98868813713dc27a84f910de221c3c7888301be142c35586750b6e221443582f91a460f3c1e6887908060ecc0e2401d8efe0d04012826909ea13dc057819501360a7c18b83df05fe1194127809106e219ac3348525087203d423d842909b206dc25a8501095a1f9c2d78b97170a0b9418a801d07b50f7e1a0829f09ee22d42db82f311650c5e46985b711a20bce264841a853f13d427c829f05e60c5c3cf879b0013142c355852500110c5e17f809106e219a421c87e70a161f8a179c29f09ee22d4458850b0d5614942c988a0853f13dc27a88af11a6233c3cc850b01221ab424683168137026c3ed802509f213dc2d382a70e02168c107c5830b36022c24986630862083c0af829f0069026e0ca802509ee13d41a0809b1126226444d889d0f2a0bfc179850a832b009427c84f709ea0d0442e885910c60bfc0ca83df0b6e218420dc57b081b0a2c12d419589f213d442e84650b02217c26c86ab0a4a11ec25c88568137009427c8341045e026c33182bf032a018426d86ab0d5a1494246840d08ea106c46b85b711a911d62bf828104c5106e233841b05fe11ec1b884b701221e7220dc4f7116a16dc459440d89ee13d4457879901220c5e1b882f9114d026e27b84f50cc6065404d88b1119e11d43cd42f381220c5a04dc509013622d4469879f0d5a0bfc04882f287bf13242db8860878b08842bb83de85a7119c28482d286170b6c1b1830b0c4d009601283e3087a166c287834a804b0f8c21e8025075b15943734393883615f41a1437f85061952012c3e3087a009408ac50d00930d1c1bf402587c610f401283930a1a0f12012c02507c616cc21e804908fa04542c58165087a143406f83ad0b7623f4110823f0c6a113434982fd129d0eb64848221047e18d4226840d0d25045606f83410b1605943738663057e150c0ca806108520454355826d0759162e286887e8b130bf44a8447d887a143425342418b36143c4e8404981be16dc2df89bb0482037c0248635089a16244a8404980921fca120c4650b7e16dc44081650b8a18cc29282410b1611f22e2c3410d5610a40ca86628b7b132412d45b3887a0cdc2cd82ab06f7171c1bd459389721b922c7c4c90dd1162626086e48b033654431448186e21b3c240456f85fe024427145418d5618cc11f4539930a16ec4bc453582ca0bfc36a80f48a5f22342dd887c8a47223c285888886df) (q (ReplayFast.packedGroup 6 0x251207cc14100fd038e12f8327074a06fa03fc07f0416038a067c0cf0855029621787cc81330a7c673407d8af60eec2c8873d04060602032c57b0c5d017e1598210802302fc01c80a50baa36446b9807d00be05141c7809907d6354c00880f90306019229fc22f01ad14e621f82b68a6b132c297415b84ca099c100815a8a5f13d41b1452d85620a1c123855304b10be614186b4815302a417c88148a4f0bbc0e142f98d6202a417c8806815302a43584525850a0a3a1c5c38b0d090d1603a838903e1065e0678132802f148c00b841d0832266a00bc523087e005c20e896e802f148c00b841d12b5005e29285230876065c00b427d84fa34d200bc4030a4e10744da89d3068a11141dc80171a6d065e292852307a610ec293841d136a11140cb83fb05f600744e84527883a272a292c523083a275a291c5bf108113c62788720836300cc0d581b103fe003223bc4770a0d14861c185ce8a3700bc00d817a8a2b165c32945138a2e17b2287c2b506de092a286c2b10c9109ee158846f00ae09ea026c057009a0472285c5a905b112ee2a8855f04c909762b286e28423086c16c4197868a084425d41878446059412e8197030e04e411f44138b3210f42b484128a1313cc0d183268a0f0d6c2fc4505856209ea26fc0030a4e0e84193435586aa13c430a442b885604ca0f9c1f309bd140e10e819181760eba0adc15b03210396298839b075d019e03380e486f30de42d643519b5e0d4421e832882bf057c0d944df8382087224fc3f70c59074e0e9867881370dcc04d449d893e1272078c6050655014602880f080b30164078414b810a137c0ec4079829601e2280c5bb0f19035e06b813089d715f41cc44e985060982271c6510619081e10385bf0ed6081a05ac08b011216d2059c333016a02cc29444df803200ac0be42e7810a022417344a98aa615742544269810a022438242078e1e12d437786bf016612d43778089010e081c134809489bb1cdc0cb875e89b72c7c26b8b26840f022404382ab040d0ab60448087055a192a185c4fb0615136627d8300882f13e42e343338112022c07041a9833e0f2402b81a883db1aec03841ad820e099207bc0f70ace158c2b481ad066616fc26c40f78ac6159c0f68823082e2072063c0c701ed105608f883683db158c2b38569035a037c0f687b9082a136649a80df0f490f1623183c48667158c2b38569066624ea034c98100d226e2261c415098513564a58069126d130e20b897687eb037c3c143339152037c3d342918a36377212ec223032e0a420d4c1a3035205ea0dbc19b0665059e259814d04ba15820a6c201086500f606181df029a00f40db820d07ea059a25fc5a70b56075a25ec3b51a5112ee1dc876085b713ec16d44b18a261852256c1ff036507461cb81d088f70bec23d44a7908e0d2e1a587e48933203442384bf10a112560af81aa81b30a7406c40cd9ae20332246c2870b2901ce01c807281370e5404d4311803600c418841fb88d2131c1b1415982b207ec0c7427982f201ec11382790562015c124443589de10d2047c4f9011d122e155834d021e066416c448181be1ada23ec36f006a039c1244475872a145412f446f856209e42fe44658b3219020dec05b0379036e04380da88bf02240fd80bc88bb0b242d64439986e2f741f58c38886b11ac1a4433f8df616fc37e86fb0d1e1bec19f84490e210fb61da83ec886313e410d853c88530abc308442589e6187213dc22704f60922027c255009d008e27f802286a713f41a943c9855a0f220e5c1c10395108610a80bc8837037c6f84413856a16b2207c0fd045a092213fc34904fe12ca206c08501160e12204c08701160c7a202c46d060e0c021fcc2db06c611b418743c1877a0f0469c435388de05ac1b140f581ea0d4c4d043cd824a0f34079439f860e0efc15441bd81160e7a0ddc1bd190e2e0c0dd8c5a837b0fe40db81bd16f50fe65b881b918a90f0e1e1832507330e6422d43df8ca20b1a1e8c1f303550dc6235836306e20f3e02d8300879b35743ea81b9024109060a981b082ab15740aa8240879308a412443b3805e186a1cfc2e500690e760fe81b2871b08040c84195832a0c7a1c4c2050a510e1e2dd880486f70d8c2ae824686e311ac1938e1d06c50dbe115822d00690db6101819086cb0eac1cd853c86a711244c7434f92f62654203894c81a30344069856085ff15b417f434d858202f21a5c1650fad0d1e17181e8866f0e847474321898212f4405431787920c561da882685ff15c42b988f085e70c0c15442e1806605ea153c57b0b790a8e0b287d884770e3411d89c8853f122c34e426f8af6163a134c5530819098e101843284830c0402d8176802f005c674423d880a104414489408477140c4df4235918216fc46142118bc61a2a107c4f506a5071618282ca835b06b445488cb082222f20d6c1ad0642105c45141ad914a105445b4195873e116a02ec1ad00ba0e240ca413b827607c20d6c20f038a06b2107c97112fa103c49a41c58812105449f41ad929e101c4cb419592ea102c49d413b846608d401a41158aca1b1204dc2e506a1020620e828b0b29018e25784ab074a070a00bc52d0d11000608a80010876166c00b809b0556171c27a841d0101005e00b83d080931b0432f40178092000400b8063042103ee22380fa80c7) (ReplayFast.packedGroup 6 0xc2e277837081f7324466383dd1905018607d806086130acc27c844f011d02e615a80b882770abc018801b0276068405e42638a96098a041c083062d02463c487d30122205a14dc29b0607181412442ff89f61192175c387101d0b462db8522857b048c16c42b9860a136215bc6b306da0d220aac55d02aa0d8a053c431014e017a154c3a901790516159837d02290186030899c81db05140768145100d0a462df81e483ab004c0c140f58236041c13340e9887e03d419582b7060603a207ac43f077e03d40748309057905f60ea817d03ad035611782bf01aa124a0c6c18d043908e61da80df04720f2a012c0250b6e384213fc30d05e9090e28e851f017905f6029817c844b12b40eb41c984860fa203fc07f039106e603f81b8802f01fc00b40d380fe034a074c07f01d1038e03f80e2814f01fc053421980fe143a10ac07f0a2506f603f81bc83f301fc74641d380fe0a4209dc07f027506fe03f842081b701fc06d419b80fe122a0ccc07f08f9061e03f834c82cf01fc1b7414180fe0c2a09fc07f033104e603f8680824701fc10c410580fe0ffa07cc07f19e102f603f80bc806b01fc01a40f580fe33aa077c47104fd03b625b880881b318e42ad843d06b6141c06c8324813b01fc04e40b982e213f41bd407f85a20a2419f4067866e305a02ac57b04b1011e19b8c1480431a5434f864309ca139c0c3401780aa041405c822d0abe0c84077850d05620a1400b82a900b600d41cf8600802f008402a8067083203bc05c855f0aa60b34116855d0ab20ac41428d35064214341d185670b4e10fc21d83d31a720c040bd801f00a608941318457008e005c03f85b7011b203442384b9109501fe2db80f518962e745ec81390f15011e1f38361074202ec0d583488043015405c855f056203bc142850d008e0084154404780b612243004021850a0e8c0778021056234d421f83cc804301540338419080603bc05c855f067a154c166822d0aba0ac41428d35064214341d182d907b6364c01083d1033606f4154808d0b4e10ec0e68d39020e09442598349002e011c15c80ed0b76074a023c0170876115c201804701da074c03f84470246311a03fc13f08760f1c07c807e8247048c2db87a2808f10ec213816701f2112c22381230f61008619082b101de0a1469a850d0172157c2a982cd05b20f6c0828055045a1574010804709a6133c29984b2808f122417a8cf08043019c20c840301de02e42af833d0aa60b34116855d0ab20ac41428d35064214341d18567063208940df81410b4e10ec02383e71a72115c1ed8d93002e041c07680210572059c213842301f1059e61d8c3104aa2f7a076c2ff0b6e03d447888ed11ea03b44824055820a02e4116855f064203bc2868285074605bc01a81bf00aa050417581670b4e157428682cf013e038c0af84be82cf0a1405c8553059a07e202ac567050a02e42af85590aa61574166810501de14340b8816700aa10c41fd405580aa0ac407782851a6a02e42a982cd07460b140fcc05f07f5015605c855f01de08b408283210a1a05bc01a81bf05620a1410a820503fe07e428581d700aa0cea131c55d0aa615642af84af04c612a20b3c4d3099e017c1d28166820b0ac407782851a6a0e8c35f4067856203bc1428d350a1a019c1f281051b2604721f2c0ef0a1a02e42af82bb00b60cac21f8285074608b41588d35064200d418383e507610fa602d860083f302ec0fc81b887cf097c19381ff0929057e0fe815e87cb016c0bd805f079b0eac1dcc0bb05890cf614283a30172154c16687fd0b7e0cf21d2c5191d190cf614283a30172154c166833c864308ac05c41e5882a1f82056c499064202b442241df83be079464741f1855e07c21c7c5b710810cee67582a8866f0cdc1f583e719a50cde66a83e919b10a0e5f98c0309ae2ff20f3c2830afe185a0a7c50907421092094c14f03ce04a2197c1330411072604481c885370a6c06b41d391d623ec18d88ee83733a34023406180c226ea064c2ab03e1024e15187e68083010406081b9019204e404940d38ac2092406981d2863f0f941f38c1085e7154c2ae84aa85db12e4231847a85c7102c1dc8445092102fe05f85e082b715740ad400f8182003a14fc8550b7620fa11cc739047d057e2a9854b0ab2157c0af423582620c7a112c41906cd03b61dc85d280ff2f1c623807f172503a607480ed006908462768474841713fc20941bf887e0bca0c1cd77079901ce05f8072811f086c047406b80d6117a043c4ef0bed021627684b0804f165c2cc8205066e377c01380a7040e2b9c0438a6d19ee2bb4211859b059e2ad42d080850b3a17240eb87d509ba2a820b0c57b04490516260816082830b8c17682a881f310fc1e980f9168a2c342e88b4707d624f41978b4b076214ec02340f987a610fc10585ab087e0f4c0c183c7028a06fc1088141078e10fc1e9823901f208d46218c5f076204cc02f83b2846b0cc411a813300620cec19883ab07620d9c05d8cd700be358c0234239971e0cc411c421188860f24124822d0262050409f8211066208d403f82398ba22e4211ac5d118890846621807f171d06fe0b1824d047208d20c1c09f049a05140df818304172f0c0a083310ba22f120dfcc5f02820cc42e88c60830708e43ef41459952050419885d11955050649e89490892)))) (q (q (ReplayFast.packedGroup 6 0x3ac237819f03da06642ae852f0aa600542ac855f0ad208dc01e808d04c60c8c15e814d03f20bca001c0030082013614282b10492154c00a841f0065010614280030222165401fc2d1053d00e635d80a6804b0dd41f14011907216ec4264003850a0ac4027828500060ac40088025051e0934075810d05b2017420f815f011e01dc0dd8d42804b004414282b1083e0094019cd350161009600882b1050a043420f805d02fe000c16c856900ae01040398d511a3a00cc012829b03360b04175852b0a62036c1cb83a900e200e4116809115f9009602b8003002204341588285083e01740bf856905b2010403980331a3a354407f8245004a0a140bf852b0ad208dc2988193007e074404a8366807f01c401c8b1304aa013201cc61303c2049c01c803e80e70914073805705620a1416c85690d7605c40b480c7020a133c05d8519072a11cc08980cb096501060a88d4704020e3415f81b3098a05ec27c80788067122403d4011850a0ac40b08df50006132c2648587050a0ac400884030cca18bc039854d0aa6198402b853b01fe01040bd807b012e3544019814903d20bac142852b056215a411b85310b9e040406781310182030c0f7832d1671030e19c8335196103060f082770c7614446bd862b030a084c12a80c301822bca098c4030c261d640f740cf819e1b0a080c37503c5033e201821902760cd40ef861280830ac414282d9080618bc2a986610a9a132c2b486bb0201004600184cb050a0ac402086650c5e01cc2a9866100ae04c40bd807b012e00cc17582b1050a199431785530cc203fc26481e90a760b646a8855102fe161c2958569046e091c29885cf00e205642a282c101b6033c11680110186078409e415981fe181415a83b9058a0d4400881dd02b208b2038c071164904c6158862f0aa61984142817f099615a435d805f0203041406380bb072a032a008cb3317fe328465280111705032e2a785510552174413f40c789f2086c09c807983ae148422840418006132c2648587050a14ac15882370b1a040428d807900e604441ec86610c0209042af81c9003e00dc02981e9021a0b640838131056a0b141dc835103ba081417580c70196049c57f8b171652010457c412781861cba065cc9519260cc459740c78276031c13b863b0a22364431582130186030409340c78d220a0c12a82730c7636440658439018d04ee10c813b02b3030c09ec213093e09da09dcc650662319a086c53b0005040614280030562086c27c805f022219842ac815f082e0c2407dc38303ad02de14282b1009d02c6207811c81570a14296859500ca05c4266407b85c20c4a03cc2850a0a089c13c810104cd01ce7068d4705b1000e001826a80e331ec1988c7c809f364c038403d8222181407f805d1892308c6638b5518c604f40398ca7007a013c6488159190501ce16783db19b601e4641404d84e20f7431d8b0905d22c52021c41f00ba2d541428cc7046e010c039851b015603f40268c2300f6025c08640ab850a08dc127827b04f2025c07d4073994e030c1428cc7046e06d40b480730156320c0f0820d0c56374c28885eb04e22f5412a80ff184502ae0c8818e80e7030c11b824f0a0a09c407f85110802308c3158d4f01560832021c41f00ba0a1466382b1039a0b3c0f9810f19b632441818c4900e608740fa8043190501ce20f80b10ad206d40e7807305aa0df4186407380ba2e6c5aa80730bae370c05b836b07610436641825501f501ce02e841f17362d540398cfb05b901c6086824c80770a3c11582b1049a067c2fe80eb076204ec01d830500e20662001c00307f5044e25182ef1a16149a04ac4a305dd000e158800304da044c04a8292830706f4172816d0625044e1588d9302250256158800304da02540b0c24d01cb04442964095800609b404a857b04b20ac42b48111049209f407240f59a8e1804038801f077207e40b04095899a05c428182b1000609b4266816d05b20e3404a8d33044e15fc07a4095899a121c158800304da0b640b8817500ee060c2e38d1d090a12240e28245075e02ec04a819705fe0ec2116cb2d16ae135c5a941c5856209b41ec82490d7e157c0e281668433136c59141ef96562d3c26b8b4c822714b4089824c807f00fc5ca412795e62bdc2f48af481f315c4169400387f60a1415880f90c5e01942a98003049204340f7823b19922d0c1a7812706720cd465b8347198107be07c806500061704142852d00ca16540f7895912720e9c11e8cc883df0a140f78247091213320f7c411081625ca0c9ccc9167a325c6378b8903de030c2ec80be81f3086414282b10ad203e42bd819302220924072c55f0ab2157407241278b72254207cc0f902220f6207cc2850562092c14282b104b6133435f81110232092412681270abe157411680f9090e12240e285c6856b0ee422d42938b2a096c125c55302220922123ccb31b26074459e83311975039607283af01760e5c21984b28433044428241c5876207441ba82f480770ad40e2829302e200ec12380eb05b507160b884ff049608642ae81c4843305c4149824b0432157401143038c160c0a18bc4f9029702240a542db860a059a15cc29901f2050209dc4fb0e2a0b6a076c02902750236076808c8283050414cc46d0571057e14c815e83370ab40cd407d898e01f2078c3c101e1) (ReplayFast.packedGroup 6 0x13f40028301070233e41b98030800b167c2cc85970b360dac0da8005028e001c0b581c10912071c1ce84ad085a39141a08d1b1b2606bc6d1812b019a0494079818b07220114488800e800f16842ac85550a9a155c27e80571a7e0e040ed8373002500162aa80230b4213f400281d907020282002c5a10b3e16642aa854d0b2e13f4244840d000a075c216853b00de346c1ca8d93031604b405e8da7019a04840fb81170966031424b828d12410016244859906d606d40e68d3d1b2633dc002812b019a048409b8189004e001c16f838b02ba045c33384d70119015e2b282cb0b3a1582023c057008d01ee65b849718d101c6168834a80db15fc14080ab1a65018e23484c70af6018c0c080bb0406070c1dd406789da0aac0d1821b011e05f40ab823300f501862dd882c807700ec030899880cb118c24d403b80c200ea02bc31f00cd014e42480651049005600d8014806b0d4c01a81730281008603b801b00a60502004c009071e16fc004c29f04da009432a8009001b015c4244009807e000c0f3800d0512081c23c86e10de21bd4375800905fa01b43848677089a1c2c36f82b309e6052a006c02104da079c012800d0afe096c25a825905f209bc2b1805f0586041c05e80710422022a006c02103ce0094136857f04b20be4137856300be0b0c08380bd00e20844019800d0b760196416884d0162213a019c5bb1049009605a8078804309b42bf8d33020e158c010826f00e2046423c800302f20b3414486ef096a0b44127827507ee176c019810b012e13dc03285c7087a0354012808b0b761ffc4268835105a1f9c053880e80cb34cc2bf82cd020e158c137807105121bbc25a85ab05560b2427480b904ca12ec15b821f00ca020c045c81d107620a40048804810716ec4268835105a022c407403380060302012c515042a0092010cd33023211e4001857f059a1bbc25a82d104da093c266803301060afc16180bd08f205e413a83f70bb603041ea8097012200842e085bb10a5025e18680a301522dbc05f8b1c810734cc08384e9031a0b62019cd3308f21bbc2668107000615fc1668289080612d413685a90b560aac16484e904ca12ec25084a50a7e03bc01980b707aa020c04b85c100431fdc3c187cf004220ea041c4830d3a0ff42478082818311e40f285bb012502e611881ac816f11e40f283d50b760a8a05ac5c10b722102058c4b9001102b62ba84b90dca10dc169409985f60264176402182ca0082004c3b5080e0022055c22f057e06b2053c2230115027631c84f100fe141a04bc80b05fa208203cc07910a5025669f811c8123090c1aa408d8c4604a2045c46305c5021628b82a880f710a40a7818680f316ec41e402180421dca039c22104461fa2038c55b0aaa056a034c3bd087603c4019406581ae00ca02ec0fd0239015e2dd8836809f13e410b81fd01f61142026c2850371010e1db8314805b00b4189840c808302d42ad8408807b135426180688077383c4d24033832a0ca2018c1d50009000e0018289007d005e1d48122802b00c41894003802e000a006c5bb101d000e05b803b001a005401d800d009a039c0758285000613b401c8033042a00ac199817a806701940448097013a0ae41ef402589da00f2006c28500060ac42b4803b0a2a13b4012846f0a4a14340cf855d045603ac0f68199042a097c006835f088100960208285056215a428a84ed083e00cc02b80e700860b6401284cf0666121410a8349042204e2012c0250109010e14284ed0562086c29980650112054c04b813f03320d741634041850a0ac42b4851509da010c08882590a9e0fbc0204043856215a428a84ed0a0a19841ec81ed0aba010610a803d804a097a01dc04108de000c11b82850a4a14340cf822b008600ec08480ad007900ee020804309a60a1401d4043808203942864041809e010411482ad0006165c1588569050a0f2402b80e701fe044404e848d008605b404380d3030601c416381a7017a14743538585057e0982021c043009f0a1403984d100ba121c242817502da010411482ad00060ac42b48199009e069c05e851d06ba097a039c003008201742428487098e01cc0d383c9091205d40b682ad056206640888259017a15441ae80e305e901ce08784350582137a02ec0410452000c2cb82b10ad2134c266828708e215ec1e481a90ac203440878d1503d604cc06c83b080830a14020805d083e000c158803300ae039c03980b902da021c0c180e1058e07fc0d540738082010e02e80ad008501c604384ef08d6165c158856901c20de4271406586920a94045809c80bb0ac4143829280830a14020841f09a605d40b8816d00060ccc26882b10ad206640198245009e06c41d8404f8b2e038421a82f1093901060208003056215a414382d9009e34cc12c854f0af60ee41628d010b8607f42438348809f0ac4020828705b2000c2cb8569009e0ccc0b68171090a121c1b4845d06920c9c1d081b8809f010400184cd08e20ac414382d90222141433083b901ea04e4279816f08a20b9c193835902cd01060018699009e0104269404f82e2013a020c2d70082044403280ab099a013e128843480830ac428286611c1a15740208251086a0a840db84cc808313cc0b8816f03960d24266808b0a3a06fa001c2b1050a013c0014015850a0a3c11582b1009a)) (q (ReplayFast.packedGroup 6 0x19dc22983b5000a000c2bc801d001a100c2dd884d00160fc412a85c100f20004424800f00c9001601f800300320074009800d080620e4008881d10820ed41e58673078a20dc0008034800700fc00c800d0806000c0038005002220743f783b5001201b400b4005807e001c00e8013001a100c00c80050fd61fcc3f887810036112400584bd04ad001601f800500da0024009801f0b761e3420d87fe803f00640194005803218dc247801f006600fc009800d0806001200fc01f007d001e01f82890fda01b4003401d807e0a9c0124011802600641fa881c800f00fc144803f001a046400380250002005401085bb002100166908257000a1e12008c0130fee1e0c1118022800f009401f82b300320a9c27c821b0072017c298828903a2004400e85f303fa001c0eb401d807e09a427c82a700020aa4162801d08a202a400486b300f632c2010c0130f1a1ffc1118020804700fc009800d0806000c00c881d03ca08e2010c03f002600342018003003200f411c88248027000c009401f8002009200ec03f061a00041d84019805a00fa00bc3cb0e7200a2005c31b05d5001e1d482b309f20ddc1c180070b3235c400584590339003e25c82ea800f001c2d6400b805620ba003c563007d001617e82ea80030a2c265800109d6096a000c4cb01020014001828b04b6153c29a84f50602009c00f830f0032005c26584f50a7a0e6c3778393001602cc0178001009a008a000c02f000a132c27a853d0dde0e4c00580b3073605540188041071200041a282090b56010c201841d06ca00840038385065e0bdc1d9853508c20044007801d006e088401d40438c9e0d0c1d985510e510106265800509ea14f41cd86ef0726002c01880e108d6021c67a835b001a1074328403180ea1384185402f8006001426584f50dde0e4c005828b01020034017825b003e100c2a7856b004e0c0417b830f06e60c2c008800f1bea00dc0398467006100ee2bb803180860f8200fc01f1a82101414c83f8801f14ac01d87e0800b0014007843103fe1aec1548051001f132c00785bb0b7e2152002c21b056613f404781d7013e00c427e82b30436075c2b280050a4100c627e82b30436075c2b28031000a16c200ec52b0fda00743f7403b803a1f7201bc81d0a56007440d402f899613d412d80390aa2153c29a86f9004e35041d981771c3a0c3c23b8007087a026c11a402d883a0032015c5bb106900a601487e0803715d42bc87f0802b0184414400d8516000c0068013805e1f9a006c0b500f21654265800d04b215442ca802d0056153c2a9854d00aa1ae4699801507de08dc2658037096a004c110801b023e012411f40378566017c0258041009e0b1200dc22105d616ec231882d1082006c1718819013a20d200ac2590aa200542ca84cb005a015435c82eb006e20b44208053003614e440c403784b2165425a802d0aa2005417584630d7216ec414883b01f202b4351881d0d2e14e423d8812802b1654012853704b2153401286b91a66165469f84cb002a017411b805907ae012c0228055068e158c37385c7059203fc1cc8069007600dc02b8047105500de01b890080af05e402b8be904a6317202bc05703c901166998013005a118c23c82f7046e00ac2ca84b504b2153435c8d330442009469f801500ba01641eb804b008a11e411b811f00af16ec01e404b8566105a022c45508fd005600a83108083019c0a784250b8610a2016c055002100ae06e802b005a0092015c041104a00ac020c04501be01043c64045808209642a980dd0c7e1f9a020c04101be16ec3c1404184b2154c06e863f005d00b62ca84cb04b215442f382bb06221ae4699802d0206017201bc5bb11f100be2dd87e0805716ec40e40299be21fda00ac02f005203a400a4019805600640bb40358b7201e200ec0790b76132c1bf800308061fcc3f382210516107412d88250a9e14bc0b182390f19006e25c80988017131c27a8041003a00dc183800a801f003c26582d1107d003e35d82b309fa10c41a9804b00a2001414c8035001e0974022808700360e6c10d82b301da1734112405188620e6c1d5404b88621aec0e9404588620e6c10d84fd040a14a42cb8087028a0d92020c4c9041e0a64031403780c61cf2018c21b06c900b6166841d051602542a882ba804f0f3c1b140238b3600c2003c02309ee10f42cc8031000e0eb40bc401380261fca003c43d09ee0eb42cc843d09ee00c40038037005a0d5c00080a5004e1b9a01ec093109100b601e84f7087a00b201ec599087a13dc1e1803d0a960a542d6403d800e0ea40c380c8806f13dc21e835b00820214152402d80321c8c01640278b4a152c68a40078556166421e84f7000e0d6c01180270b5a152c05781a501120aa2018c5690c31009e2cc8297085e16b42b48000800f13dc21e86e7004613dc21e85490ad2159c0a1831d025e009c1c283a900b201ac09f807f0a7a0e642a385630ad2133c09a83f3000e28b407b8a7c804f15240a1829d025e16942b185670ad20224011852b009601441d48077055204fc01b81dd057a046c013812714ea2abc038803c804f277407b8a00804713dc21e82af0b3216b408a820b062e008c0d082a88047152c157831703e20ea40c340138b761fba005c00b03f601f402d85ca801f00140a240078522129a002c5550046) (q (ReplayFast.packedGroup 1 0x640028033000a004c00082570a01000601f8005000615e400e8013001a100c339867b0cfa139c00084810f1a1e1c224800b07d9000601f86730cfa) (ReplayFast.packedGroup 0 0x7e0a2c01f8289002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21208 : (runProg 6 (evenMask 217) (s21208,get4 s21208 0) p21208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h20 h64 h76 h80 h84 h96 h100 h104 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u104 (R u80 (R u71 Z369 71) 80) 104)
  have u12 := (R u76 Z546 76)
  have u79 := (R u96 (R u80 (R u76 Z790 76) 80) 96)
  have u78 := (R u96 (R u80 (R u76 Z796 76) 80) 96)
  have u112 := (R u96 (R u80 (R u76 Z803 76) 80) 96)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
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
  have good : Claims4 f s21208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1172 71),Z6014,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2241,Z7245,Z2241,Z2241⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5297 u112 112) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1427 96),Z6404,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7616,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3719⟩,⟨⟨(R u76 Z576 76),(R Z5498 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1735,Z6740,Z1735,Z1735⟩,Z2825,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z932,Z5777,Z932,Z932⟩,⟨(R u104 Z1963 104),Z6985,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z3058 121),(R (R (R Z4906 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5154 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u57 Z1239 57),Z6076,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2295,Z7276,Z2295,Z2295⟩,Z3522⟩,⟨⟨(R Z296 u72 72),(R Z5352 u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1495,Z6488,Z1495,Z1495⟩,⟨Z2646,Z7714,Z2646,Z2646⟩,Z3784⟩,⟨⟨Z606,Z5578,Z606,Z606⟩,⟨Z1791,Z6808,Z1791,Z1791⟩,(R Z2872 u127 127),Z4313⟩,⟨⟨Z1051,(R Z5821 u112 112),Z1051,Z1051⟩,⟨(R u71 Z2019 71),Z7045,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3199 126),(R Z4962 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5177 u20 20) u84 84) u112 112) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6172,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2396 u78 78) u112 112),Z7359,(R (R Z2396 u78 78) u112 112),(R (R Z2396 u78 78) u112 112)⟩,Z3586⟩,⟨⟨(R u7 Z337 7),(R Z5390 u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u96 Z1581 96),Z6572,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2680,Z7753,Z2680,Z2680⟩,Z3854⟩,⟨⟨(R u7 Z720 7),(R Z5677 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,Z6846,Z1871,Z1871⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4554⟩,⟨⟨Z1103,(R Z5847 u112 112),Z1103,Z1103⟩,⟨(R u121 Z2119 121),Z7133,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 (R u62 Z3278 62) 64),(R (R Z5053 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5206,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1388,Z6256,Z1388,Z1388⟩,⟨Z2507,Z7532,Z2507,Z2507⟩,Z3658⟩,⟨⟨(R Z461 u12 12),Z5423,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u1 Z1672 1),Z6652,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2761,Z7813,Z2761,Z2761⟩,(R (R Z4128 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5732 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z6907,Z1919,Z1919⟩,(R u121 Z2964 121),(R Z4646 u127 127)⟩,⟨⟨(R u7 Z1135 7),Z5962,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2188,Z7185,Z2188,Z2188⟩,Z3373,(R (R (R Z5081 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1182,Z6028,Z1182,Z1182⟩,⟨Z2245,Z7251,Z2245,Z2245⟩,Z3456⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5305,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u76 Z1436 76),Z6424,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2602,Z7644,Z2602,Z2602⟩,Z3737⟩,⟨⟨(R u76 Z580 76),(R Z5508 u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1756,Z6752,Z1756,Z1756⟩,Z2836,(R (R Z4176 u20 20) u84 84)⟩,⟨⟨(R Z942 u20 20),(R Z5788 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),Z6997,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u64 Z3088 64),(R (R (R Z4917 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5158 u20 20) u84 84) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1268 121),Z6104,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7309,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R u7 Z308 7),(R Z5361 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1499,Z6504,Z1499,Z1499⟩,⟨Z2660,Z7733,Z2660,Z2660⟩,Z3801⟩,⟨⟨Z621,(R Z5585 u127 127),Z621,Z621⟩,⟨(R Z1815 u100 100),Z6819,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2877 u127 127),(R Z4342 u112 112)⟩,⟨⟨Z1067,Z5829,Z1067,Z1067⟩,⟨(R u104 Z2059 104),Z7099,(R u104 Z2059 104),(R u104 Z2059 104)⟩,(R u126 Z3208 126),(R (R Z5005 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1337,Z6192,Z1337,Z1337⟩,⟨Z2407,Z7393,Z2407,Z2407⟩,Z3609⟩,⟨⟨(R u1 Z392 1),(R Z5400 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z6596,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2697,Z7765,Z2697,Z2697⟩,Z3875⟩,⟨⟨Z811,(R (R Z5686 u100 100) u127 127),Z811,Z811⟩,⟨Z1888,Z6852,Z1888,Z1888⟩,(R u121 Z2952 121),(R Z4564 u112 112)⟩,⟨⟨Z1110,(R (R Z5851 u112 112) u127 127),Z1110,Z1110⟩,⟨(R (R Z2157 u46 46) u58 58),Z7146,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3321,(R (R Z5057 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5247 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1392,Z6272,Z1392,Z1392⟩,⟨(R u121 Z2535 121),Z7589,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3671⟩,⟨⟨(R u76 Z470 76),(R Z5443 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1695 65),Z6672,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2770,(R (R (R Z4142 u20 20) u84 84) u100 100)⟩,⟨⟨Z895,Z5739,Z895,Z895⟩,⟨Z1923,Z6918,Z1923,Z1923⟩,(R u126 (R u121 Z2998 121) 126),(R Z4666 u112 112)⟩,⟨⟨(R u7 Z1143 7),Z5978,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,Z7212,Z2198,Z2198⟩,Z3384,(R (R Z5088 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5138 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1206 u32 32),Z6040,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2253,Z7258,Z2253,Z2253⟩,Z3500⟩,⟨⟨Z267,Z5313,Z267,Z267⟩,⟨(R (R Z1472 u30 30) u61 61),Z6452,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2612,Z7683,Z2612,Z2612⟩,Z3756⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z5558 u127 127),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1761 u100 100),Z6757,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2850,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z966 u84 84),(R Z5795 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),Z7002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3119 u128 128),(R Z4932 u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5167 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1276 121),Z6124,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z7323,Z2339,Z2339⟩,Z3563⟩,⟨⟨(R u7 Z317 7),Z5368,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 (R u96 Z1539 96) 126),Z6520,(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2664,Z7741,Z2664,Z2664⟩,Z3818⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z5662 u100 100) u127 127),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1822,Z6832,Z1822,Z1822⟩,(R u104 Z2910 104),(R Z4368 u127 127)⟩,⟨⟨Z1074,Z5835,Z1074,Z1074⟩,⟨(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),Z7109,(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2082 u72 72) u100 100) 104) u112 112)⟩,(R u64 Z3220 64),(R (R Z5022 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5190 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1346,Z6212,Z1346,Z1346⟩,⟨Z2425,Z7503,Z2425,Z2425⟩,Z3632⟩,⟨⟨(R u65 Z421 65),Z5406,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1643 96),Z6614,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7772,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R Z4062 u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5692 u100 100) u112 112) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6865,Z1897,Z1897⟩,(R u121 Z2956 121),(R Z4596 u112 112)⟩,⟨⟨Z1119,(R Z5862 u127 127),Z1119,Z1119⟩,⟨Z2164,Z7154,Z2164,Z2164⟩,Z3326,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5263,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z6352,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨(R u121 Z2544 121),Z7594,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3679⟩,⟨⟨(R Z491 u78 78),Z5479,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u65 Z1703 65),Z6712,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2806 126),(R (R Z4152 u20 20) u84 84)⟩,⟨⟨Z908,(R Z5754 u112 112),Z908,Z908⟩,⟨(R (R Z1949 u46 46) u54 54),Z6955,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3030 57),(R Z4706 u127 127)⟩,⟨⟨(R u7 Z1149 7),Z5990,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,Z7223,Z2213,Z2213⟩,Z3390,(R (R Z5097 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1217 96),Z6056,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u76 Z2272 76),Z7265,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3506⟩,⟨⟨Z271,Z5321,Z271,Z271⟩,⟨Z1484,Z6468,Z1484,Z1484⟩,⟨Z2634,Z7695,Z2634,Z2634⟩,Z3778⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z5569 u112 112),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨Z1765,Z6772,Z1765,Z1765⟩,Z2857,Z4238⟩,⟨⟨Z1034,(R Z5806 u127 127),Z1034,Z1034⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7018,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4946 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5173 u20 20) u84 84) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1302,Z6138,Z1302,Z1302⟩,⟨Z2346,Z7350,Z2346,Z2346⟩,Z3570⟩,⟨⟨(R u71 Z329 71),Z5376,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1566,Z6536,Z1566,Z1566⟩,⟨Z2669,Z7748,Z2669,Z2669⟩,Z3830⟩,⟨⟨Z657,(R Z5669 u100 100),Z657,Z657⟩,⟨Z1833,Z6841,Z1833,Z1833⟩,(R u104 Z2920 104),(R Z4420 u127 127)⟩,⟨⟨Z1079,(R Z5841 u112 112),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z7122,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 (R u62 Z3266 62) 64),(R (R Z5040 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5197,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1372,Z6240,Z1372,Z1372⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z7515,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,Z3647⟩,⟨⟨(R u65 Z431 65),(R Z5414 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6632,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7791,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4108 u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5706 u100 100) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z6888,Z1903,Z1903⟩,(R u121 Z2960 121),(R Z4624 u112 112)⟩,⟨⟨Z1127,(R Z5872 u127 127),Z1127,Z1127⟩,⟨Z2183,Z7170,Z2183,Z2183⟩,Z3353,(R (R (R Z5072 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z5279,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u96 Z1421 96),Z6368,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2560,Z7605,Z2560,Z2560⟩,Z3713⟩,⟨⟨(R Z518 u12 12),(R Z5488 u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1723,Z6721,Z1723,Z1723⟩,(R u126 Z2813 126),(R (R Z4160 u20 20) u84 84)⟩,⟨⟨(R Z912 u84 84),(R Z5770 u112 112),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1955,Z6973,Z1955,Z1955⟩,(R u57 Z3034 57),(R Z4730 u127 127)⟩,⟨⟨(R u71 Z1165 71),Z6000,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2236,Z7238,Z2236,Z2236⟩,Z3422,(R (R Z5110 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1174 71),Z6016,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2242,Z7247,Z2242,Z2242⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5298,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u76 Z1430 76),Z6408,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7628,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3721⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5502 u127 127),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1743,Z6741,Z1743,Z1743⟩,Z2826,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z935,(R Z5778 u127 127),Z935,Z935⟩,⟨(R u104 Z1965 104),Z6988,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z3059 121),(R (R (R (R Z4914 u20 20) u78 78) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5155 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u57 Z1242 57),Z6080,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2310,Z7288,Z2310,Z2310⟩,Z3524⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5353 u100 100),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1496,Z6492,Z1496,Z1496⟩,⟨Z2647,Z7716,Z2647,Z2647⟩,Z3786⟩,⟨⟨Z609,(R Z5580 u127 127),Z609,Z609⟩,⟨Z1803,Z6812,Z1803,Z1803⟩,(R Z2873 u127 127),Z4316⟩,⟨⟨Z1058,(R (R Z5822 u112 112) u127 127),Z1058,Z1058⟩,⟨(R u71 Z2021 71),Z7060,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 Z3204 126),(R Z4964 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5178 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1316,Z6180,Z1316,Z1316⟩,⟨Z2401,Z7362,Z2401,Z2401⟩,Z3589⟩,⟨⟨(R u7 Z340 7),Z5395,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u96 Z1584 96),Z6576,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2683,Z7756,Z2683,Z2683⟩,Z3861⟩,⟨⟨(R u7 Z722 7),(R Z5678 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1876,Z6847,Z1876,Z1876⟩,(R u121 Z2949 121),Z4558⟩,⟨⟨Z1105,(R Z5848 u112 112),Z1105,Z1105⟩,⟨(R u121 Z2121 121),Z7137,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3318,(R Z5054 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5207 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1389,Z6260,Z1389,Z1389⟩,⟨(R u57 Z2509 57),Z7562,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨(R Z462 u12 12),Z5426,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1689 65),Z6660,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2766,Z7819,Z2766,Z2766⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨Z864,(R Z5734 u112 112),Z864,Z864⟩,⟨Z1920,Z6910,Z1920,Z1920⟩,(R u126 (R u121 Z2992 121) 126),(R Z4648 u127 127)⟩,⟨⟨(R u7 Z1137 7),Z5964,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2189,Z7203,Z2189,Z2189⟩,Z3375,(R (R Z5083 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1198,Z6030,Z1198,Z1198⟩,⟨Z2247,Z7253,Z2247,Z2247⟩,Z3458⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5306 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6428,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2607,Z7649,Z2607,Z2607⟩,Z3738⟩,⟨⟨(R u76 Z581 76),(R (R Z5525 u100 100) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1757,Z6754,Z1757,Z1757⟩,Z2839,(R (R Z4180 u20 20) u84 84)⟩,⟨⟨Z943,Z5790,Z943,Z943⟩,⟨(R u7 Z1992 7),Z6998,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u64 Z3089 64),(R (R (R Z4919 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5159 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1270 121),Z6108,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2325,Z7313,Z2325,Z2325⟩,Z3547⟩,⟨⟨(R u7 Z314 7),(R (R Z5362 u100 100) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6508,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2661,Z7734,Z2661,Z2661⟩,Z3805⟩,⟨⟨Z623,(R Z5586 u127 127),Z623,Z623⟩,⟨(R Z1816 u100 100),Z6821,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2878,(R Z4344 u112 112)⟩,⟨⟨Z1070,(R Z5831 u127 127),Z1070,Z1070⟩,⟨(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),Z7101,(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2078 u72 72) u100 100) 104) u112 112)⟩,(R u126 Z3209 126),(R (R Z5011 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5185 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1339,Z6196,Z1339,Z1339⟩,⟨Z2413,Z7395,Z2413,Z2413⟩,Z3610⟩,⟨⟨(R u1 Z398 1),(R Z5401 u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1637 96),Z6600,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2703,Z7767,Z2703,Z2703⟩,Z3881⟩,⟨⟨(R u1 Z814 1),(R (R Z5687 u100 100) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z6854,Z1893,Z1893⟩,(R u121 Z2953 121),Z4582⟩,⟨⟨Z1113,(R (R Z5852 u112 112) u127 127),Z1113,Z1113⟩,⟨(R (R Z2159 u46 46) u58 58),Z7148,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3322,(R (R Z5059 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5252 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1393,Z6284,Z1393,Z1393⟩,⟨(R u121 Z2538 121),Z7590,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3674⟩,⟨⟨(R u76 Z480 76),(R (R Z5447 u100 100) u112 112),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u65 Z1698 65),Z6700,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2771,(R (R (R Z4144 u20 20) u84 84) u100 100)⟩,⟨⟨Z897,(R Z5742 u127 127),Z897,Z897⟩,⟨Z1924,Z6921,Z1924,Z1924⟩,Z3018,(R Z4668 u112 112)⟩,⟨⟨(R u7 Z1145 7),Z5980,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,Z7217,Z2207,Z2207⟩,Z3385,(R (R Z5092 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6048,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨Z2254,Z7259,Z2254,Z2254⟩,Z3501⟩,⟨⟨Z268,Z5316,Z268,Z268⟩,⟨Z1476,Z6456,Z1476,Z1476⟩,⟨Z2613,Z7689,Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u76 Z587 76),Z5561,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1762 u100 100),Z6760,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2852,Z4216⟩,⟨⟨Z969,(R Z5796 u112 112),Z969,Z969⟩,⟨(R u7 Z1997 7),Z7006,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3120 u128 128),(R (R Z4936 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5168 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1279 121),Z6128,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2342,Z7329,Z2342,Z2342⟩,Z3566⟩,⟨⟨(R u71 Z325 71),Z5371,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6524,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2665,Z7744,Z2665,Z2665⟩,Z3823⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z5663 u100 100),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1826,Z6835,Z1826,Z1826⟩,Z2911,Z4382⟩,⟨⟨Z1075,(R Z5836 u127 127),Z1075,Z1075⟩,⟨Z2083,Z7110,Z2083,Z2083⟩,(R u64 Z3221 64),(R (R Z5036 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1347,Z6218,Z1347,Z1347⟩,⟨Z2427,Z7505,Z2427,Z2427⟩,Z3642⟩,⟨⟨(R u65 Z422 65),(R Z5407 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z6620,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R (R Z2718 u84 84) u100 100),Z7778,(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,(R Z4082 u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5694 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z6870,Z1899,Z1899⟩,(R u121 Z2957 121),Z4614⟩,⟨⟨Z1121,(R Z5868 u127 127),Z1121,Z1121⟩,⟨Z2173,Z7159,Z2173,Z2173⟩,Z3333,(R (R Z5069 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5267 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1417 u12 12) u32 32),Z6356,(R (R Z1417 u12 12) u32 32),(R (R Z1417 u12 12) u32 32)⟩,⟨(R u121 Z2547 121),Z7595,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩,⟨⟨(R Z514 u12 12),Z5484,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1704 65),Z6714,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2807 126),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨Z909,Z5758,Z909,Z909⟩,⟨(R u104 Z1951 104),Z6959,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u57 Z3031 57),(R Z4707 u127 127)⟩,⟨⟨(R u71 Z1158 71),Z5992,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2220,Z7227,Z2220,Z2220⟩,Z3412,(R (R (R Z5101 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5148 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1223 96),Z6060,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u76 Z2278 76),Z7268,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3517⟩,⟨⟨Z292,Z5322,Z292,Z292⟩,⟨Z1485,Z6472,Z1485,Z1485⟩,⟨Z2637,Z7698,Z2637,Z2637⟩,Z3780⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z5570 u112 112),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1773,Z6796,Z1773,Z1773⟩,Z2858,Z4254⟩,⟨⟨Z1044,(R Z5816 u127 127),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7032,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R u121 Z3157 121) 126),(R Z4947 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5174 u20 20) u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6142,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2380 126),Z7353,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3581⟩,⟨⟨(R u71 Z332 71),Z5378,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1574 u32 32),Z6542,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2674,Z7750,Z2674,Z2674⟩,Z3833⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5670 u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1834,Z6842,Z1834,Z1834⟩,(R u104 Z2923 104),(R Z4478 u100 100)⟩,⟨⟨Z1082,(R (R Z5842 u112 112) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z7124,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 (R u62 Z3267 62) 64),(R (R (R Z5041 u78 78) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1375,Z6244,Z1375,Z1375⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z7518,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,Z3649⟩,⟨⟨Z436,Z5415,Z436,Z436⟩,⟨Z1659,Z6638,Z1659,Z1659⟩,⟨(R (R Z2743 u54 54) u61 61),Z7792,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4114 u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z5707 u100 100) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z6893,Z1905,Z1905⟩,(R u121 Z2961 121),Z4630⟩,⟨⟨Z1128,Z5956,Z1128,Z1128⟩,⟨Z2185,Z7176,Z2185,Z2185⟩,Z3355,(R (R Z5073 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5287,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u76 Z1423 76),Z6380,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7608,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3715⟩,⟨⟨Z519,(R Z5489 u112 112),Z519,Z519⟩,⟨Z1724,Z6724,Z1724,Z1724⟩,(R u126 Z2815 126),(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z913 u84 84),(R Z5771 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1959,Z6978,Z1959,Z1959⟩,(R u121 Z3046 121),(R Z4732 u127 127)⟩,⟨⟨(R u71 Z1167 71),Z6002,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2237,Z7241,Z2237,Z2237⟩,Z3424,(R (R Z5111 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5131 u20 20) u84 84) u100 100) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1175 71),Z6020,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2243,Z7249,Z2243,Z2243⟩,Z3443⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z5301,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 (R u76 Z1432 76) 96),Z6416,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2590,Z7636,Z2590,Z2590⟩,Z3722⟩,⟨⟨(R u80 (R u76 Z578 76) 80),Z5504,(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1744,Z6744,Z1744,Z1744⟩,Z2827,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨(R Z938 u20 20),(R Z5785 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1975,Z6989,Z1975,Z1975⟩,(R Z3069 u127 127),(R (R (R Z4915 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 Z1248 57),Z6092,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7289,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3534⟩,⟨⟨(R Z298 u78 78),(R (R Z5356 u100 100) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1497,Z6496,Z1497,Z1497⟩,⟨Z2649,Z7727,Z2649,Z2649⟩,Z3787⟩,⟨⟨Z615,(R Z5583 u127 127),Z615,Z615⟩,⟨(R Z1813 u100 100),Z6814,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2875 u127 127),Z4330⟩,⟨⟨Z1060,(R Z5827 u127 127),Z1060,Z1060⟩,⟨(R u71 Z2022 71),Z7095,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3206 126),(R (R (R Z4995 u78 78) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5180 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1322,Z6184,Z1322,Z1322⟩,⟨Z2402,Z7363,Z2402,Z2402⟩,Z3595⟩,⟨⟨Z387,(R Z5397 u112 112),Z387,Z387⟩,⟨(R (R Z1605 u79 79) u127 127),Z6580,(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2693,Z7757,Z2693,Z2693⟩,Z3866⟩,⟨⟨(R u7 Z723 7),(R (R Z5680 u100 100) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1879,Z6848,Z1879,Z1879⟩,(R u121 Z2950 121),Z4560⟩,⟨⟨Z1107,(R (R Z5849 u112 112) u127 127),Z1107,Z1107⟩,⟨(R u121 Z2128 121),Z7138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319,(R (R Z5055 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5221 u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1390,Z6264,Z1390,Z1390⟩,⟨(R u57 Z2512 57),Z7580,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3663⟩,⟨⟨(R Z464 u12 12),Z5427,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u65 Z1692 65),Z6664,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2767,Z7828,Z2767,Z2767⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨Z882,(R Z5736 u112 112),Z882,Z882⟩,⟨Z1921,Z6913,Z1921,Z1921⟩,(R u126 (R u121 Z2996 121) 126),(R Z4654 u112 112)⟩,⟨⟨(R u7 Z1139 7),Z5968,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z7208,Z2194,Z2194⟩,Z3378,(R (R Z5086 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1203 u20 20) u32 32),Z6034,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2248,Z7255,Z2248,Z2248⟩,Z3489⟩,⟨⟨Z247,(R Z5309 u127 127),Z247,Z247⟩,⟨Z1461,Z6440,Z1461,Z1461⟩,⟨Z2608,Z7650,Z2608,Z2608⟩,Z3739⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R Z5531 u100 100) u127 127),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1759 u100 100),Z6755,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2840,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z961,Z5792,Z961,Z961⟩,⟨(R u7 Z1993 7),Z6999,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3105,(R (R (R (R Z4920 u20 20) u78 78) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1271 121),Z6114,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2334,Z7320,Z2334,Z2334⟩,Z3548⟩,⟨⟨(R u7 Z315 7),Z5363,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 Z1533 126),Z6512,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2662,Z7735,Z2662,Z2662⟩,Z3808⟩,⟨⟨Z625,(R Z5658 u100 100),Z625,Z625⟩,⟨Z1820,Z6825,Z1820,Z1820⟩,Z2885,Z4362⟩,⟨⟨Z1072,Z5832,Z1072,Z1072⟩,⟨(R u104 (R (R Z2079 u72 72) u100 100) 104),Z7106,(R u104 (R (R Z2079 u72 72) u100 100) 104),(R u104 (R (R Z2079 u72 72) u100 100) 104)⟩,(R (R u126 Z3210 126) u128 128),(R (R Z5014 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1340,Z6200,Z1340,Z1340⟩,⟨Z2415,Z7489,Z2415,Z2415⟩,Z3613⟩,⟨⟨(R u65 Z415 65),(R (R Z5402 u112 112) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 (R u80 Z1638 80) 96),Z6604,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R (R Z2715 u84 84) u100 100),Z7768,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,(R (R (R Z4052 u20 20) u78 78) u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5690 u100 100) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,Z6857,Z1894,Z1894⟩,(R u121 Z2954 121),Z4590⟩,⟨⟨Z1114,(R Z5859 u127 127),Z1114,Z1114⟩,⟨(R (R Z2161 u46 46) u58 58),Z7150,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3323,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5257 u100 100) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1394,Z6288,Z1394,Z1394⟩,⟨(R u121 Z2541 121),Z7591,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨(R u76 Z481 76),Z5462,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1700 65),Z6704,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2800 126),(R (R Z4148 u20 20) u84 84)⟩,⟨⟨Z899,(R Z5749 u127 127),Z899,Z899⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6950,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u57 Z3019 57),(R (R Z4670 u112 112) u127 127)⟩,⟨⟨(R u7 Z1146 7),Z5984,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2210,Z7220,Z2210,Z2210⟩,Z3386,(R (R Z5093 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5142 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u96 Z1210 96),Z6050,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2256,Z7261,Z2256,Z2256⟩,Z3503⟩,⟨⟨Z269,Z5319,Z269,Z269⟩,⟨Z1479,Z6460,Z1479,Z1479⟩,⟨Z2623,Z7690,Z2623,Z2623⟩,Z3775⟩,⟨⟨(R u76 Z588 76),Z5562,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1763,Z6767,Z1763,Z1763⟩,Z2854,Z4224⟩,⟨⟨Z1023,(R Z5799 u112 112),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7012,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R Z3123 u128 128),(R Z4937 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5171 u20 20) u84 84) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1280 121),Z6134,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2344,Z7334,Z2344,Z2344⟩,Z3568⟩,⟨⟨(R u71 Z326 71),(R Z5372 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1544 126),Z6528,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2666,Z7746,Z2666,Z2666⟩,Z3824⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z5665 u100 100) u112 112),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1827,Z6839,Z1827,Z1827⟩,(R u104 Z2914 104),Z4386⟩,⟨⟨Z1076,(R Z5837 u127 127),Z1076,Z1076⟩,⟨(R u57 Z2086 57),Z7114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3231,(R (R Z5038 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1349,Z6224,Z1349,Z1349⟩,⟨(R (R Z2449 u79 79) u112 112),Z7508,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3644⟩,⟨⟨(R u65 Z424 65),Z5410,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z6624,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2719,Z7779,Z2719,Z2719⟩,(R Z4084 u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z5696 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1900,Z6879,Z1900,Z1900⟩,(R u121 Z2958 121),(R Z4618 u127 127)⟩,⟨⟨Z1124,(R Z5870 u127 127),Z1124,Z1124⟩,⟨Z2177,Z7168,Z2177,Z2177⟩,Z3351,(R (R Z5070 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5270 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z6358,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨(R u121 Z2550 121),Z7599,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩,⟨⟨(R Z515 u12 12),Z5486,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1706,Z6715,Z1706,Z1706⟩,(R u126 Z2809 126),(R (R Z4156 u20 20) u84 84)⟩,⟨⟨Z910,Z5759,Z910,Z910⟩,⟨(R u104 Z1952 104),Z6964,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u57 Z3032 57),Z4712⟩,⟨⟨(R u71 Z1161 71),Z5994,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2224,Z7228,Z2224,Z2224⟩,Z3413,(R (R Z5107 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1231 u72 72) u84 84),Z6066,(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u76 Z2284 76),Z7274,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3519⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z5326 u127 127),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1487,Z6480,Z1487,Z1487⟩,⟨Z2640,Z7705,Z2640,Z2640⟩,Z3782⟩,⟨⟨(R u76 Z596 76),(R (R Z5571 u112 112) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1787,Z6798,Z1787,Z1787⟩,Z2863,Z4306⟩,⟨⟨Z1046,(R Z5817 u112 112),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z7034,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3197 126),(R Z4950 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5175 u20 20) u84 84) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6158,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z7355,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3583⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),Z5380,(R (R (R u71 Z333 71) u72 72) u79 79),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨(R Z1577 u32 32),Z6548,(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2677,Z7751,Z2677,Z2677⟩,Z3835⟩,⟨⟨(R u7 Z716 7),(R Z5672 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1838,Z6844,Z1838,Z1838⟩,(R Z2926 u128 128),(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z1088,(R Z5844 u112 112),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z7127,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u64 (R u62 Z3275 62) 64),(R (R Z5046 u78 78) u127 127)⟩⟩,⟨⟨⟨Z88,Z5202,Z88,Z88⟩,⟨Z1378,Z6248,Z1378,Z1378⟩,⟨(R (R Z2453 u79 79) u127 127),Z7528,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3651⟩,⟨⟨Z440,(R Z5416 u127 127),Z440,Z440⟩,⟨(R u1 Z1663 1),Z6644,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7799,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4120 u78 78) u127 127)⟩,⟨⟨(R u65 Z853 65),(R Z5710 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1909,Z6897,Z1909,Z1909⟩,(R u121 Z2962 121),Z4632⟩,⟨⟨Z1129,Z5958,Z1129,Z1129⟩,⟨Z2186,Z7177,Z2186,Z2186⟩,Z3357,(R (R Z5079 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5294 u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1424,Z6386,Z1424,Z1424⟩,⟨(R (R Z2582 u54 54) u58 58),Z7614,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3716⟩,⟨⟨(R Z545 u79 79),(R Z5492 u112 112),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1726,Z6727,Z1726,Z1726⟩,(R u126 Z2816 126),(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z914 u84 84),(R Z5772 u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1961 104),Z6982,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z3047 121),(R (R (R Z4904 u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z1169 71),Z6004,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2239,Z7242,Z2239,Z2239⟩,Z3425,(R (R Z5113 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z5132 u20 20) u84 84) u100 100),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1177,Z6024,Z1177,Z1177⟩,⟨Z2244,Z7250,Z2244,Z2244⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5302 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u96 Z1433 96),Z6420,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2599,Z7639,Z2599,Z2599⟩,Z3733⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z5505 u127 127),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨Z1746,Z6746,Z1746,Z1746⟩,Z2830,(R (R Z4174 u20 20) u84 84)⟩,⟨⟨(R Z940 u20 20),(R Z5787 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z6994,Z1977,Z1977⟩,Z3071,(R (R (R Z4916 u20 20) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5157 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u121 Z1265 121),Z6100,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7308,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u7 Z304 7),(R Z5357 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1498,Z6500,Z1498,Z1498⟩,⟨Z2658,Z7728,Z2658,Z2658⟩,Z3789⟩,⟨⟨Z618,Z5584,Z618,Z618⟩,⟨(R Z1814 u100 100),Z6817,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2876 u127 127),Z4340⟩,⟨⟨Z1064,Z5828,Z1064,Z1064⟩,⟨(R u71 Z2023 71),Z7096,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3207 126),(R (R Z5000 u78 78) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5181 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1336,Z6188,Z1336,Z1336⟩,⟨Z2404,Z7367,Z2404,Z2404⟩,Z3596⟩,⟨⟨(R u1 Z389 1),(R Z5399 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1633 96),Z6592,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2694,Z7764,Z2694,Z2694⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5682 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1885,Z6849,Z1885,Z1885⟩,(R u121 Z2951 121),(R Z4562 u112 112)⟩,⟨⟨Z1108,(R Z5850 u112 112),Z1108,Z1108⟩,⟨Z2136,Z7142,Z2136,Z2136⟩,Z3320,(R (R Z5056 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5227,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1391,Z6268,Z1391,Z1391⟩,⟨(R u57 Z2518 57),Z7581,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3668⟩,⟨⟨(R u76 Z469 76),(R Z5430 u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u65 Z1694 65),Z6668,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2769,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),(R (R Z5737 u112 112) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1922,Z6914,Z1922,Z1922⟩,(R u126 (R u121 Z2997 121) 126),(R Z4660 u112 112)⟩,⟨⟨(R u7 Z1141 7),Z5976,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,Z7211,Z2196,Z2196⟩,Z3382,(R (R (R Z5087 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1205 u20 20),Z6036,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,Z7256,Z2250,Z2250⟩,Z3498⟩,⟨⟨Z259,(R Z5312 u127 127),Z259,Z259⟩,⟨(R (R Z1470 u30 30) u61 61),Z6448,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2611,Z7672,Z2611,Z2611⟩,Z3754⟩,⟨⟨(R u80 (R u76 Z584 76) 80),Z5551,(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R Z1760 u100 100),Z6756,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2848,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R Z964 u84 84),Z5794,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1995 7),Z7001,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3118 u128 128),(R Z4931 u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5165 u20 20) u84 84) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1274 121),Z6118,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2336,Z7322,Z2336,Z2336⟩,Z3550⟩,⟨⟨(R u7 Z316 7),Z5367,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 Z1535 126),Z6518,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2663,Z7738,Z2663,Z2663⟩,Z3809⟩,⟨⟨Z644,(R Z5661 u100 100),Z644,Z644⟩,⟨Z1821,Z6829,Z1821,Z1821⟩,(R u64 Z2887 64),(R Z4366 u127 127)⟩,⟨⟨Z1073,(R Z5834 u127 127),Z1073,Z1073⟩,⟨(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),Z7107,(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112),(R (R u104 (R (R Z2081 u72 72) u100 100) 104) u112 112)⟩,(R u64 Z3219 64),(R (R Z5020 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5189 u20 20) u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1341,Z6208,Z1341,Z1341⟩,⟨Z2417,Z7494,Z2417,Z2417⟩,Z3620⟩,⟨⟨(R u65 Z418 65),Z5403,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z6608,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R (R Z2716 u84 84) u100 100),Z7769,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,(R Z4056 u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5691 u100 100) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,Z6862,Z1895,Z1895⟩,(R u121 Z2955 121),(R Z4594 u112 112)⟩,⟨⟨Z1115,(R Z5861 u127 127),Z1115,Z1115⟩,⟨(R (R Z2162 u46 46) u58 58),Z7151,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3324,(R (R (R Z5066 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨Z141,Z5262,Z141,Z141⟩,⟨Z1398,Z6292,Z1398,Z1398⟩,⟨(R u121 Z2542 121),Z7593,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨(R u76 Z482 76),(R Z5474 u112 112),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1701 65),Z6708,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u126 Z2803 126),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z907,(R Z5752 u127 127),Z907,Z907⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6951,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u57 Z3029 57),(R (R Z4672 u112 112) u127 127)⟩,⟨⟨(R u7 Z1148 7),Z5988,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z7221,Z2212,Z2212⟩,Z3388,(R (R (R Z5095 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5144 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1212,Z6052,Z1212,Z1212⟩,⟨Z2259,Z7262,Z2259,Z2259⟩,Z3505⟩,⟨⟨Z270,(R Z5320 u112 112),Z270,Z270⟩,⟨Z1481,Z6464,Z1481,Z1481⟩,⟨Z2632,Z7693,Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z5565 u127 127),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R Z1764 u100 100),Z6769,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2855,(R Z4228 u112 112)⟩,⟨⟨Z1032,(R Z5800 u112 112),Z1032,Z1032⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7013,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 (R u121 Z3155 121) 126),(R Z4942 u78 78)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5172 u20 20) u84 84) u112 112),Z35,Z35⟩,⟨Z1288,Z6136,Z1288,Z1288⟩,⟨Z2345,Z7346,Z2345,Z2345⟩,Z3569⟩,⟨⟨(R u71 Z328 71),(R Z5375 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,Z6532,Z1553,Z1553⟩,⟨Z2668,Z7747,Z2668,Z2668⟩,Z3825⟩,⟨⟨(R Z651 u79 79),(R Z5666 u100 100),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1828,Z6840,Z1828,Z1828⟩,(R u104 Z2916 104),Z4392⟩,⟨⟨Z1077,(R Z5840 u112 112),Z1077,Z1077⟩,⟨(R u57 Z2089 57),Z7120,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3265 62) 64),(R (R Z5039 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5196 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1358,Z6232,Z1358,Z1358⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z7513,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,Z3645⟩,⟨⟨(R u65 Z430 65),(R Z5411 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z6628,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2735,Z7780,Z2735,Z2735⟩,(R Z4086 u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z5699 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6880,Z1902,Z1902⟩,(R u121 Z2959 121),(R Z4620 u127 127)⟩,⟨⟨Z1126,(R Z5871 u127 127),Z1126,Z1126⟩,⟨Z2180,Z7169,Z2180,Z2180⟩,Z3352,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5276 u127 127),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),Z6360,(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨(R u121 Z2551 121),Z7602,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩,⟨⟨(R Z517 u12 12),(R Z5487 u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1712,Z6718,Z1712,Z1712⟩,(R u126 Z2812 126),(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R Z911 u84 84),(R Z5768 u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u104 Z1954 104),Z6968,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z3033 57),(R Z4728 u127 127)⟩,⟨⟨(R u71 Z1163 71),Z5996,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2233,Z7235,Z2233,Z2233⟩,Z3415,(R (R (R Z5108 u20 20) u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5151 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z6068,Z1235,Z1235⟩,⟨(R (R Z2289 u100 100) u112 112),Z7275,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3521⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5333 u112 112),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1490,Z6484,Z1490,Z1490⟩,⟨Z2644,Z7708,Z2644,Z2644⟩,Z3783⟩,⟨⟨Z599,Z5577,Z599,Z599⟩,⟨Z1788,Z6806,Z1788,Z1788⟩,Z2864,(R Z4310 u127 127)⟩,⟨⟨Z1049,(R Z5820 u112 112),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z7043,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3198 126),(R (R Z4951 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5176 u20 20) u84 84) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6168,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2391 126),Z7356,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3585⟩,⟨⟨(R u7 Z335 7),(R Z5381 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 Z1580 96),Z6568,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2678,Z7752,Z2678,Z2678⟩,Z3840⟩,⟨⟨(R u7 Z719 7),(R (R Z5673 u100 100) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1839 u40 40),Z6845,(R Z1839 u40 40),(R Z1839 u40 40)⟩,(R u57 Z2947 57),(R (R Z4510 u100 100) u127 127)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5846 u112 112) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z7130,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 (R u62 Z3276 62) 64),(R Z5047 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5203,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1384,Z6252,Z1384,Z1384⟩,⟨(R u64 Z2460 64),Z7531,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3656⟩,⟨⟨Z459,(R Z5417 u127 127),Z459,Z459⟩,⟨(R u1 Z1666 1),Z6648,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2745 u61 61),Z7801,(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5716 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z6905,Z1914,Z1914⟩,(R u121 Z2963 121),Z4636⟩,⟨⟨(R u7 Z1132 7),Z5960,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2187,Z7179,Z2187,Z2187⟩,Z3372,(R (R Z5080 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5296 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 (R u76 Z1426 76) 96),Z6400,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2584 u58 58),Z7615,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3718⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z5493 u112 112) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1729,Z6738,Z1729,Z1729⟩,(R u126 Z2818 126),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R Z916 u84 84),(R (R Z5773 u112 112) u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u104 Z1962 104),Z6983,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z3048 121),(R (R (R Z4905 u20 20) u78 78) u84 84)⟩,⟨⟨(R u71 Z1171 71),Z6008,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2240,Z7244,Z2240,Z2240⟩,Z3427,(R (R (R Z5114 u20 20) u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21208 ok21208)
