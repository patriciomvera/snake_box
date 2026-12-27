import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s41276 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441023) (lf 891789699013197836) (lf 155653)) (node (lf 837765199679471754) (lf 1026930672914726936) (lf 972885278631592004) (lf 837765199679471754)) (node (lf 1663051) (lf 1080989267109118006) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 1130522265135022122) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155211) (lf 1026915282369413164) (lf 999907975236206612) (lf 1155211)) (node (lf 12148170899) (lf 918836583665713180) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 131954817974344) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437720) (lf 134705073422430) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 118209782145171) (lf 131953878720570) (lf 7674674281662374150170) (lf 118209782145171)) (node (lf 9224227824150619963546) (lf 1116994973712465964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976631495) (lf 1130494775062216712) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195163) (lf 6789140484234552836104) (lf 3195163) (lf 3195163))) (node (node (lf 55528894341157) (lf 16644964487) (lf 7453376409769309945894) (lf 55528894341157)) (node (lf 125907840311429) (lf 918833287144243252) (lf 125907840311429) (lf 125907840311429)) (node (lf 14967054545) (lf 1130488178931875862) (lf 14967054545) (lf 14967054545)) (node (lf 3260747) (lf 909801898499457032) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 116557561364504) (lf 972859988789870612) (lf 1204363)) (node (lf 130304007577765) (lf 1035944469373550616) (lf 130304007577765) (lf 130304007577765)) (node (lf 981897982089117834) (lf 7896161328929044070458) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107217) (lf 138000521297968) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112159649513604) (lf 963869285632622644) (lf 6272631657866327261206) (lf 112159649513604)) (node (lf 1098981675319574692) (lf 963886874261880860) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 132505178579145) (lf 136353132920908) (lf 132505178579145) (lf 132505178579145)) (node (lf 1126034063100707004) (lf 7453115184498247565320) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 10330428896601853558792) (lf 136352864755784) (lf 765702103586127908) (lf 10330428896601853558792)) (node (lf 105015911309487) (lf 8412670155297269645356) (lf 105015911309487) (lf 105015911309487)) (node (lf 48933972287513) (lf 1130525561388253192) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195179) (lf 747672311913824264) (lf 3195179) (lf 3195179))) (node (node (lf 88859811120685952352403462) (lf 810742494416699416) (lf 828755796904312874) (lf 88859811120685952352403462)) (node (lf 118211393167559) (lf 1080983769416679476) (lf 118211393167559) (lf 118211393167559)) (node (lf 15504007363) (lf 1130496975293464602) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 999876089398591500) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630683653) (lf 100064618266652) (lf 792724797103849492) (lf 4630683653)) (node (lf 4228243499) (lf 16643866648) (lf 4228243499) (lf 4228243499)) (node (lf 130305886871693) (lf 1117019163908161594) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007251) (lf 138001460822078) (lf 2007251) (lf 2007251))) (node (node (lf 5435957257) (lf 900819990092513334) (lf 7010555464011580047382) (lf 5435957257)) (node (lf 101717107859607) (lf 131956696973340) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430134467) (lf 1080983771698380886) (lf 14430134467) (lf 14430134467)) (node (lf 3547567) (lf 74773770174472) (lf 3547567) (lf 3547567))) (node (node (lf 119857170497674) (lf 136353669611531) (lf 882795693897973796) (lf 119857170497674)) (node (lf 13356277955) (lf 1117019162968637484) (lf 13356277955) (lf 13356277955)) (node (lf 1117012018962530504) (lf 1130514566540247052) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3408183) (lf 8781442887394336833544) (lf 3408183) (lf 3408183))) (node (node (lf 7046897703) (lf 954862082686615576) (lf 1071953475720249392) (lf 7046897703)) (node (lf 44535120453641) (lf 8486340043499488362550) (lf 44535120453641) (lf 44535120453641)) (node (lf 1099008066820014244) (lf 1130504672546062372) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3514795) (lf 7453223273088327909388) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 9329000476) (lf 882806686598234132) (lf 1630343)) (node (lf 1450033) (lf 963869282075574300) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 8043744296414825070664) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 138001997692998) (lf 2007221) (lf 2007221))) (node (node (lf 46732801155093) (lf 136351656763446) (lf 936831192845123606) (lf 46732801155093)) (node (lf 3825655833) (lf 810742498040643628) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070630109380) (lf 136355549757530) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3260687) (lf 8781325793804024987656) (lf 3260687) (lf 3260687))) (node (node (lf 2885984291) (lf 136354072313867) (lf 792724800862027814) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 837768493851426868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853197) (lf 138000520839188) (lf 14832853197) (lf 14832853197)) (node (lf 3195205) (lf 8781505937789120135176) (lf 3195205) (lf 3195205))) (node (node (lf 1400875) (lf 100062672109592) (lf 936849884542795832) (lf 1400875)) (node (lf 114912455614661) (lf 8043735279319965663286) (lf 114912455614661) (lf 114912455614661)) (node (lf 1108016365720617126) (lf 1130511269750145062) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506539) (lf 765688909446594572) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548883) (lf 1879244811) (lf 972854492306014220) (lf 548883)) (node (lf 24741897609229) (lf 136352864206872) (lf 8191291226307494019142) (lf 24741897609229)) (node (lf 58829979639883) (lf 136355549462582) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960551) (lf 1103483075587145776) (lf 7449960551) (lf 7449960551))) (node (node (lf 1155085) (lf 136350984929291) (lf 972891874627551252) (lf 1155085)) (node (lf 12550824099) (lf 918844280247222300) (lf 12550824099) (lf 12550824099)) (node (lf 44535523156041) (lf 954875278302806092) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905573990584) (lf 138004682096744) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 117659959222406) (lf 918844284475113544) (lf 8191210137324945391642) (lf 117659959222406)) (node (lf 12685107381) (lf 8412616112101741101100) (lf 12685107381) (lf 12685107381)) (node (lf 122609976533143) (lf 1103483072902791176) (lf 122609976533143) (lf 122609976533143)) (node (lf 3375389) (lf 738665112659066888) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499013) (lf 98959536390168) (lf 909818391173873702) (lf 99517413499013)) (node (lf 8412634141899923931268) (lf 8412670159695316156468) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1810649) (lf 1130500273559961622) (lf 1810649) (lf 1810649)) (node (lf 3440973) (lf 972852293282758664) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597587) (lf 125353386082328) (lf 747687700647411732) (lf 1597587)) (node (lf 6936768500368374268044) (lf 1026938369496236056) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 42336231399437) (lf 1117009268303364154) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124990160) (lf 1130514569493037112) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 647199) (lf 98963160465415) (lf 738672809240461334) (lf 647199)) (node (lf 34638441930775) (lf 116555346771996) (lf 34638441930775) (lf 34638441930775)) (node (lf 1728595) (lf 1080981572540874836) (lf 1728595) (lf 1728595)) (node (lf 7449862207) (lf 675614712372822024) (lf 7449862207) (lf 7449862207))) (node (node (lf 1269787) (lf 131955086680140) (lf 7453277329477995986980) (lf 1269787)) (node (lf 12819308721) (lf 8412679162496524402732) (lf 12819308721) (lf 12819308721)) (node (lf 1549287205854838808) (lf 134699569807372) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3375405) (lf 7010528434717234380808) (lf 3375405) (lf 3375405))) (node (node (lf 1035923583015338118) (lf 954857684640038936) (lf 999892582744703018) (lf 1035923583015338118)) (node (lf 7896134315035445444742) (lf 1080989266974900276) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1603338648727339076) (lf 1130511268944838682) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3473751) (lf 6272568601973985820684) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11074117765) (lf 109960223064092) (lf 909818389160312852) (lf 11074117765)) (node (lf 7449600047) (lf 918828887084204060) (lf 7449600047) (lf 7449600047)) (node (lf 130306155323533) (lf 7822338331533634011208) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023635) (lf 1130514570298343492) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 954863185621057590) (lf 7969822184643240591382) (lf 1812111379)) (node (lf 100617327796375) (lf 136354877718556) (lf 100617327796375) (lf 100617327796375)) (node (lf 8043744303020015894674) (lf 1117018066275565654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227913) (lf 6124994647185017716744) (lf 3227913) (lf 3227913))) (node (node (lf 1279038238836817932) (lf 1026938371845161046) (lf 909817291662245924) (lf 1279038238836817932)) (node (lf 13624729795) (lf 7379517383576880857140) (lf 13624729795) (lf 13624729795)) (node (lf 1558297154224275482) (lf 1130525561656688652) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3391803) (lf 7453313342881852227592) (lf 3391803) (lf 3391803))) (node (node (lf 7046832165) (lf 1035926877187244056) (lf 8781505964177399201848) (lf 7046832165)) (node (lf 48933703852101) (lf 7822320307239519846454) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731273252903) (lf 1130514568150859812) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457381) (lf 6272640659568023879692) (lf 3457381) (lf 3457381)))) (node (node (node (lf 79791760533807327459983364) (lf 16643227659) (lf 999900278654697492) (lf 79791760533807327459983364)) (node (lf 11879702701) (lf 98963160465436) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 1080981571735568456) (lf 7449731147) (lf 7449731147)) (node (lf 974903) (lf 1130525565817438282) (lf 974903) (lf 974903))) (node (node (lf 83418980840614172431630340) (lf 918836587893719098) (lf 6494001596149522546714) (lf 83418980840614172431630340)) (node (lf 16711622839) (lf 7822239236948668891180) (lf 16711622839) (lf 16711622839)) (node (lf 52232775721031) (lf 136354877751398) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 6789095448238279049224) (lf 3195157) (lf 3195157))) (node (node (lf 12013838499) (lf 136354743771236) (lf 7453313359374526644262) (lf 12013838499)) (node (lf 117111478853827) (lf 7822320306140008218676) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 138001460477972) (lf 1826911) (lf 1826911)) (node (lf 3162439) (lf 7969876220142187741192) (lf 3162439) (lf 3162439))) (node (node (lf 58827831861283) (lf 954865381221548056) (lf 1071957873766760504) (lf 58827831861283)) (node (lf 114912455614601) (lf 1117009268034928694) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047274569) (lf 1130522264866586662) (lf 7047274569) (lf 7047274569)) (node (lf 3482023) (lf 7010591487311040937996) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138821) (lf 98965375057944) (lf 765694402843820052) (lf 1138821)) (node (lf 1351104630041640972) (lf 1026932871938015256) (lf 1071965570348154950) (lf 1351104630041640972)) (node (lf 99740291233317385855918090) (lf 8412616119798322495546) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192058063) (lf 1130511270421233712) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 24740957888517) (lf 837768496066019380) (lf 1071975465952673812) (lf 24740957888517)) (node (lf 1387139475112869908) (lf 109958276907036) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1513254010252492816) (lf 1117010369022967884) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056413) (lf 6051162634893771505672) (lf 2056413) (lf 2056413))) (node (node (lf 48929945346069) (lf 963880277192015883) (lf 7305658340891777351716) (lf 48929945346069)) (node (lf 12685058221) (lf 7822338316140471222316) (lf 12685058221) (lf 12685058221)) (node (lf 9076798002144061571222) (lf 1130511267736879112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3490077) (lf 6789149491433807593480) (lf 3490077) (lf 3490077))) (node (node (lf 810742502000967812) (lf 116553869918232) (lf 1071947978162110502) (lf 810742502000967812)) (node (lf 1630279) (lf 1117009267900710964) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 1130514567211335702) (lf 1859683) (lf 1859683)) (node (lf 3178833) (lf 738667307118788620) (lf 3178833) (lf 3178833)))) (node (node (node (lf 872488965) (lf 16107233304) (lf 855774093314916372) (lf 872488965)) (node (lf 8707709974640019669132) (lf 136353803845656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1495237412451287052) (lf 8486484160886587736122) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132506990543024) (lf 1130534360702631992) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 1433735) (lf 131953476034612) (lf 7305658333195195957270) (lf 1433735)) (node (lf 65425170161703) (lf 1026938369496236060) (lf 65425170161703) (lf 65425170161703)) (node (lf 6107619411) (lf 1026937270387376212) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 828737101985120264) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 981901276059746388) (lf 8781442902787499622436) (lf 50031738724379)) (node (lf 1548473) (lf 1117010366875484204) (lf 1548473) (lf 1548473)) (node (lf 136903762043093) (lf 1130494775330652172) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309873) (lf 7969759126551875895304) (lf 3309873) (lf 3309873))) (node (node (lf 3288653861) (lf 1035922479140667416) (lf 8781478938181588418608) (lf 3288653861)) (node (lf 8486466157489704943750) (lf 1117019163505508404) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1603338648727093284) (lf 1130525562596212762) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3359067) (lf 7231799293808627335180) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 116557561364508) (lf 792726996127137812) (lf 1105927)) (node (lf 16040468655) (lf 1035922479140667420) (lf 16040468655) (lf 16040468655)) (node (lf 8117504253868195217548) (lf 918844282260521032) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056371) (lf 1130525565414785092) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 963870385144250422) (lf 7674701301061115166742) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 6715425585324827770924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1531272257522515988) (lf 136355549724758) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195149) (lf 7010438362724686807048) (lf 3195149) (lf 3195149))) (node (node (lf 156132597465100) (lf 131955757736022) (lf 1071946878650482724) (lf 156132597465100)) (node (lf 15235375299) (lf 8043600170231632674868) (lf 15235375299) (lf 15235375299)) (node (lf 120410684874907) (lf 134700240912404) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522875) (lf 828737105206640648) (lf 3522875) (lf 3522875))) (node (node (lf 3825606665) (lf 837769590141796376) (lf 7674737348549831868472) (lf 3825606665)) (node (lf 48933166948361) (lf 1080973873946099766) (lf 48933166948361) (lf 48933166948361)) (node (lf 108203214755541699262988326) (lf 134701181108260) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424615) (lf 7231871351402665394188) (lf 3424615) (lf 3424615)))) (node (node (node (lf 109960357789828) (lf 819749699509993516) (lf 999903577189629972) (lf 109960357789828)) (node (lf 131953275027628) (lf 918834384642424860) (lf 131953275027628) (lf 131953275027628)) (node (lf 14027448523) (lf 1080983770758856776) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 1130525566220091472) (lf 16712130791) (lf 16712130791))) (node (node (lf 30238650343447) (lf 963872584167505978) (lf 7453232287984164061210) (lf 30238650343447)) (node (lf 34638576050203) (lf 1080963977670213676) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151174) (lf 1130480481410842632) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227927) (lf 7453178234893030866952) (lf 3227927) (lf 3227927))) (node (node (lf 15235080355) (lf 131956831477862) (lf 828753597881057318) (lf 15235080355)) (node (lf 125908377182403) (lf 8486403092794760036404) (lf 125908377182403) (lf 125908377182403)) (node (lf 12913148743045081579550) (lf 138002668584980) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3293511) (lf 7453376393276635529224) (lf 3293511) (lf 3293511))) (node (node (lf 90068884532267569981440010) (lf 1035930175722176536) (lf 8191327250706466537534) (lf 90068884532267569981440010)) (node (lf 119310502109321) (lf 963870382929657910) (lf 119310502109321) (lf 119310502109321)) (node (lf 1630363545429098570) (lf 1130534359494672422) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506547) (lf 7674674273965792755724) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138823) (lf 109960223064088) (lf 882787994900283412) (lf 1138823)) (node (lf 130304007577771) (lf 136353132675096) (lf 999913473465630800) (lf 130304007577771)) (node (lf 8043708269824413548682) (lf 8043699252721969889338) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317645164718) (lf 1130517867491098672) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000833945388945089052676) (lf 954862082686615563) (lf 7010456384819777716246) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 963882476215304220) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027448521) (lf 1080989268585513036) (lf 14027448521) (lf 14027448521)) (node (lf 2007229) (lf 6789032397843495747592) (lf 2007229) (lf 2007229))) (node (node (lf 31337759285257) (lf 1035937874786959432) (lf 7231889378995314442276) (lf 31337759285257)) (node (lf 11732412989545260630046) (lf 8486421102795223040044) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1777753) (lf 1103496267042521096) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 7453232278088559411208) (lf 3260711) (lf 3260711))) (node (node (lf 8412526040113556504708) (lf 126450682527768) (lf 7969786166841337839658) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 963869283418030132) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7181459491) (lf 137998776467478) (lf 7181459491) (lf 7181459491)) (node (lf 3375445) (lf 882782497342128140) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 94567328481308) (lf 972867685371379732) (lf 1409392645)) (node (lf 3288719399) (lf 131956696973336) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 1080989267377553466) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 1130517868430622782) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1140957193) (lf 136351522578484) (lf 8781397859094644441110) (lf 1140957193)) (node (lf 101717107957927) (lf 119853881704476) (lf 101717107957927) (lf 101717107957927)) (node (lf 14698586323) (lf 136353669791828) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 909801896485748744) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897477251082) (lf 131955623518292) (lf 7674674287159932289060) (lf 85232590957989897477251082)) (node (lf 1597507) (lf 8486529189186280128556) (lf 1597507) (lf 1597507)) (node (lf 14564368585) (lf 1130504670935449612) (lf 14564368585) (lf 14564368585)) (node (lf 3473717) (lf 7010555456314998652936) (lf 3473717) (lf 3473717))) (node (node (lf 3825606695) (lf 819754091852234776) (lf 7969885249331675054128) (lf 3825606695)) (node (lf 57729259987013) (lf 7379535399074901999670) (lf 57729259987013) (lf 57729259987013)) (node (lf 1099008066820260036) (lf 1130496975964553252) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3539291) (lf 6125012663782550487052) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 125353386082332) (lf 855780690384781332) (lf 581639)) (node (lf 12819226791) (lf 819754091852234780) (lf 12819226791) (lf 12819226791)) (node (lf 8707854109071898083468) (lf 8486457146985404858440) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056518695862450) (lf 1130517868967493702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 15944596496403) (lf 100064618692662) (lf 7453367393773962166294) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 7822230229749414133804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311307530437) (lf 1080990369036681306) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326221) (lf 7674521149379438624776) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 1035947770391609434) (lf 6789194543922755797030) (lf 4228112407)) (node (lf 46734412161093) (lf 1080963978207084596) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224362949183415074970) (lf 134701314785300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309887) (lf 7453340364479616499720) (lf 3309887) (lf 3309887))) (node (node (lf 10920724719606016802824) (lf 963870381587218456) (lf 8781541992974418231352) (lf 10920724719606016802824)) (node (lf 57729796874249) (lf 918834386655871030) (lf 57729796874249) (lf 57729796874249)) (node (lf 1108016365720846534) (lf 1130500274633703462) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3359083) (lf 7010528436916257636364) (lf 3359083) (lf 3359083)))) (node (node (node (lf 106507) (lf 954857688331354156) (lf 999906875724562452) (lf 106507)) (node (lf 3959873587) (lf 100062672109596) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 1080989268317077576) (lf 13893198023) (lf 13893198023)) (node (lf 16577781943) (lf 1130525566756962392) (lf 16577781943) (lf 16577781943))) (node (node (lf 84023517438318590189256710) (lf 1035930177937129530) (lf 8781397861293667696666) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 8043618180232095678508) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610110881991) (lf 1130488177992351752) (lf 122610110881991) (lf 122610110881991)) (node (lf 3424537) (lf 693629116385280008) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 16107266154) (lf 7305793449980110340134) (lf 1351717)) (node (lf 117111478853765) (lf 7822338320538517733428) (lf 117111478853765) (lf 117111478853765)) (node (lf 122610177982670) (lf 16442523668) (lf 122610177982670) (lf 122610177982670)) (node (lf 3490121) (lf 891787499989942280) (lf 3490121) (lf 3490121))) (node (node (lf 6862972516324592599178) (lf 918844280247222296) (lf 891820485338775620) (lf 6862972516324592599178)) (node (lf 936859236700815496) (lf 981884781439172662) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177957) (lf 1130511270018580522) (lf 16175177957) (lf 16175177957)) (node (lf 3219847) (lf 8191210129628363997196) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 100064618266635) (lf 7969903243938975268876) (lf 286725)) (node (lf 1417261) (lf 1035937872303685656) (lf 1071964470836527172) (lf 1417261)) (node (lf 50032947060803) (lf 1117018064128081974) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906480301) (lf 1130525563669954602) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269899) (lf 1035922481624170540) (lf 108858631045140) (lf 1269899)) (node (lf 12550856883) (lf 102261695397916) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 136352864485448) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437688) (lf 138003608305758) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 100065692762246) (lf 136351925198906) (lf 8191183115727181119514) (lf 100065692762246)) (node (lf 9224218816401005428890) (lf 7527172396562072010796) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976631447) (lf 1130496974085505032) (lf 122609976631447) (lf 122609976631447)) (node (lf 3277083) (lf 7305649318299359805448) (lf 3277083) (lf 3277083))) (node (node (lf 99517413499043) (lf 16644964363) (lf 7674737338654227218470) (lf 99517413499043)) (node (lf 125908377182341) (lf 1117004869854134324) (lf 125908377182341) (lf 125908377182341)) (node (lf 1827033) (lf 1130493676490096662) (lf 1827033) (lf 1827033)) (node (lf 3293515) (lf 7969930263337716285448) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 117656804573208) (lf 999881586956746772) (lf 1335435)) (node (lf 130304007577741) (lf 116555346771992) (lf 130304007577741) (lf 130304007577741)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (node (lf 132507192107185) (lf 1130534360165761072) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918828891447050372) (lf 981883684142137396) (lf 6493992586751244533782) (lf 918828891447050372)) (node (lf 1098981675520925860) (lf 981901273039798300) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 136355549642828) (lf 16174948557) (lf 16174948557)) (node (lf 909407) (lf 7674476113383164837896) (lf 909407) (lf 909407))) (node (node (lf 10330573028832560988180) (lf 963882479503720524) (lf 6789194542823244169252) (lf 10330573028832560988180)) (node (lf 105015844192430) (lf 954857686116761644) (lf 105015844192430) (lf 105015844192430)) (node (lf 1549287205854937160) (lf 134699302060040) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3244331) (lf 8781397851398063046664) (lf 3244331) (lf 3244331))) (node (node (lf 127005875298467) (lf 837764092583575576) (lf 882798992432857130) (lf 127005875298467)) (node (lf 127007486189767) (lf 1117012566435643444) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 1130500273828397082) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 76972793430028) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 100059182235659) (lf 828753594659684372) (lf 9463472261)) (node (lf 7449468971) (lf 16644964376) (lf 7449468971) (lf 7449468971)) (node (lf 130306155323589) (lf 131953878450234) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 1130534361105285182) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 900819990360948790) (lf 7969786155846221561878) (lf 5436219409)) (node (lf 135802102669479) (lf 136354743484444) (lf 135802102669479) (lf 135802102669479)) (node (lf 14430134419) (lf 1117012568717344854) (lf 14430134419) (lf 14430134419)) (node (lf 3383707) (lf 1071931485487005704) (lf 3383707) (lf 3383707))) (node (node (lf 119859250946186) (lf 136353670062164) (lf 7674737337554715590692) (lf 119859250946186)) (node (lf 13624713411) (lf 136350985437228) (lf 13624713411) (lf 13624713411)) (node (lf 1794139) (lf 1130517865075179532) (lf 1794139) (lf 1794139)) (node (lf 3424567) (lf 7010591485112017682440) (lf 3424567) (lf 3424567))) (node (node (lf 7046750217) (lf 963869282075574296) (lf 7674701319752812838968) (lf 7046750217)) (node (lf 57730333745223) (lf 837769593363054646) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130507971080994852) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 7969732107153134878732) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 16107266076) (lf 891813885987192852) (lf 1122313)) (node (lf 3288719405) (lf 981883680853491740) (lf 3288719405) (lf 3288719405)) (node (lf 7449747535) (lf 8412679177889687191624) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 1130534361642156102) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 136351656099851) (lf 972859989864153110) (lf 46732801187861)) (node (lf 3825639449) (lf 1116991675177533484) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 1117019166726733924) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3293455) (lf 6125012661583527231496) (lf 3293455) (lf 3293455))) (node (node (lf 2886000675) (lf 136354072715354) (lf 7010591501604692099110) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 1080966177230372916) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1810645) (lf 134702522892308) (lf 1810645) (lf 1810645)) (node (lf 3227973) (lf 7305793433487435923464) (lf 3227973) (lf 3227973))) (node (node (lf 58826892337187) (lf 131953609588760) (lf 8781587028970692018232) (lf 58826892337187)) (node (lf 119310502125765) (lf 8412670160794827784246) (lf 119310502125765) (lf 119310502125765)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539307) (lf 7674638245168773726220) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548899) (lf 9328361496) (lf 693636807732150292) (lf 548899)) (node (lf 26941055082509) (lf 954875276826345496) (lf 936857581124190278) (lf 26941055082509)) (node (lf 58829979607107) (lf 7822320309438543102010) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449960527) (lf 1130504673351368752) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740152582149) (lf 136350985707564) (lf 114356189265940) (lf 24740152582149)) (node (lf 12550824083) (lf 954873077803057180) (lf 12550824083) (lf 12550824083)) (node (lf 12396576851988690042896) (lf 1117009269511323724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056411) (lf 630578715964833800) (lf 2056411) (lf 2056411))) (node (node (lf 963870385950048390) (lf 954873081225707592) (lf 972862188887408666) (lf 963870385950048390)) (node (lf 12685107373) (lf 8486403088396713525292) (lf 12685107373) (lf 12685107373)) (node (lf 135804653068439) (lf 1130504670667014152) (lf 135804653068439) (lf 135804653068439)) (node (lf 3391773) (lf 8781388844198808289288) (lf 3391773) (lf 3391773))) (node (node (lf 125906229502117) (lf 100059182235672) (lf 8781559997477323096102) (lf 125906229502117)) (node (lf 8412670170696942895236) (lf 8486457135990288580660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810641) (lf 1130504671606538262) (lf 1810641) (lf 1810641)) (node (lf 3457357) (lf 999873891047030792) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 126452897726488) (lf 765702099425329172) (lf 1597603)) (node (lf 8707709976289488486564) (lf 1035945568885194776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 8043744288718243676218) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124990128) (lf 1130525564609478712) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 81605370723245044590002182) (lf 98965107064884) (lf 6494001593950499291158) (lf 81605370723245044590002182)) (node (lf 31339772698647) (lf 131955623100444) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167571) (lf 1117010369559838804) (lf 5839167571) (lf 5839167571)) (node (lf 1720439936224313406) (lf 738665108095533064) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 32437673631771) (lf 136353133158476) (lf 7674638258362913259556) (lf 32437673631771)) (node (lf 1564857) (lf 8486466138791496826924) (lf 1564857) (lf 1564857)) (node (lf 1549287205720621080) (lf 1130485979237498892) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 3440941) (lf 7231889363602151653384) (lf 3440941) (lf 3440941))) (node (node (lf 1035927981061849222) (lf 963864884028997656) (lf 7010591507102250238000) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 1117018063993864244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1603338648727339044) (lf 1130512368456482842) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3178841) (lf 6493929530858903093260) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221601413) (lf 109960491499548) (lf 972868784883023892) (lf 13221601413)) (node (lf 11879702699) (lf 954857684640038940) (lf 11879702699) (lf 11879702699)) (node (lf 121509793800333) (lf 7896125307828606435400) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023603) (lf 1130517868833275972) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 954863182198259723) (lf 828744801788035094) (lf 1812127763)) (node (lf 105015642742935) (lf 16106995740) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 1080990368768245846) (lf 1744981) (lf 1744981)) (node (lf 3260681) (lf 6272568599774962565128) (lf 3260681) (lf 3260681))) (node (node (lf 156132597514260) (lf 1035945571099918422) (lf 7969930278730879074340) (lf 156132597514260)) (node (lf 14161600707) (lf 7527091336166825705524) (lf 14161600707) (lf 14161600707)) (node (lf 1558295504352788506) (lf 134699570495500) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440955) (lf 7674674271766769500168) (lf 3440955) (lf 3440955))) (node (node (lf 3825508361) (lf 98963160465432) (lf 7453367412465659838520) (lf 3825508361)) (node (lf 57729796874309) (lf 7896107283534492270646) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029808136231) (lf 1130517866685792292) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 6494001588452941152268) (lf 3506533) (lf 3506533)))) (node (node (node (lf 9195012228) (lf 16644136988) (lf 101162049536020) (lf 9195012228)) (node (lf 132503030849709) (lf 131953475354652) (lf 132503030849709) (lf 132503030849709)) (node (lf 6375989319) (lf 1117010368754532424) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 138002266128458) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 954865384644313146) (lf 6789149501329412243482) (lf 1237015)) (node (lf 16711622837) (lf 7896026213243641315372) (lf 16711622837) (lf 16711622837)) (node (lf 52232775720983) (lf 136355549855846) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227925) (lf 7010456377123196321800) (lf 3227925) (lf 3227925))) (node (node (lf 15235063971) (lf 136354743484427) (lf 7674674288259443916838) (lf 15235063971)) (node (lf 125907571876035) (lf 7896107282434980642868) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376087639) (lf 134703328296980) (lf 6376087639) (lf 6376087639)) (node (lf 3211591) (lf 8191237149027105013768) (lf 3211591) (lf 3211591))) (node (node (lf 90067113590792198824411146) (lf 963872580610506776) (lf 8191237178713918963774) (lf 90067113590792198824411146)) (node (lf 119310502125705) (lf 8043744286519220420662) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258185) (lf 1130525563401519142) (lf 7047258185) (lf 7047258185)) (node (lf 3359091) (lf 7231952416195958210572) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1204357) (lf 100064618266648) (lf 792716001010696212) (lf 1204357)) (node (lf 1351106279510409228) (lf 1035940071326973976) (lf 972888577166475338) (lf 1351106279510409228)) (node (lf 99740291233317385788735498) (lf 8486403096093294919738) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058031) (lf 1130512369932877872) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 42333143932933) (lf 900818890580885556) (lf 122052770775060) (lf 42333143932933)) (node (lf 11363446580124630417428) (lf 131954817695772) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 114912858317001) (lf 1117012568046256204) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056381) (lf 6124949611188743929864) (lf 2056381) (lf 2056381))) (node (node (lf 31337759301641) (lf 963880280748900424) (lf 7969741127546529169444) (lf 31337759301641)) (node (lf 1564735) (lf 7896125292435443646508) (lf 1564735) (lf 1564735)) (node (lf 9076770979996205891734) (lf 1103490769484300296) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3522845) (lf 7010510420318724866056) (lf 3522845) (lf 3522845))) (node (node (lf 1026919682631049378) (lf 117653515763736) (lf 6789194546121779052586) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 8043744285419708792884) (lf 56630687899719) (lf 56630687899719)) (node (lf 6913040483) (lf 1130517865746268182) (lf 6913040483) (lf 6913040483)) (node (lf 3211601) (lf 747674506507747340) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409359877) (lf 16643194887) (lf 882795691481792532) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1026940568519524376) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1495239061920055308) (lf 981886980462428218) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811091) (lf 1130511271360757822) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 131953476067380) (lf 7674593214670058078230) (lf 1695879)) (node (lf 93696104730989123407855654) (lf 1035945568885194780) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6107586627) (lf 1080989269122383956) (lf 6107586627) (lf 6107586627)) (node (lf 3219847) (lf 855758700151996424) (lf 3219847) (lf 3219847))) (node (node (lf 50031738740763) (lf 1026937272333533268) (lf 7010591500505180471332) (lf 50031738740763)) (node (lf 1548465) (lf 8412697176895033917484) (lf 1548465) (lf 1548465)) (node (lf 14564384969) (lf 1130496974353940492) (lf 14564384969) (lf 14564384969)) (node (lf 3375413) (lf 8191120055436793167880) (lf 3375413) (lf 3375413))) (node (node (lf 3825524773) (lf 94565113888792) (lf 7305766433879904206896) (lf 3825524773)) (node (lf 1646665) (lf 131953475797044) (lf 1646665) (lf 1646665)) (node (lf 130307497681061) (lf 137999044902938) (lf 130307497681061) (lf 130307497681061)) (node (lf 3440987) (lf 7453160222693544607756) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 117656804573212) (lf 828755793682972692) (lf 73735)) (node (lf 11745452199) (lf 94565113888796) (lf 11745452199) (lf 11745452199)) (node (lf 8707800064226900869260) (lf 1117004871196311624) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859795) (lf 134703328591940) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 7969849206241004863510) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 6862999537914772619308) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544182333624451366932) (lf 1080989269525037146) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3244301) (lf 7231799291609604079624) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 136353804247126) (lf 6789167522324991524902) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 8412535051706494795828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9224371956933029675210) (lf 137999044263956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211583) (lf 8781478916191355863048) (lf 3211583) (lf 3211583))) (node (node (lf 7046897713) (lf 900819985864507416) (lf 7969885253729721565240) (lf 7046897713)) (node (lf 57729259970569) (lf 1117002670965063734) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143526599) (lf 1130534359360454692) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 7305658327697637818380) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13422895238) (lf 837764092583575559) (lf 891820483057057812) (lf 13422895238)) (node (lf 1466419) (lf 954863182198259740) (lf 1466419) (lf 1466419)) (node (lf 14027448519) (lf 1117012567777820744) (lf 14027448519) (lf 14027448519)) (node (lf 16712130775) (lf 134704133898320) (lf 16712130775) (lf 16712130775))) (node (node (lf 47830836387863) (lf 981886982408585274) (lf 7674593216869081333786) (lf 47830836387863)) (node (lf 1414164371814629418) (lf 1116992774689177644) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 103367511432038939215151126) (lf 134699301371912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277079) (lf 7674539163777948139528) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 131956831510630) (lf 8781478932684030279718) (lf 12013887651)) (node (lf 117111747322053) (lf 900818888634728500) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 134704670638100) (lf 14967070935) (lf 14967070935)) (node (lf 3342663) (lf 7674737322161552801800) (lf 3342663) (lf 3342663))) (node (node (lf 102816082665643) (lf 102261695397912) (lf 972881980096708670) (lf 102816082665643)) (node (lf 119311039013001) (lf 1080981570527608886) (lf 119311039013001) (lf 119311039013001)) (node (lf 1630363545429098538) (lf 1130500274902138922) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3252619) (lf 828739304229896204) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204359) (lf 112159246352408) (lf 891795194289242132) (lf 1204359)) (node (lf 95119232770189) (lf 963886874261880856) (lf 999917871512141912) (lf 95119232770189)) (node (lf 927853687049044106) (lf 8486421110491804434490) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436039342) (lf 1130522265537675312) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81000834017446539126980612) (lf 954862086377865268) (lf 8191048005539336503318) (lf 81000834017446539126980612)) (node (lf 103916265447589) (lf 1026932871938015260) (lf 103916265447589) (lf 103916265447589)) (node (lf 132505178595529) (lf 1117018065604477004) (lf 132505178595529) (lf 132505178595529)) (node (lf 1941725) (lf 7010393326728413020168) (lf 1941725) (lf 1941725))) (node (node (lf 48929945329673) (lf 131954818211912) (lf 7453250307880231714852) (lf 48929945329673)) (node (lf 12819325111) (lf 918828889097732140) (lf 12819325111) (lf 12819325111)) (node (lf 48934106603593) (lf 1130517864806744072) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309863) (lf 7674593206973476683784) (lf 3309863) (lf 3309863))) (node (node (lf 1026919682631049348) (lf 7113768984) (lf 792726999885283370) (lf 1026919682631049348)) (node (lf 98531217821735768159698950) (lf 1080981570393391156) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504023779) (lf 1130534358420930582) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 891789696731086860) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 98965106622492) (lf 999889283538255892) (lf 2483134469)) (node (lf 4228259887) (lf 136354743484440) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 1117018064396517434) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 1130522266477199422) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 837769590141796359) (lf 6494019608349008805910) (lf 3288473613)) (node (lf 101717107957911) (lf 131956025802780) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 136355549708372) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 936823494652624904) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 131955623551060) (lf 828752498369429540) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 1026915280154820652) (lf 4765294659) (lf 4765294659)) (node (lf 16711885013) (lf 1130507969470382092) (lf 16711885013) (lf 16711885013)) (node (lf 3506485) (lf 7305703361494888349704) (lf 3506485) (lf 3506485))) (node (node (lf 3288653833) (lf 837768490630152216) (lf 891809490222497840) (lf 3288653833)) (node (lf 40136939708425) (lf 7527109351664846848054) (lf 40136939708425) (lf 40136939708425)) (node (lf 1099008066820260004) (lf 1103478676735262756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3211615) (lf 6272586616372495335436) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122439) (lf 125353654517788) (lf 972874282441244692) (lf 1122439)) (node (lf 16040452263) (lf 900818886352863260) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 954873079279550536) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 1130522267014070342) (lf 2040053) (lf 2040053))) (node (node (lf 15944596496389) (lf 100064887128118) (lf 7674728322658879438870) (lf 15944596496389)) (node (lf 1515577) (lf 7896017206044386557996) (lf 1515577) (lf 1515577)) (node (lf 121510599237829) (lf 1117019166055645274) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162383) (lf 7969669054559328321544) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 119856096428122) (lf 7010555472807673069606) (lf 6375596055)) (node (lf 55530505183301) (lf 1116992775226048564) (lf 55530505183301) (lf 55530505183301)) (node (lf 9224371956382669815962) (lf 137999849668628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3350935) (lf 7969849198544423469064) (lf 3350935) (lf 3350935))) (node (node (lf 10920940896786848202788) (lf 981884780365135896) (lf 7674755362948341383224) (lf 10920940896786848202788)) (node (lf 57730333745161) (lf 1080976072969388086) (lf 57730333745161) (lf 57730333745161)) (node (lf 1108016365720846502) (lf 1103483074916057126) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 7453250294686092181516) (lf 3391851) (lf 3391851)))) (node (node (node (lf 221195) (lf 963864887586111532) (lf 107759119400980) (lf 221195)) (node (lf 12282405043) (lf 131953609588764) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 1117018065336041544) (lf 14966972619) (lf 14966972619)) (node (lf 16577650871) (lf 134704670769240) (lf 16577650871) (lf 16577650871))) (node (node (lf 84023517546404981246148614) (lf 1035930178205564986) (lf 6789167515727921758234) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 8412553061706957799468) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881943) (lf 1103472077786349576) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490073) (lf 6125057697579801018376) (lf 3490073) (lf 3490073))) (node (node (lf 3557138469) (lf 16644104298) (lf 7674728331454972461094) (lf 3557138469)) (node (lf 125907571875973) (lf 7896125296833490157620) (lf 125907571875973) (lf 125907571875973)) (node (lf 14967087321) (lf 16845176852) (lf 14967087321) (lf 14967087321)) (node (lf 3162443) (lf 8781541966586139164680) (lf 3162443) (lf 3162443))) (node (node (lf 783720904639398026) (lf 954873077803057176) (lf 909834883848290372) (lf 783720904639398026)) (node (lf 972888033719779464) (lf 1080983769550897206) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177933) (lf 1130512369530224682) (lf 16175177933) (lf 16175177933)) (node (lf 3416479) (lf 7674728317161321299980) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 548869) (lf 117656804573195) (lf 936825695286984716) (lf 548869)) (node (lf 26941055131685) (lf 109958276907032) (lf 8781560015069509140550) (lf 26941055131685)) (node (lf 58829040083011) (lf 1117019163639726134) (lf 58829040083011) (lf 58829040083011)) (node (lf 1080994217999302828) (lf 138000118644778) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1400971) (lf 94567328989228) (lf 936859778536783892) (lf 1400971)) (node (lf 12282388643) (lf 131953878056988) (lf 12282388643) (lf 12282388643)) (node (lf 8781650092566125297862) (lf 136355549610056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1121531563521802424) (lf 1130534363252768862) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 117657878806662) (lf 136351924568075) (lf 828747000811290650) (lf 117657878806662)) (node (lf 9224227823600260169882) (lf 7822320301741961707564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 118211661586583) (lf 1103478674856214536) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293467) (lf 7674584199774221926408) (lf 3293467) (lf 3293467))) (node (node (lf 125905692565667) (lf 16644964491) (lf 7969885243834116915238) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 7896161325630509187124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1827025) (lf 1130494776001740822) (lf 1827025) (lf 1827025)) (node (lf 3342667) (lf 8191291192222633558024) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 117657073008664) (lf 82470351585300) (lf 1597579)) (node (lf 103915460010125) (lf 131955623100440) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388921925) (lf 954865382698156090) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 1130507972423172152) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 112161729912970) (lf 1035926879402246196) (lf 6789140491931134230550) (lf 112161729912970)) (node (lf 1499191) (lf 1026937269984591900) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 8043744303011894837332) (lf 16174948553) (lf 16174948553)) (node (lf 909375) (lf 8190984947447971807240) (lf 909375) (lf 909375))) (node (node (lf 84628054252196339615170568) (lf 981896878281670732) (lf 7231916400593078714404) (lf 84628054252196339615170568)) (node (lf 12819341489) (lf 1080980470344876076) (lf 12819341489) (lf 12819341489)) (node (lf 12691760790363645214744) (lf 137997836943368) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260715) (lf 6494019600652427411464) (lf 3260715) (lf 3260715))) (node (node (lf 127005875364007) (lf 900814488306286616) (lf 936842187961401386) (lf 127005875364007)) (node (lf 127008023060679) (lf 8486529193584326639668) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876069) (lf 1130504671874973722) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 6051207673089068548108) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 100064886702108) (lf 855775192826560532) (lf 11074084997)) (node (lf 4228243495) (lf 810742494416699420) (lf 4228243495) (lf 4228243495)) (node (lf 114912724033677) (lf 136351924961338) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 1103490773510832196) (lf 2056439) (lf 2056439))) (node (node (lf 1204243) (lf 918834388602028086) (lf 7010591492808599076886) (lf 1204243)) (node (lf 105015642841255) (lf 126450951569436) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 8486529212276024311894) (lf 14698569923) (lf 14698569923)) (node (lf 3178761) (lf 5682272789415183171592) (lf 3178761) (lf 3178761))) (node (node (lf 981886983751221386) (lf 981902375571374166) (lf 7969885242734605287460) (lf 981886983751221386)) (node (lf 14161584323) (lf 136355549380652) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 1130522263121756172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522871) (lf 7231952413996934955016) (lf 3522871) (lf 3522871))) (node (node (lf 3825606693) (lf 981883680853491736) (lf 7969849224932702535736) (lf 3825606693)) (node (lf 48933166964745) (lf 1116994974383554614) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616135) (lf 1130511269615927332) (lf 61029942616135) (lf 61029942616135)) (node (lf 3391845) (lf 738667311682322444) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1677860873) (lf 16643227655) (lf 936849882931986452) (lf 1677860873)) (node (lf 3288702993) (lf 1026919677798285340) (lf 3288702993) (lf 3288702993)) (node (lf 5302214727) (lf 8486466154184659615816) (lf 5302214727) (lf 5302214727)) (node (lf 974951) (lf 1130517869235929162) (lf 974951) (lf 974951))) (node (node (lf 83417800140907063963435012) (lf 136351656796214) (lf 6125057707475405668378) (lf 83417800140907063963435012)) (node (lf 12416639157) (lf 7379517379178834346028) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716100) (lf 136354743533668) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 3326223) (lf 6272586614173472079880) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 1035953267949748324) (lf 7231952430489609371686) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 1116994974249336884) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1810637) (lf 138001057775636) (lf 1810637) (lf 1810637)) (node (lf 3260741) (lf 7453367386077380771848) (lf 3260741) (lf 3260741))) (node (node (lf 58827831877675) (lf 136351656099864) (lf 972878681561825336) (lf 58827831877675)) (node (lf 110514274869385) (lf 954863183674900534) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498697) (lf 1130514568285077542) (lf 57731273498697) (lf 57731273498697)) (node (lf 3285391) (lf 7969786150348663422988) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328481304) (lf 738672804676943892) (lf 77978150488493595035746308)) (node (lf 1351106279510458404) (lf 963882476215304216) (lf 972886378143219782) (lf 1351106279510458404)) (node (lf 99739700883462732043010058) (lf 7896107285733515526202) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449927759) (lf 1130507971886301232) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957921293) (lf 819754097288069172) (lf 999917870841004052) (lf 24740957921293)) (node (lf 1482805) (lf 963880277192015900) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 8412679180088710447180) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2056379) (lf 5534653800828964536328) (lf 2056379) (lf 2056379))) (node (node (lf 13745439023113) (lf 963880277192015879) (lf 6494001601647080685604) (lf 13745439023113)) (node (lf 1548469) (lf 900814490588217388) (lf 1548469) (lf 1548469)) (node (lf 9076798002144061571270) (lf 1130507969201946632) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3440925) (lf 6272640657369000624136) (lf 3440925) (lf 3440925))) (node (node (lf 125905692565637) (lf 109955994845208) (lf 7969930279830390702118) (lf 125905692565637)) (node (lf 8412670172895966150788) (lf 954862084163272756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1777873) (lf 1130507970141470742) (lf 1777873) (lf 1777873)) (node (lf 3490125) (lf 1071931485487693832) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 126453166161944) (lf 792723697592205332) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 117654858416152) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1495239061920104516) (lf 963872581952913466) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1085498367919390896) (lf 134702523285560) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1433739) (lf 98963160465419) (lf 6789149499130388987926) (lf 1433739)) (node (lf 34638307680295) (lf 136353669611548) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107603027) (lf 1080983771564163156) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 747672307484491784) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397651) (lf 136353133191244) (lf 7969786163542802956324) (lf 32437539397651)) (node (lf 1564849) (lf 963864885371519020) (lf 1564849) (lf 1564849)) (node (lf 14564384981) (lf 1130488178260787212) (lf 14564384981) (lf 14564384981)) (node (lf 3457325) (lf 7305676339897124077576) (lf 3457325) (lf 3457325))) (node (node (lf 1035927981531652230) (lf 981879282806915096) (lf 7674674293757002055728) (lf 1035927981531652230)) (node (lf 8486466154191170060422) (lf 1035926877456089140) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13134550210374361710628) (lf 1130514567479771162) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277145) (lf 6789077436038792790028) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 116557292929052) (lf 91266444738580) (lf 13221798021)) (node (lf 11879702695) (lf 963864884028997660) (lf 11879702695) (lf 11879702695)) (node (lf 130305886822541) (lf 8412634141893413404744) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056419) (lf 1103500669115629636) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 954863185889493046) (lf 8781478923887937257494) (lf 10403111059)) (node (lf 135802505322647) (lf 16643866652) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972254741) (lf 1117019165787209814) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326217) (lf 6493929528659879837704) (lf 3326217) (lf 3326217))) (node (node (lf 156132597514252) (lf 1035945571368353878) (lf 936838889426518052) (lf 156132597514252)) (node (lf 15235342531) (lf 7822239241346715402292) (lf 15235342531) (lf 15235342531)) (node (lf 122610245066907) (lf 137998105378828) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473723) (lf 7969822176946659196936) (lf 3473723) (lf 3473723))) (node (node (lf 7046897701) (lf 131953475354648) (lf 7674728341350577111096) (lf 7046897701)) (node (lf 44535120437257) (lf 8412616117599299239990) (lf 44535120437257) (lf 44535120437257)) (node (lf 108203214782563847118798918) (lf 1103503965503078436) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 6789149493632830849036) (lf 3539301) (lf 3539301)))) (node (node (node (lf 109960357789828) (lf 810742499986800684) (lf 891817184522125332) (lf 109960357789828)) (node (lf 16174686383) (lf 136351521865756) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 8412697192288196706376) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 1130534361910591562) (lf 7986798647) (lf 7986798647))) (node (node (lf 17044108140563) (lf 954865384912748602) (lf 7231871359099246788634) (lf 17044108140563)) (node (lf 136351858475188) (lf 8412535047308448284716) (lf 136351858475188) (lf 136351858475188)) (node (lf 48934106488855) (lf 16644964458) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 7231817306008113594376) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 136354743804004) (lf 7969822193439333613606) (lf 11476983971)) (node (lf 117111747289283) (lf 8043681235024925491252) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376087631) (lf 138001997414420) (lf 6376087631) (lf 6376087631)) (node (lf 3227975) (lf 882780300735184904) (lf 3227975) (lf 3227975))) (node (node (lf 90068884478223274941366282) (lf 981886979388424216) (lf 7969885257028256448574) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 8412679167994082541622) (lf 119311039013061) (lf 119311039013061)) (node (lf 1621353597059760200) (lf 134701315325990) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3391859) (lf 7305739392490930634764) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1335429) (lf 100064886702104) (lf 828744798566531092) (lf 1335429)) (node (lf 97318390292645) (lf 112157300195352) (lf 999910174930747466) (lf 97318390292645)) (node (lf 120410416455883) (lf 1080973874214535226) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 1130514568956166192) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217805837) (lf 900818890849321012) (lf 130849266532372) (lf 42334217805837)) (node (lf 1387137825643986964) (lf 136352864206876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14027448525) (lf 8486529206778466173004) (lf 14027448525) (lf 14027448525)) (node (lf 2007277) (lf 6272523563778688778248) (lf 2007277) (lf 2007277))) (node (node (lf 48929945346057) (lf 1026930675263766600) (lf 747687705076613156) (lf 48929945346057)) (node (lf 4228341815) (lf 8043699245025388494892) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061472918) (lf 1130512367248523272) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211559) (lf 7231871349203642138632) (lf 3211559) (lf 3211559))) (node (node (lf 1026915284114751620) (lf 119852807454744) (lf 7231916403891613597738) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 8412679166894570913844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181475939) (lf 1130525562327777302) (lf 7181475939) (lf 7181475939)) (node (lf 3244369) (lf 792710503452540940) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 16644104216) (lf 891802890870751252) (lf 2483101701)) (node (lf 1433647) (lf 131956025802776) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 1080983769819332666) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 1130512370872401982) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 136351522545716) (lf 7969741119849947774998) (lf 1695919)) (node (lf 93696104730989123407855638) (lf 131955757334556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6107586579) (lf 1117018066141347924) (lf 6107586579) (lf 6107586579)) (node (lf 3227907) (lf 882780298318872584) (lf 3227907) (lf 3227907))) (node (node (lf 85231410240267290920763402) (lf 1035944471588290644) (lf 7231952429390097743908) (lf 85231410240267290920763402)) (node (lf 1515697) (lf 8486484153190006341676) (lf 1515697) (lf 1515697)) (node (lf 16711885015) (lf 1103478675124649996) (lf 16711885015) (lf 16711885015)) (node (lf 3391797) (lf 765686710423339016) (lf 3391797) (lf 3391797))) (node (node (lf 2617548809) (lf 131952938418200) (lf 7969849220534656024624) (lf 2617548809)) (node (lf 44535120453701) (lf 136351522308148) (lf 44535120453701) (lf 44535120453701)) (node (lf 125909316706469) (lf 1130534358689366042) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473755) (lf 7674521151578461880332) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 117653515763723) (lf 891806189405683732) (lf 188423)) (node (lf 12819226795) (lf 131952938418204) (lf 12819226795) (lf 12819226795)) (node (lf 8707854109071898132620) (lf 7896161336625625464904) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1859763) (lf 1130534361507938372) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 1026920779927552054) (lf 8191210135125922136086) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 7379508371979579588652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1531270608053633044) (lf 1117018066544001114) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260685) (lf 7305586267904576503816) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 136353804279894) (lf 7010528451209908797478) (lf 4228112411)) (node (lf 1613893) (lf 8486322028001467220020) (lf 1613893) (lf 1613893)) (node (lf 9224371956933029675162) (lf 134701180551188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244351) (lf 7231979435594699227144) (lf 3244351) (lf 3244351))) (node (node (lf 7046832137) (lf 918834384642424856) (lf 8191246182614638837816) (lf 7046832137)) (node (lf 57730333810761) (lf 7822338321638029361206) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941383) (lf 1130496976098770982) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539303) (lf 7453232280287582666764) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13422895236) (lf 837764098019508268) (lf 909834881834975252) (lf 13422895236)) (node (lf 3691421747) (lf 963870381587218460) (lf 3691421747) (lf 3691421747)) (node (lf 14966989007) (lf 8486529204579442917448) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 138002668781648) (lf 16712130743) (lf 16712130743))) (node (node (lf 47832447000599) (lf 981886982677020730) (lf 7969741122048971030554) (lf 47832447000599)) (node (lf 1414164371814629402) (lf 7379535393577343860780) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 103367511405016791359471638) (lf 137997836255240) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3293463) (lf 7969687068957837836296) (lf 3293463) (lf 3293463))) (node (node (lf 15235113123) (lf 136354877988966) (lf 7969849215037097885734) (lf 15235113123)) (node (lf 125907840344261) (lf 1080973873811882036) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967070927) (lf 134705073340436) (lf 14967070927) (lf 14967070927)) (node (lf 3408201) (lf 7969885227341442498568) (lf 3408201) (lf 3408201))) (node (node (lf 102815948431523) (lf 131953878056984) (lf 7674737355146901635140) (lf 102815948431523)) (node (lf 972891882211819716) (lf 1117010367546572854) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1630363545428901930) (lf 1130504672948715562) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3449251) (lf 7231979437793722482700) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 116557292929048) (lf 909809593067159572) (lf 1335431)) (node (lf 130303739125925) (lf 981901273039798296) (lf 1071978764487688286) (lf 130303739125925)) (node (lf 981897982156300426) (lf 918836585679126586) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1080995317645164718) (lf 1130525564072607792) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 112711552835717) (lf 963869285364187188) (lf 693636812966674454) (lf 112711552835717)) (node (lf 9002857885867424759972) (lf 112157300195356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948559) (lf 1080990368097157196) (lf 16174948559) (lf 16174948559)) (node (lf 1941693) (lf 7231754255613330292744) (lf 1941693) (lf 1941693))) (node (node (lf 48932092846101) (lf 131954818244680) (lf 7674611236765148987428) (lf 48932092846101)) (node (lf 12819325103) (lf 1080976072298299436) (lf 12819325103) (lf 12819325103)) (node (lf 48934106603545) (lf 1103500665089097736) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408169) (lf 7969741112153366380552) (lf 3408169) (lf 3408169))) (node (node (lf 1368103) (lf 16106356760) (lf 7010591503803715354666) (lf 1368103)) (node (lf 118210990497987) (lf 1117010367412355124) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369789635) (lf 1130493676758532122) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 909804095509004300) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 98959536390155) (lf 90166933094420) (lf 4630618117)) (node (lf 7449485359) (lf 131956831207448) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 1035930175990972474) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056437) (lf 1130525565012131902) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 837769595309211702) (lf 7010528442413815775254) (lf 5435957261)) (node (lf 105015777091751) (lf 136354072313884) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 8412697199984778100822) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 972852292208459784) (lf 3350935) (lf 3350935))) (node (node (lf 120409073868947) (lf 136353669611527) (lf 8781478931584518651940) (lf 120409073868947)) (node (lf 5033730115) (lf 1080989266438029356) (lf 5033730115) (lf 5033730115)) (node (lf 136903762026697) (lf 1130512367516958732) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522869) (lf 7969786148149640167432) (lf 3522869) (lf 3522869))) (node (node (lf 7046832167) (lf 900818886352863256) (lf 936845486496284720) (lf 7046832167)) (node (lf 48933703852103) (lf 7896044233139708969014) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099004218327990436) (lf 1130500274499485732) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277151) (lf 6125057699778824273932) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 126452897726492) (lf 96764002959380) (lf 1237127)) (node (lf 16040583343) (lf 918833285130780700) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 1080980472223924296) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 1130525565549002822) (lf 2007269) (lf 2007269))) (node (node (lf 29139004497941) (lf 131953610252342) (lf 882787997316579350) (lf 29139004497941)) (node (lf 3825655861) (lf 8412526040109193527340) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 131956025933914) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 8191029983444245594120) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 136354072313863) (lf 7305703377987562766374) (lf 6375858207)) (node (lf 55531042054213) (lf 7379535397975390371892) (lf 55531042054213) (lf 55531042054213)) (node (lf 1810651) (lf 138000118136852) (lf 1810651) (lf 1810651)) (node (lf 3547567) (lf 8191210127429340741640) (lf 3547567) (lf 3547567))) (node (node (lf 10920940896786177097736) (lf 1026920777309929496) (lf 909828286778523704) (lf 10920940896786177097736)) (node (lf 99135754527527676485877828) (lf 1117004869988352054) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1071983720075411622) (lf 1130504672680280102) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 7674611223571009454092) (lf 3441003) (lf 3441003)))) (node (node (node (lf 352267) (lf 981879286095626284) (lf 936857579513495572) (lf 352267)) (node (lf 12550840499) (lf 136351656099868) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 1080990367828721736) (lf 16040714443) (lf 16040714443)) (node (lf 1117028512710705334) (lf 138003205652568) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84023517546408279848181766) (lf 102263641948218) (lf 7010528444612839030810) (lf 84023517546408279848181766)) (node (lf 9224227824150620029098) (lf 837764095804915756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 135804250415303) (lf 1130493675550572552) (lf 135804250415303) (lf 135804250415303)) (node (lf 3522841) (lf 6272631650169745866760) (lf 3522841) (lf 3522841))) (node (node (lf 6778363941) (lf 16643866635) (lf 7969876236634862157862) (lf 6778363941)) (node (lf 125908377247941) (lf 8412634130898297126964) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967087313) (lf 134706147213332) (lf 14967087313) (lf 14967087313)) (node (lf 3195211) (lf 7674755336560062316552) (lf 3195211) (lf 3195211))) (node (node (lf 837765199746654346) (lf 963880277192015896) (lf 7969930296323065118788) (lf 837765199746654346)) (node (lf 972891882211819656) (lf 1117012566569861174) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16175177901) (lf 1130514568553513002) (lf 16175177901) (lf 16175177901)) (node (lf 3359103) (lf 8191237151226128269324) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286739) (lf 9059926040) (lf 8191327223218675843084) (lf 286739)) (node (lf 26941055131661) (lf 131954817695768) (lf 7969930297422576746566) (lf 26941055131661)) (node (lf 58829979623499) (lf 136351656525878) (lf 58829979623499) (lf 58829979623499)) (node (lf 1957999) (lf 1130534359763107882) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 136350985674796) (lf 1071967769371164692) (lf 1663115)) (node (lf 12282388627) (lf 136351924568092) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 8412670172889455689804) (lf 1712209) (lf 1712209)) (node (lf 1121531563521802424) (lf 134706147213416) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 963870385950048390) (lf 136351925231674) (lf 7969849208440028119066) (lf 963870385950048390)) (node (lf 1548475) (lf 7896107278036934131756) (lf 1548475) (lf 1548475)) (node (lf 135804653068487) (lf 1130500272620437512) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326235) (lf 7969732104954111623176) (lf 3326235) (lf 3326235))) (node (node (lf 125906229436579) (lf 94560953008152) (lf 891803992664358950) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 8043735278220454035508) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14832836817) (lf 1130496975025029142) (lf 14832836817) (lf 14832836817)) (node (lf 3375437) (lf 936823496263729160) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 119856096296984) (lf 747682203089190932) (lf 1335443)) (node (lf 130303739076749) (lf 136353669611544) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388921869) (lf 1080980471284400186) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 1130512370469748792) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 253969) (lf 1035926879670681652) (lf 7969732112650693017622) (lf 253969)) (node (lf 34638441930791) (lf 1035944469373550620) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118984) (lf 8486466160781729382484) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 778303) (lf 630578721601978376) (lf 778303) (lf 778303))) (node (node (lf 10330573028832560971784) (lf 1035940073810214988) (lf 7305703376888051138596) (lf 10330573028832560971784)) (node (lf 1564861) (lf 1117009267363840044) (lf 1564861) (lf 1564861)) (node (lf 12691760790363645214744) (lf 1130534357481406472) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3309867) (lf 6789167505832317108232) (lf 3309867) (lf 3309867))) (node (node (lf 819750800901554310) (lf 918828887084204056) (lf 972870984980430890) (lf 819750800901554310)) (node (lf 127008023044291) (lf 1026919678201331764) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731139018789) (lf 1130507970409906202) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408215) (lf 6124994649384040972300) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 102263909990428) (lf 891803990382395412) (lf 13221568645)) (node (lf 7449468967) (lf 900814488306286620) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301325) (lf 136355549495354) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023651) (lf 1130512371275055172) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 918834388870463542) (lf 7674674279463350894614) (lf 1543675923)) (node (lf 105015642841239) (lf 131956831207452) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 1080989269256601686) (lf 14698569875) (lf 14698569875)) (node (lf 3211529) (lf 6051207670890045292552) (lf 3211529) (lf 3211529))) (node (node (lf 15944730714125) (lf 981902375839809622) (lf 891802893152731172) (lf 15944730714125)) (node (lf 15235326147) (lf 6863008549512073887796) (lf 15235326147) (lf 15235326147)) (node (lf 1558297154224275530) (lf 1103503963892465676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359035) (lf 7305739390291907379208) (lf 3359035) (lf 3359035))) (node (node (lf 3288637449) (lf 1026919677798285336) (lf 855785091249979448) (lf 3288637449)) (node (lf 57729259986953) (lf 7527172402059630149686) (lf 57729259986953) (lf 57729259986953)) (node (lf 61029942616103) (lf 1130512369127571492) (lf 61029942616103) (lf 61029942616103)) (node (lf 3424613) (lf 8781388846397831544844) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4899151881) (lf 16644104220) (lf 972878680487821332) (lf 4899151881)) (node (lf 1369121227842879504) (lf 1035926877187244060) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989323) (lf 963880278534307912) (lf 6375989323) (lf 6375989323)) (node (lf 974935) (lf 1130522267282505802) (lf 974935) (lf 974935))) (node (node (lf 83418980732527781374738436) (lf 900822189384204346) (lf 6272640667264605274138) (lf 83418980732527781374738436)) (node (lf 136901614297269) (lf 7527091331768779194412) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 136355549839460) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 6493947543058389352456) (lf 3178773) (lf 3178773))) (node (node (lf 11476967587) (lf 131956697292900) (lf 7305739406784581795878) (lf 11476967587)) (node (lf 112713432342723) (lf 7527172400960118521908) (lf 112713432342723) (lf 112713432342723)) (node (lf 14832804045) (lf 134702925594644) (lf 14832804045) (lf 14832804045)) (node (lf 3342661) (lf 7674728314962298044424) (lf 3342661) (lf 3342661))) (node (node (lf 58827831894059) (lf 900822184887795736) (lf 999900279326097464) (lf 58827831894059)) (node (lf 119311039013063) (lf 1080980471015964726) (lf 119311039013063) (lf 119311039013063)) (node (lf 7047274597) (lf 1130517866820010022) (lf 7047274597) (lf 7047274597)) (node (lf 3309935) (lf 792710507210866700) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1106053) (lf 98965106622488) (lf 747680004065902612) (lf 1106053)) (node (lf 1351106279510458380) (lf 981896874993221656) (lf 999907975907491910) (lf 1351106279510458380)) (node (lf 99740291179273090748661770) (lf 8043681238323460374586) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13503516619794991923246) (lf 1103489672657010736) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 42333143965709) (lf 819754097556504628) (lf 118754235842580) (lf 42333143965709)) (node (lf 1387139475112869924) (lf 1026930672914726940) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1513254010252525584) (lf 8486466156383682871372) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2056429) (lf 5682227753418909384712) (lf 2056429) (lf 2056429))) (node (node (lf 31337759301653) (lf 963880280480464968) (lf 6789149506826970382372) (lf 31337759301653)) (node (lf 1548461) (lf 1117002670293975084) (lf 1548461) (lf 1548461)) (node (lf 8191327264458147414166) (lf 1103489669972656136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3473693) (lf 6494001586253917896712) (lf 3473693) (lf 3473693))) (node (node (lf 125906229436549) (lf 112155286536216) (lf 972868785957175334) (lf 125906229436549)) (node (lf 8412670172896167501956) (lf 1080980470881746996) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 122060556402896) (lf 1130512368188047382) (lf 122060556402896) (lf 122060556402896)) (node (lf 3539277) (lf 675616911396077580) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1089541) (lf 9329000472) (lf 828752495148040212) (lf 1089541)) (node (lf 8707709976289488486540) (lf 131955757334552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1495239061920104460) (lf 1117010367815008314) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507124760752) (lf 138001058168888) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695883) (lf 98965375500340) (lf 7231871356900223533078) (lf 1695883)) (node (lf 34638307581975) (lf 981902372551442460) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704933395) (lf 1117012568583127124) (lf 5704933395) (lf 5704933395)) (node (lf 3187075) (lf 792708304429285384) (lf 3187075) (lf 3187075))) (node (node (lf 50029725442067) (lf 963886877550231636) (lf 792723701350400036) (lf 50029725442067)) (node (lf 12685090993) (lf 1080981569856520236) (lf 12685090993) (lf 12685090993)) (node (lf 119311441764553) (lf 1130493675819008012) (lf 119311441764553) (lf 119311441764553)) (node (lf 3522861) (lf 7453250292487068925960) (lf 3522861) (lf 3522861))) (node (node (lf 8486322024707295297670) (lf 1026915279751708696) (lf 828759095439196208) (lf 8486322024707295297670)) (node (lf 8486466157489772093574) (lf 1080990366486544436) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1603336999258325028) (lf 1130517866014703642) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342681) (lf 7010438364923710062604) (lf 3342681) (lf 3342681)))) (node (node (node (lf 882795696314450053) (lf 116553869918219) (lf 1071947978161569812) (lf 882795696314450053)) (node (lf 12819243183) (lf 1026915279751708700) (lf 12819243183) (lf 12819243183)) (node (lf 8707854109071898132676) (lf 8486421118188385828936) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056403) (lf 1130522266879852612) (lf 2056403) (lf 2056403))) (node (node (lf 12013723795) (lf 963870384875814966) (lf 7305766419586253045782) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 16644964380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531272257522516036) (lf 136353804009558) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 6789077433839769534472) (lf 3178765) (lf 3178765))) (node (node (lf 1279038238836817932) (lf 117657073172566) (lf 972867686445547556) (lf 1279038238836817932)) (node (lf 14161633475) (lf 7896026217641687826484) (lf 14161633475) (lf 14161633475)) (node (lf 122610245001371) (lf 1130534357749841932) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506491) (lf 8191183105831576469512) (lf 3506491) (lf 3506491))) (node (node (lf 7046733833) (lf 136351521865752) (lf 882806689014251576) (lf 7046733833)) (node (lf 57730333745221) (lf 8486403093894271664182) (lf 57730333745221) (lf 57730333745221)) (node (lf 108203214782563847118798886) (lf 1130525563267301412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359079) (lf 7010510422517748121612) (lf 3359079) (lf 3359079)))) (node (node (node (lf 109960357789828) (lf 819749699241558060) (lf 972881979022753812) (lf 109960357789828)) (node (lf 16174686381) (lf 900819985864507420) (lf 16174686381) (lf 16174686381)) (node (lf 7449862223) (lf 8486484168583169130568) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 1130522267685158992) (lf 7986667575) (lf 7986667575))) (node (node (lf 30238247673875) (lf 963872583899070522) (lf 7305658335394219212826) (lf 30238247673875)) (node (lf 1531963) (lf 819749697295401004) (lf 1531963) (lf 1531963)) (node (lf 52232641372183) (lf 1103458883646619656) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211543) (lf 7305604282303086018568) (lf 3211543) (lf 3211543))) (node (node (lf 12013854883) (lf 126453166194790) (lf 8191183122324250886182) (lf 12013854883)) (node (lf 125907840311491) (lf 8412616116499787612212) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376054863) (lf 138002265882644) (lf 6376054863) (lf 6376054863)) (node (lf 3260743) (lf 8781532959386884407304) (lf 3260743) (lf 3260743))) (node (node (lf 90068884532267570048622602) (lf 1026922976333217816) (lf 8191246185913173721150) (lf 90068884532267570048622602)) (node (lf 114912455598217) (lf 8486466144289054965814) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 137999850209318) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424627) (lf 7453313345080875483148) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1597573) (lf 102263909990424) (lf 855766396733407252) (lf 1597573)) (node (lf 97318390292621) (lf 131955086163992) (lf 972891875701358672) (lf 97318390292621)) (node (lf 120410282221763) (lf 1117002671233499194) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235950) (lf 1103496269726875696) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 80999653353768227677749252) (lf 954862086109429812) (lf 6125012669280108625942) (lf 80999653353768227677749252)) (node (lf 1387139475112755220) (lf 954875276826345500) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 132505178595533) (lf 1026932872340865100) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007261) (lf 6493884492663606050824) (lf 2007261) (lf 2007261))) (node (node (lf 48932092846103) (lf 1035937874518523976) (lf 8781397866791225835556) (lf 48932092846103)) (node (lf 4228341807) (lf 8412634126500250615852) (lf 4228341807) (lf 4228341807)) (node (lf 9076798001593970114710) (lf 1130514566271811592) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227943) (lf 7305658325498614562824) (lf 3227943) (lf 3227943))) (node (node (lf 1026919682161262724) (lf 125351036682264) (lf 7674638261661448142890) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 8486466143189543338036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181492323) (lf 134700241584150) (lf 7181492323) (lf 7181492323)) (node (lf 3342673) (lf 828739301008375820) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 16644136984) (lf 936838887815544852) (lf 4630585349)) (node (lf 3288719403) (lf 136354072313880) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 1117012566838296634) (lf 130306155323595) (lf 130306155323595)) (node (lf 679987) (lf 1130514569895690302) (lf 679987) (lf 679987))) (node (node (lf 113261375733894) (lf 136351521865739) (lf 747680008495218710) (lf 113261375733894)) (node (lf 93696104703966975552176150) (lf 136353803845660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430150867) (lf 1117019165652992084) (lf 14430150867) (lf 14430150867)) (node (lf 3252619) (lf 891787497707831304) (lf 3252619) (lf 3252619))) (node (node (lf 85232590831888008332066826) (lf 116557561544788) (lf 7305739405685070168100) (lf 85232590831888008332066826)) (node (lf 104466222612656) (lf 1117012565898772524) (lf 104466222612656) (lf 104466222612656)) (node (lf 136903762043081) (lf 1130500272888872972) (lf 136903762043081) (lf 136903762043081)) (node (lf 3424565) (lf 6789194527430081380360) (lf 3424565) (lf 3424565))) (node (node (lf 7046750245) (lf 136350984929304) (lf 882802290967740464) (lf 7046750245)) (node (lf 48933166964805) (lf 136355549446196) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307497435301) (lf 1130494776941264932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 8191029985643268849676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 117657073008668) (lf 828759092217905172) (lf 319495)) (node (lf 16040452267) (lf 136350984929308) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 8412670170690432434248) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1728691) (lf 1130514570432561222) (lf 1728691) (lf 1728691))) (node (node (lf 945853788618670227) (lf 1035927979182309430) (lf 8781505945485701529622) (lf 945853788618670227)) (node (lf 9076653869361651826838) (lf 7527082324569524437036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1531272257522401300) (lf 1035947768177016922) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293453) (lf 7453160220494521352200) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 1035947770123173978) (lf 765703203097755686) (lf 6375596059)) (node (lf 46734412128323) (lf 819754095341912116) (lf 46734412128323) (lf 46734412128323)) (node (lf 9224371956933029609626) (lf 137999715434516) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277119) (lf 7305766411889671651336) (lf 3277119) (lf 3277119))) (node (node (lf 7046897673) (lf 954863182198259736) (lf 891813888269008952) (lf 7046897673)) (node (lf 48933703852041) (lf 8412634131997808754742) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407143297191) (lf 1103478676869480486) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309929) (lf 6789167508031340363788) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1138699) (lf 954857688062918700) (lf 936856480001851412) (lf 1138699)) (node (lf 3959857203) (lf 1026920777309929500) (lf 3959857203) (lf 3959857203)) (node (lf 16040730831) (lf 1026930673317609544) (lf 16040730831) (lf 16040730831)) (node (lf 16577781975) (lf 1130534362313244752) (lf 16577781975) (lf 16577781975))) (node (node (lf 84022336846697872777953286) (lf 1026922976333217799) (lf 8191102050933888303130) (lf 84022336846697872777953286)) (node (lf 1414162721943142426) (lf 7527109346167288709164) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 119311441748167) (lf 1130485978969063432) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326231) (lf 8191047997842755108872) (lf 3326231) (lf 3326231))) (node (node (lf 8338730055520019054755) (lf 136354878021734) (lf 8781505954281794551846) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 1117002670830846004) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038159) (lf 138003608223764) (lf 14967038159) (lf 14967038159)) (node (lf 3457353) (lf 8191246156226359771144) (lf 3457353) (lf 3457353))) (node (node (lf 102816082649251) (lf 136351924568088) (lf 7969885260326791331908) (lf 102816082649251)) (node (lf 7969930299079227113608) (lf 8412697182392592056374) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1630361895557480490) (lf 1130507971483648042) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3187075) (lf 7969849200743446724620) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597575) (lf 116553869885451) (lf 936831191234035732) (lf 1597575)) (node (lf 97318390243469) (lf 1026937269984591896) (lf 97318390243469) (lf 97318390243469)) (node (lf 981896882577490058) (lf 1117004870256787514) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 134701986414640) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 94567463469188) (lf 963869282075574283) (lf 6125057705276382412822) (lf 94567463469188)) (node (lf 1098981675520925874) (lf 136353132675100) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14027432137) (lf 1117019165116121164) (lf 14027432137) (lf 14027432137)) (node (lf 1810621) (lf 7305541231908302716936) (lf 1810621) (lf 1810621))) (node (node (lf 48932092846089) (lf 136352864723016) (lf 7969759141945038684196) (lf 48932092846089)) (node (lf 12819292335) (lf 1117004869317263404) (lf 12819292335) (lf 12819292335)) (node (lf 48934106505241) (lf 1130522262853320712) (lf 48934106505241) (lf 48934106505241)) (node (lf 3457321) (lf 8191102041038283653128) (lf 3457321) (lf 3457321))) (node (node (lf 6912663591) (lf 16643227672) (lf 7674674290458467172394) (lf 6912663591)) (node (lf 127007083520195) (lf 981883681927544884) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789603) (lf 1130494776270176282) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 936825693675880460) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483200005) (lf 98965375057948) (lf 765703198936973332) (lf 2483200005)) (node (lf 3154468903) (lf 136354877718552) (lf 3154468903) (lf 3154468903)) (node (lf 121509793849485) (lf 1080990366889197626) (lf 121509793849485) (lf 121509793849485)) (node (lf 2007267) (lf 134702925938750) (lf 2007267) (lf 2007267))) (node (node (lf 3288473609) (lf 837769595577647158) (lf 6789194535126662774806) (lf 3288473609)) (node (lf 105015777091735) (lf 125351439925276) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698602707) (lf 981902373625217110) (lf 14698602707) (lf 14698602707)) (node (lf 3514795) (lf 999873890375335944) (lf 3514795) (lf 3514795))) (node (node (lf 102264984453258) (lf 136353670029396) (lf 7453367401470543560740) (lf 102264984453258)) (node (lf 5033746499) (lf 1117018063456993324) (lf 5033746499) (lf 5033746499)) (node (lf 16711885001) (lf 1103492968776024076) (lf 16711885001) (lf 16711885001)) (node (lf 3359031) (lf 792708308187611144) (lf 3359031) (lf 3359031))) (node (node (lf 3825524745) (lf 918833285130780696) (lf 972874283515314224) (lf 3825524745)) (node (lf 57729796874311) (lf 8043618185729653817398) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074083391570215076) (lf 1103483074781839396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3318163) (lf 6789140486433576091660) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 126453166161948) (lf 855785088431357972) (lf 1368199)) (node (lf 8781505959783715651750) (lf 954862082686615580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 1117009269242888264) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 134703462809670) (lf 2007253) (lf 2007253))) (node (node (lf 46731190542357) (lf 131953610285110) (lf 7674755344256643710998) (lf 46731190542357)) (node (lf 31339772813337) (lf 8486313016404165951532) (lf 31339772813337) (lf 31339772813337)) (node (lf 1098999269854716114) (lf 136354072445018) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3244303) (lf 675614717875765256) (lf 3244303) (lf 3244303))) (node (node (lf 1335331) (lf 136354072682586) (lf 7969786164642314584102) (lf 1335331)) (node (lf 55531042086981) (lf 7896044232040197341236) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832853205) (lf 134701985955860) (lf 14832853205) (lf 14832853205)) (node (lf 3178821) (lf 855758702970912776) (lf 3178821) (lf 3178821))) (node (node (lf 10920940896786848202760) (lf 1035927976698888216) (lf 8191291218610912624696) (lf 10920940896786848202760)) (node (lf 99135754527523827993837576) (lf 7896161326730020814902) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1108012517094375590) (lf 1130507971215212582) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 7969759128750899150860) (lf 3457387) (lf 3457387)))) (node (node (node (lf 614411) (lf 1026915282100977708) (lf 972886377069330452) (lf 614411)) (node (lf 12148170915) (lf 900822184887795740) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 1117019164847685704) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 1130534362850115672) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 84023517546408279781031942) (lf 102263910383674) (lf 8191120065332397817882) (lf 84023517546408279781031942)) (node (lf 9224227824150620029082) (lf 1080966176693501996) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441649815) (lf 1103473177297993736) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162395) (lf 6493992579054663139336) (lf 3162395) (lf 3162395))) (node (node (lf 6778429477) (lf 16644137066) (lf 882796793409601574) (lf 6778429477)) (node (lf 117111747289221) (lf 8486421107193269551156) (lf 117111747289221) (lf 117111747289221)) (node (lf 1827037) (lf 138004682096660) (lf 1827037) (lf 1827037)) (node (lf 3244363) (lf 8191264170624869285896) (lf 3244363) (lf 3244363))) (node (node (lf 837764100167843978) (lf 981894675969933336) (lf 936856481612562500) (lf 837764100167843978)) (node (lf 972891882211803272) (lf 1026920777712959542) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15906676941) (lf 1130517867088445482) (lf 15906676941) (lf 15906676941)) (node (lf 3383707) (lf 882782499758440460) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p41276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4926211868b24fa10f421c8e631caa39dc02c845f06760ed49758e8508f615e42739248a5db1fdc3b452eb88be01640ab86af81561b6c357879109154ba638092e78ff21b72972c68d0d164b860418142a5931944322805d00be0b54964486d8092027a332c7f90dd101c634692e500e20b9496492e1064501c697283291c4601c4332868d0326374c0bf81b110da37c497082bd06454b960388e3125ca064c6e981cd1d114b9634992e38ca218f414f52e184b2093c6f88e23037606c46938dd325bf011403552dd8ffe1faa96dc68d258f021496352d98872107296bc5851ced499e0439266a5ab1aec38d52d3808601aa3edc7fb0fb54b46346868b25a14b1e12a81fc833716147424193832600540cd407180e24b2496352d1819a0512967c7f70db54b36345846b08ce4b2e731927d1cd94b2634680b106454b1e9648259049e37c471181bb258e349a964c0710d1a0c8a963d2c300d54aee02f8259257305940d340718d1e193431e92bb2572349c02d92c300e20fc42dc52b9a572191431e8e890d060af40e18df0a58b017c12c816503514b0e347864d0c7a011402385bea573193431e868f0b7616e40268e890c8a4ae458792c3247217a46938b4103ae176c15e8e30a5872c3c7448e7707b2492c69352b991161a2c59b8b4306ea0dac95c52bb8d1e1934322863d1cfe4aec2dd85b90d023a240268b0f07aa0f6c73b92391a4d4b0600b92bf8056064295ec04724714aee347868b0c9a191431e85b90d020dd41b58b43166e222c95ccb1f083e101c73652b78d1a1a2c0418144a56704c46da52ad88fe163a332cb3f255a19943458b330c9e191431e85690ad62ca429a8685057e1442332c6651d094ab6346832315da09646f892ad033e2ce2956c64d0c8a176a3a2c65f06e6159c26e46c18d821d12947d28f0e8d05c60b781710cb14aae32d853d0d014aa6098814a8e6b1fec39a52998cc24a62278c66b072613c294cc27b053d4a5633a865b05d21a1239fc7ff0e7d4a3e3ff87329e8712b4268488181ea0ad23f7c7ef0c7121fe3a082b48ccb21fc59f865b0cca04a444085830afe050c52789af0a9a15cc59484df1642037c255851d02961344774c70d0f3b1fd43ce487f9dd24a642c28b3d10fe22042ba928e9dd3293c33288811666489459f865b0cca04a42b485830afe137c4d78b21095a037c2a4814b0f631ec43ff87088df7196c34146bf9e863c9c1788ee88d131afc37d4665967e196c33292951651199659e866510fe22043448b330aea4a6c2c2862e95f7019c28f8eda8d132cfc32d8569149e1a2457d92ad25562b74175865b0b061a14325829e8d131994273854311020c1c3448579016a4a8a344c4b10a86139c59f865b167a21fc44085690af212749598689249e498428c853b16124aa459052b58cb619c434192b3865218ba958c4a30c514abe2a482f50e9f1edc3e0874ea55b196c1868a4f25562b72954c5fb162e2cec1ac8407099e151c953c79925271ffc3d8528fa53618ba361c65b0d011996949928f15f62cf459f84830c0e21fc4408569149e02dc12e82510c260cdc59c82eb0cca1b0c56e5293a51e2bec59f830d15ba293c34c86070ad24a9c59486730a6a1a1417492930d854a9e1868add149e181c2b48667167a4a9c59c86c3249a146429d853f16422c24255839325524a9627887fd8f321e963ff87a48d8709dc17492a515da1ccc18a86c30ffa1aaa955c277026212c42a487b10f6e1b0c35f87330f321d3c17a92a9254a1a1433a831515d94a9616d92a4a553146429d8b2101c61342953c6710d3a1a6434086830b020cbc31852a5852203744d752a38d1a0bfc180828903f54a3e951868d11020c1c17f830105124a3a951c48310fe22049505299890621fc44092992543097405b529f85224a7638687378fea1cda94ccb3f10fe220494c529b84da02da94cc65b060e1a3424185830d0202dc325825705f94a5e2588548a52b19cc29a8680a52719a4576529182ea4a3e12b81faa51b03d4279528b84aa07e2356c25303f512d625684b506c200343af87f70d594a2632e85b90d361372943c51b250b12ac2675283802600a41c3528182d2059c93c527f85fe49e4042816704aa07ea921c349248549f604384790692108293dd27b1f060efc7ba527ba4ea3e1c1e18f7286071a341858302a4f31a341815277861e1a8293ac3d5077a3de2939c76f24e31f94379526f861209f414e526d815e02cc016526b82d205ac32c450f8cee143c0308479075549a603084790751499e23d8420a4cb018434086710ce60ec2931c05b07e601b2930c6290c62497e128925d890602da92dc56508a9408e846902309da4202343c6710d0d496622e848ea4af016c035525580b60fc403652538b0a48fa928c56508b1493e29f8688a49b196c344524b80b601ba924c395248f122c3b492458fee1e4230ec2510c39490e04384790831145628a86490a1d49062c586a0a47f345c2a28d20a47b15fc3505237810e0d0c91b523b88e601841f08341075548e602d83ef00d948de21a8471083148d623983e9075148ce0c78187005948c612b81fca45f101c2fa47c58ff61f12916c64f0c82180c915c5650d4148a6203854aa44f126405b522581aa0502911c6530c92177c2ec825b034d488625d84bd0059487e0b68253035d) (ReplayFast.packedGroup 6 0x4649c98335184a236c9cb48d991b2236c345868d028633e246cc8fd26f6236434986910c7a19443278a8300d6011402392c30542138c5ff8b5717ca05fc0708d5691b30c5446c4c259b4607546d94a83862a278247ecc2d271a36046a9868d11fa2a0c612938b02112a0e34689f301be2a0a9c5c6910c7a193c9c5539b8c4a186a9c6c68d11fe1a2c0a152b9849a4ae2616c68d178627cc07a8c2d11fe1a2c0a1937b0d1a2f0c15782a901d623f4322864f1b4a367c19a938d04b606b42eb93790a2d4dee9cd832b0d1a0cb4191825925ca4dec6d1539ba5ca369a9cbc68b272d4e666d181c91b654e5e3468142a72b369c9688d8ca727362c9688da48f371fec3cd539184ee0a429c7c27705e94e366da868f0d1a1aa46d885850c5a310a9c5c52d09bd4e26251862ca70f09dc14753859c6e11a47215383806635a29c0c279062a0bd2374c6e90ff21b1a9bfcda10bde36b29bbc26126ee1acc9bf826126ee1acc1959380a6ef0cac9bb937f270337740d881bb1b824df4685537f837207140e88db71a024df60229256a6f7367c0dc8da4a47f48fc67c53778d1a0974191832b04c21a3c16593770c2e187c23b8630a6ef175c130937926ee193c32285170c7a1a0c3458b370ad62cc29bcc68f0b0a120c9b053779c56074c741537588ee02da985c237047237526a6c0551c0637ec6a6815b26154d6e235846726b54dce34682bf06454d86318861aa6234c4430f5355802601aa98bc27726a9183698b80570dc21c64055860d03414d469b093511a654dc61d98490a6df1a2c6fe927d1bf54db6345841d26a6108c0188098a6d7058c2e581a0a6d31fcc38b53679b0e35746819365821a03da9b1c1b1037633f29b0c20b040e36e2364c7f30d914d7e3458d1724fa34529aec5ef1bc94d6e6f2927d1bc54d66231846f1bce16146f5535780aa02ac99280fea6ab0a3c94782f48e8f1ffc3a35319817e02ec98c92d919e14d4e345808724fa107469e84391cb14d461028d2ea69f1a34328864506560b54191534d9bca172c72b534b8ff21b429a4c68b1b3e36b42e5927d1b554d1e72c931f1ce14d1669e931f1a914d0e2d592dd8c724b743e153418ff21c8298fc47f263d4cfe0558099267b1b6c3fb86cea677012c05153398102010c04f53378d1a1a2c66c8c3f02622b1a96cc47125b14cd6234846d1cad4cce3b986bd81561af437246b78d6e4cc636f80aaa65f02ac1cb86df265b1fcc3b6532b80ae01646f1532982be080296cc0810d164b62991c33f09de0e6a98fc68b26054c1e0138200a60b0aac1958e0aa60714242bc53018d1611a423692f79c2a49f470952d181064b42398d27d1cb91ace97b92f325b60964038868d06561acc6f98d331bea08f403c80bb06460a941658d871a9a4c0439892e526051cc602a80ab0dbe1adc39886f101ed4c06231846f1bfe16147014d4d818a032c95b8da08e63043c6ae46b38d6601c497b832b25e64b6c12c868d06460a9416587311a72074c6a642678186118c13347318e62362c02f931f038a4b7c6c1473180be4c040a9930703a2071439846bb8d76118c68d47318176081c121807d0e6202dc0088087110a17bc98247318196054c02a845b01561b7c35b86f101ee043c991873108e61aea991c06b008a355a983c0550176081c121807d260e02dc988c45b04cd4c1e04388850bde38a2980d30125ca3692980c05f25ca07449888cf91b3a011499146b380e24bdc195825900be1a3469b8323054a0b2c3598d8900aa382c121807d0b0a386405e846325ca368c98980cb01561b7c35b86f101ee045c2c18e1a8d673624705824300fa387423786b325ca368a359c15b00aa032c98086b3028e3582980c15b00aa03dc0878d608d671bbc37886b30d6e1c0436f81370156151405e8e151c32021c23880b6a5ef096402f930102ca4c1c97b5321a64202aa993c7f30de14c9637887f30dbd4c863709317a4e203da929d2531a16074c69252f784b24c040b2804901024bdc02f80710d1a0c8c05b82cb25ca4c5c101931b03524c849928e0b0c9a19142ec8e210746075c0378d06a64b116c02f864d0c8a176423983a300de4c7c02a86baa4a707440ea8e2e8e63015422d868b0c9e191468a8d030d7611c423a92531a2e145c69085ef09de32fa35dc23d2632099e05586e304ce1aec39853239b4a368c0e8806b19f14c86989806b263e054c6d281d119f14c7e6c581d119ed4c760a981571b294c6e03d807d1b414c6606180bf1a354c5e0b280490d26194431e829f03214c563048adea627368c0a98d88a60736840a98d868ddb1fdc376530184b21a3419182bd2606010c98053119b4a07146d1530f80be01aa986c0ab259f4b3c362530b89de03fa984c25900be4c1e15e81a68e071f94381530580d6345a981c25900be1a3419182bd00d64c069808dbd1b82074467e5301a602341c0e58e0aa603071c0e28d0aa5f308ac04f52f78d1a4c02038c6930d1e1a3403892f701024be497f8259065a08ac980c16d04014bfe97c8dd325ee37c40da8d2725fb010c92b52fb84b20b5297cd2f700e2087c71192f91a4e0cac0e88e30a5f34bdc0249256a5ef01c419692f2a5eb1fe438052f38d261a3c346822f0466021412a92eea5e308cc977c167040101c696d8e07065a388c03882071a9e0204102886d1ba5)) (q (ReplayFast.packedGroup 6 0x21d42a2815725d601ec029942d1cca032c060846101561b6c36e86df0fee1fe43f987910e021c843b68717026a4f4430f85c328fe395c9ed8de5055e058c0d053d19cca118406080af0166120472b83c127a2513c0f553f78a8a1a2c9fb9411010e11f400f842090eb151497586930d1e1a3402e946908ee186c312946b28da37f470a80b701023504117820710e951b604380b6a8d7021405b546980ba4baca08824128d215140ab807b00a63994060846101561b6c3fb879128da51fc72b93db28d551fe23080c127f151b603d85451cca03040ab805308c202ac36f87f30eda1b743fc87210e021b6c3fb879100ba02bc2408e5707824f440f5944f026a0314004839528a3139c08253d180a6057c0058163072e4f446f2544f8d221a3c101944f013e0294025844ea89f39942308d41012a122aa08c54527ee517ca28936ea7ef1a346fe80851aa6513a975d2eb28da38f4196832b1c3a074471552eb826204cc03d805328224bac243947f046a094412e825727fe37dc9fb8e0d017200c410393bb012d52060439478a8b738540ea8e6aa5d7504403d86910d161a3ca2d808708fa1074210842306861164044947f046a09749ff92eb284d51fea2d947d810e1a2ca3dc47d28f31084a3bc01f016d51d61029376a8b750442a28e37065a0cac70a81d11c5150462a2868b0d1a0bc4a2d801d0032007c05880b304025042a39d373064651c671582cb037e37aaa37c32d1c3951b634682f11c0602146a982571b9f08046f58167036a373aa35ce6b03863792a34c08708fa02daa33c47d28cb017405b54638d1a38dc12e9373064638a416581bf1bc951761968e14a8b7151434682f128b650940428d5304ae08040b3945f28b9518623980b6a8bf1a340428257040200ac345847d08415176a268de4a8b70bc42a28131026601ec029868b072211aca28848708ee515c6fe943f010e107405c8031016e108c04c8235277551462a2868b28b2021c23e841d08465144a2980b704ae37faa2cc68d1bfa02146a98257289d515e23b864d0c8a02146a9825728ab177c30f545380f64bae06083c125d5514611a80b6a89f08046f28167289b06d46e4544b8c364f6c70986251cb151266fb94479c0651163548e06a887352496c8e70a883353c96c8e76a7ff38f471c8d3b0a8a4ffaa1fce031a6637fc2a292d91bf950f62778c2aa87737cc3128dfea8731a8c71e54379b1e37ec71a80cb286b0bc409d54339b1a3644a18d40728254f6635493d8a85f1b94055542d9b2a15146c8542b9b3611a46c85423a76237ec9ed9422a85350a412082431c6a4f6c7215429a76237dc6fd93db27a9508e9b784691c0d4fee9ea9422a5971a2c9654e618c364f6c3128e6127f63962a13c68b1c6a38f493e85451c6d50969b785451c05508e6fb82431c852ffe98d94230276032c5ff5423a78a0bc4a10c6a91c05507e211841ca83b108c245541b821a03e218cc5c3035a0a9418c5419802a06a2a0bcd951aee35240658147026950569d0937f1b69504e2f78412a7ab09049ea5411884237f2a07c241276d50361cc940b8ed21fdc3c88490a8131b243ca540784820bc4004800b0276102c0f85405a4fa39a2a01c4ef26ad4cd699a8e6308ca39b2a00c6db01554ffe96c8e36a7fb4f7411d8df6a7f70f6424853f9878212429fbc68b08ce11ac71b93f5a4fa38d29f9d3f3048e09246ef53f39be2091472147318e6239a29f8c6a91bed4f4e2e593d2a7df17bc6194dc19bea4ebc6e053ed8bde37da9f5c5c71c811fb63fd87ed0c714fa60b182f1040607aa9f3c1bb27cb070c71053e385e20c629f0c5c30c3d4f7e70393af1ba54f7612082371c194f6e2eb861ea7b317bc73453d780a600dc1e98068a6b71a2c9ad53d58492381a9e9c3bb072d4f462e181a8a59b11bc96653cf838639029e6ce0d055e36229e5c24f06454b9e00680ab25ce1ac2371c6e303d61c9e3df8726a5df1a346de8df3010a4bba9e4c2510c3d4f169e28db4a75f059c9d753c78eda0e529e2c2f11c0d4ef60aa807b27791d8e3f98762a787059c11753c18eb61dca9dfc0810d1a085c0fe53bd863204d43ac87bf0e094eee99e80aaa7731b7405552e985e202ac9748134a76f02ac922c491248a1b6a9dac2510c514ece6f982f11c194ec60428d52a75f1a34042821503fd4c260b29308a75b017408153ab8d921b4a9d4c0cb01ed4e9e17881eaa573017c95c53a580fa07aa9d1c6110c9a191434785d908e618a29d0d2e518594e7e349868f0d1a08cc1189397849608026a9c68d272d1d263fd8748985b30b46a9539d866a0b4a9ccc79727271d6c36c4da59b4a075c6d946d78e4e1efc36b538b8102087c43646bd8d7a1e5a967cd9f038636ca616d2cf185a367419a9398985b4e4c67c8143185a4e2a9cbc16d04a608029c5d38b24ad4e4e0a192cf05d229040868d8105820cd49c6cd9f0376368a9c5c6910c7a193c02684e326f7288c4e58b8d01be29a2511ca2301ba03845544a239446038c4cd52cf828630b431e86451b4a4b3c171868314814b3e31e86450d062ed2616c6930c7a1944172829e97ff36543548d9a97cb09340d341db83b623f639c871f8fd21c7a0a1c8fd02852a0e9728d5291fb23f418a937a91b302ac96780688287236c345868d11b2050c6a948d9a6f623f454188d9021a) (q (ReplayFast.packedGroup 6 0x39447428e5d08da090c02980ab0db61fdc36f87f30eda1c5c47c805f0dba1fe43908791049a4fdc738924928de170c0d4815f0c1207c2924c0870d16492247cce850486397423680530c9a19143468deb0bc6058c2e581a111f20e6415282af09ce04246ca4e518d1649f472e83bb0782394491b8e70a7ff178c9dfc5cb187921d612593be8d6f21d435b943f1c7a4ffca4a8deaa7ff1adc19693fea87f21d435b86a51d094ffe0dd8e1c8807526404b840327a704bc00646b790ea51c435b93d3291e50fc05c80c1292a4ffaa1fc6b710ea51c49e9948f1c86090c04392cd02ae01ec029868b01561b6c36f87f70fe61b3c3c8876d295a1acc7069427287e38e4a2993fea83f081ca0f54ad90ea4b3435b947127a6523ca568e42a94b0f04043868b294952b612693f700f6055c12194ad295f0cb471c54ad8d1649f4a4f94a980a6529e05594978db61fdc3c893f8a91f055c03d9497049a52a4a4b824d0d52523aa52d24928dd526ea0e841ea91f4b34120805301561b7c3f9876d0db61fdc3c886cf0d1649f47318e23287e021c34594411cee514e1038471283f507ca4c53d3a8e221d4a29949b27a602fc05c80c127fe093ca5353d390ea51c4a29949b1c86021c34580b508420d0c19c823524fa4b340ab807b00a602ac36f87f30eda4f4c1279481291e172c6ec832b03a237729e9c8751c86014ca138ddf27a638caa4dc0870d1602d42108343067208d493e92cd02ae01ec029949b015602e406086a92881526e35486df0fe61db496680531cc639541dd856b0729514ea38949b28a602fc05c80c127fe0cb4a5354538d6e21d4a4d8e4304861a2ca38927d010e4b340ab807b00a602ac36f87f30e2e52b4a4094af28a65292a57d2cd00f6055c721824300a602ac36d87f70f2251faa56c875259a01ec0ab86b72936390c121805301561b7c3f987170eda1b6c3fb87910d1651c493e93f7295a1a2c93e943f293d52b6a528e58a9570cb46ef54a58486014c3468de71c72058c2e58323054a0682a4fc32d1c69526e43a94710d6e055c03d94978d52525a9fbc47127ed525ea4b80b901825102a4bc241259a014c05586db0dbe1fdc3f987910eda1a2c93e8e63010e4b34a1f8e7728a711c4a3c543f80a60f04043868b0ad64dce1ca924989160ce4211841e8d6f21d492486b7276252546fb46b7a4921adc9b98255049650966ef81bb1c194dce35b88752492390ca38949b26e64fcc11e8247065a37629b9c68b010e1a34100802b083e108c210847102ce07f4101864524fa19342f192cd02ae01ec029868f01561b6c3fb86cf0f225264a4b93bf0c5a4cdc2478de70b963962562c1311589390e0388e428d6f4924345947124fa21d4966815700f6014c7038dd51bee091ca12949b0d6e4dcaa12d2491bee093ca4653738de21a3419182a51a9a06fc6c393731be94926a38808710ea4b340ab807b00a61a4c345868f249202d411a841d0842108c015801706720d0ca4f93b1049a50946fc8df328a600dc1dd80bf287e02ac04486db045e1fdc367875f01360d8c9a885a50329527e924949f04965292a54c0bf0182529ea4892d91c31529643a86a9294737c4a50c1bb1c45527e43a9444a49351c443a949b249252769d89444a937021c34680bf01720304a1f8201003a02dc2388e19277e350a924c87506264fcca3892cd02ae01ec02980ab0db61fdc36786a924915266018809aa92f34c40da8d2ea493021c03d868b0d1a381c0fe8201040600ac0b3841f1ba6108c92480350136353aa38c54510ea39b4a3892eb1c6e525619686b2a8e337943548e37037e06ec71483291c294bae3548e6c90eb21d4975947128f94bae43a947125d611dc43a861b0c4a51ce70e81d51d054bae43a92eb28e3094412d9492a5d721d4738868d25d6513c701947102aa4c74a398e3ca9273874a44c1bb1bd551c630f85c310ea39a4a448e3d292651c499dc45d00a60cfc99d54898c3e170c22e80c100f6014c12080ab0dba1b7c3fc87f30e021c843b6940728de51c672e93db1bd6070c741546f80a64cee1e08396a5d721d47348e710d1a02bc2408e5d291238f41918dcf1c064bac98e937328e14bae1e088751cd20304975807b00a651bc22e933aa92739a422e80c100f6014c3b687f30dbe02aca37c23728dd522643a84811cba0f04057845d01824bac03d805302aa373c7018241267702ac36d86dd0fee1fe43c88721091a108c2038425084e07bc7288d4904064cea6e7c68d1aa6373aa41c1d51c8121d6a41887504b6094411a80b5015a15140ab807b0d16522493e841d25b210d421083392922128c30a85c32902523e029846b0d6e523aa48c0bf017234daa47c0530eda0e5c1dd8de103763842a46cdf3291706ec6ea548984b60944a2e548390ea096c1288235016a02b42a2868b28ba49f420e84232906521e6f3948583763862a41d4532903378ca31c1bb1c25517670a945b8376379243ac54510ea11dc30d862528b64fde345948090eb1a2c9fb948127ee186c43a85451c6e0cb43478630a7ef21d49fb854502ae01ec346845b090211f472b8e3728c63994191942d01820a9406584ef26ae08dca2e48758a8a1a2c43a8477290251ee23b861b0c4a516aa34c1d51c09513e34680852823080400e946a90eb1a2c43a93d1810e51ea43ad3f70482) (ReplayFast.packedGroup 6 0xd0c19c841d084649f46f0824102aa01ec02980ab0db61b7c3fb87f30d9e1e443b686f113e6391c01b812f1bd2399c7098e7d26a6081c04d4e7d879a122a733c0870d16108400f8e4b849a02da097c1f1010e1a2c35b847b08420d0c93e841d08460ce42bc84e71bc2090403d815500a602ac36d87f70f221b7c3f9876d13e6391c01b86dd0ff21ac43678163249200346c7812f09f64db472d83d7091527ce02993cd072a0f141dd8e4f0b02392a0f8cde105e2055435b807b00a61a2c73e845b0af2139ca6089f31cae018498f84f91b22399c065811501f21bcc3f2872503e239bc7368463297939be12d93da83e3364422d824106261944322868d1bca0b640b182af03e222fc30581bb1cda533470a49f38d6e378473e94c105e21174204868b08b615e42b4868d297e13e42c289f32992045473754cf894618c2a66c64d0c8a094430f94b50bbd5306232845f297939f63528e7d1bc2090403d815500a602ac36f87f30de21b6c3fb87910d6e1a2ca3d857909ce39fca628de92982492472b931f1b21531612d8e6126f139fe345947b0af2139c0298e63298a13e406580f9022a39fa730c24d1cc1530634586b728f615e42738de1048201ec0aa805301561b7c3f986f10dba1fe439082f11bd2058c0f8840724925314a6093e6a9971614a64d3471b25530612894c0a98b398c98f8d9aa493055403d9248a98351ec02980ab0db61fdc3c883130ca2191434692592962398c030931f296a0b646cd82af117d52c630d8625038639d2a3dc47f0906398aa0cc3c50782399c2c08e64a7f3014c9db4e7d8d4a1adc34793f91cfa5064736848304b6186ca3d8630a8333784120807b02aa014c05586df0fe61db436e87f90e421c0435b868b280e506405a825b0af2139ca5883949cfb4fe4a2e8de1048201ec0aa805301561b7c3f9876d0dba1fe439087010db61fdc3c882f10d6e1a2ca0394c1294215e42738395078e0f14a6285811cf953162c18e6ea7f33784120807b02aa014c05586db0fee1e44a62824d283239b4a3d93f91cc9506602f8de1048201ec0aa805301561b7c3f9876d0dba1fe439087010db61fdc3c882f10d6e1a2c3469407295a0f0499d93cd072a170c2118407084e139ca0c88ff03de15e410184830146353aa62c3910d6e193432294c51cda120ca63c25128a953166f0824100f6055402980ab0dbe1fcc3b686dd0ff21c8438086db0fee1e4417886b70d16501ca6094a1295a15e412884e71cee0e542c094c3878a39faa60c0530d160f049e68395080e139c0f8857902c6120c6f854ad80a61a2ca50857909ce0e541cd83c50b86187ca5654a188ea120c73b53cd8782122a6f0c1550d6e01ec345868d279a021c93e847b084200ac6f094431aa6517c100824b290211b4a51544388024dbc22f85851bfd3786345847b0af2139c043842106860ce4015927d0626014c34694431aa6517c10093f3049602ac36f87f30eda528ca408053072a0e6c1dd85cb1bc1510e345847b010e108419c840100a64dbca21876d0fe61b7c055823528fa4f529e6c6b729424f342318469297b161473253cda94209240aa86b700f6014c34580ab0db61b7c3fb87f30f221db437893cd276237f4a5d8dfb263e11fc6c385790196139c27c80f9022a3802a5dd3b1067e52eca21c0530d1615e42738395078a0f04a2154bb88ea4fe46ff53cda94209240aa86b72966100ca5d86b702aa092403d805301561b7c3f986f1279a37a6029868b1bc64c7c23f8d850af2032c27384f901f204546f453cd8492014c05586df0fe61bc4189868b297a02d42bc84e728c64c7c27c81bb01fb014c9e68e1b1b12045407e54bf8b0a3962a5ec0850d1a080400e94b528c552ee124815527a7517403d805301561b7c3f9876d0d160cfc9e98dd9296e02d42bc84e7072a0f141e094b99bd216046f354b7810a1a341008167290b071c6db53d3867e014c05586df0fe61db434585cb26760e6c273857908ea5212201c08500f6014c05586b70d1a092c9d7887503fa0804101801d02be4f4ca5a84031cad52d623f80b688071b743fc86b10db61fdc367807b00a6371c69e803508054f4e03d805301561b743fc86b10db61fdc36794b5006a06d46f28d31067e4f4aa5ac6dd0ff21ac436d87f70d9e01ec0298dc91a5e0cfc01893d3a7a6025aa59c24900f6055402980ab0dbe1fcc3b6868b1bfa3754a5a8dfb263e11fca598d86a96b014c345833f0b960e6c99d84e71bfe11d42bc54a18d6e514c70380851aa637c49ef94a0a96715e406582af09ce4d5aa58c3c5078252b673f85811ced4f7e70380851aa637c40da93dea8a7055403d8053090652b49d8825b27b6186c6fd949528a638143b4876d078e1fdc3f987910dbe1244055823b287552b6241943f289e5232a4ad48f1cae37ec22e94571cb1523e1c8846508be37f4a2b8e64a8e708ec1228dd8a8e31a2c241857909ce055403d931f289e37549248d86a89f095ca2754538d16120c2bc84e700a6516419f839b072a170c1e283c10c3e095ca21cdff0b023802a1fc68b090615e4273815500f61934322826104a2186c30f85df00c24c7c05b80851bfa3754a1d8d87048a1174924c0cb055e4d5a47cd24900f6055417888f8a49302e4060944291f323e4a394e518d1e1a34243862d0c12310a47cc68b24fa)))) (q (q (ReplayFast.packedGroup 6 0x51bc727934d0b961034975d413084e49166ea88751a61393e36f87f30eda117c6c1946f1be236662e48e889b070cfc9758e6898370e441ca839906720cfca68934d1cd91b461e0845f00f6014c3688e3d1bbe055c60d93f3276d306e22f812f00f6014c23e8e37067e306c99d85c91c81306e3b5876d0ff21fcc3be86df081a02ac213823f0ee734ec43a8df68da30f0422f8391090e01ec02981550da24fcc24280ab0db61fdc3c8877309ce306c05980af0d160414014949a983701ec0aa805301561b743fc8701016a02bc097812917fe373c9d784ef1b0606d46c247738dbe1fcc3b686db0fee1e4405783c108be014c34593728da3055405a80b3015e117c03d80530d1a1b442738773015609041228deb1baa13bc1008d85004e04123b9c3c108be4912368c47d02aa02d405783c108be01ec029868d0da202ac120824528b2375419f887503fa0e5469882030ee6109c9c994988da3014c36e86df0ff21fcc380876d08060e5235bc6b70b9237ac2778d848d6f3a0c2778d9888070554097807b00120cfc09d82f128b104be35b812f080602fc0608e51065a531a201c6b70806306c368825926f21aca201c4030d6e393c60dc4030d6e04bca5746d18d6e04bc72884038da2100c0978c1b260a390c23193130d66383411e94d4a627306c126832d025e100c3688c1b260a390c231942929a94c16243868f04b639bc30d8e35065a18c260dc6d10d161adc201857909ce04bc60d8e4308c6535c196824729024c7c982931302a606ec6c2531388c601ec02980ab0dbe1fcc37881bb1bd14c1603d81291bb24c4c6c480cb260a4d5aa6bd3f329ab1b4435b868b080615e4273812f00f6014ca69ce35263e13e46c68e3b0196054c08a942581564c9407c4c1b8d6e04bc20186e5090e306c9b0c68f183b09749b04c1b825e5092372c4870d1615e4348868f27b60944030927d296a187c04083a5065a34ec22a8e411c6e109c1ec89088da31adc0978c1d0da21b9460d86b31ca1306e35b825b26f11b963688c1d080604bc35b807b00a61b94721846d2956091c3b687f30dbe02ac09985850c8a0e4432685e30d1e379c31685cb1835515619c833f29a23992372c6d10722100c09786b70dca0974728c5851c711b96326864528a91b4660e868b0d6e100c2bc84e7025e01ec029845f07821b449d8945d1c861acc6fb824309221e543cb87f30eb61db43728399015604cc728545d84b6534a368c3c108be307434586b7080615e4273812f00f6014ca4f8e43048e1b44728945ca93f0f0402994d304ba509260ec6b7025e3074a574c3f85960c8a60ed49f0806399c0978c3f00a6100c35b868b0af2139c1e0845f1839534e22f861f281b170ca06549f825e1adca4f94af8b0a52baa55c46d07221a2c2bc84e700a652ac19c833f29a24d34a0c8398a9a31a2ca5cc08708414b2696480b6a95711b4345857909ce014c1ca839b078a172ca5c549f825e0e4420193db1c86527c2e594aaa93f014c20186b70d1615e4273812f07224f6c72183c128bb11b4a064c1d867e502c1ca4403825e1adc23f8483080638d460e8e130d6651060dd8de2983b04bc35b847f293e100e09786b7090611d42018e39183a386435993d38376379a60ec12f0d6e11d4a578403825e1adc2418e4308f611d422d807b00a61a3c34683c10806090c60e862d27a61acc71b85ef188604cc9db53d38d6e120c23a868f183a18b40978e430806090c23d845b00f6014c346945d0bde525c05581331885307609786b708f6307461fc32d1c6d307660e812f0d6e120c721840308ea1a3c34685ef0c52310a60ec45b00f604bc35b84831c86100c12180530da304cca5344038d6e120c09784030da24ec43598df68da31adc24184750d1e100c316812f1c8611ec23f845b0c9a19142f1948d0da204cc7288c1b8d1a30fa368d3d3048f08f41238dd8880704bc20193b12881100e09786b70906390c23d847f08ea02d4057864d0c8a178c2018c1b0da25344097832d1a751b46348868f0112109c22a86d098371a346fe934d03fa09bc61f46d18d1a30743048c1a880704bc22d807b026604c436881f10806534643a9441865a37da201c12f0d6e120c721847b08b634cc2018d308da304bc35b84831c8611ec22d8dfd1bca100e123840283e300c421380990da21fe43c993cc825f1adc09780bf01720304a6394c105e2534404081f113e6392c9a9858513e60c4c2b486510c8a1a3472c8e65268e53246f3806105b20abca668bc30bde39da4f9c47508fe39620f8c6b7025e02e406094d1010202fca6394c105e2018c345864d0c8a1a341c889f31c964f6c0f894410bc64b6420e8de7087a160c2e58de107ee304a725c05f1c9553462c28d4283e30e449ed85851cca39dc2f781f0a98f161470c54c18b0a52f66a188751bfd4ffe70388751a9d4f6e3268645298d27ce09780c10d6e1a94a5041f187221934322868d27fe379a097c6b70d1607c4200927d08f604bc4f993db1cce52fca43c68f090e118c965946384b64d829edc0870d161adc23d842124fa007c6f193db299a518a9edc68b24fa10049658463297d27ce09786b703e211b422f89f326da096ca3e536d810e1a2c23d8421003e5334727c585290d37861e283bb1c9d27ce96b86b6825f1a2c35b81f108f615e427380870842) (q (ReplayFast.packedGroup 6 0x1b7c3f9876d1836390c6f0810b1c4a37d42e181a902ca072c6e14df580a602ac36f87f30eda1b6c3fb86c5078251bc0028069023235a26f0c56907221a2c322864f0a2e36342778cbf0c120e6260dc07b00a602ac36e87f90e0204bc60d82f102761aa40648d7e98375274135410b849a017c1608be5035a009c2e1810b09ce0e625ffc48309021c5c3688b359c6a1a9c72e471782aa055c71e46d180f6014ca4b80ab066a1b441208e250482075c72046d184d64ec419a8df503ae3812201c6df0fe61db436e87f90e024ceca3784031c6d09ae196812f0d161b4438b8e39166a116c607938504d64fd259ac6d10e2e2cd47288e3c966b1b4438b8e3902ae2ffc60793e892b31a2c04293ed12b509ae7218ddf0d161934322868d0722172c2f1895712b2335c61880b7049633646fb826b03ca2cd2607c25127352ffe36887171c72377c03d805308e211cc23b8e371c6a4fcc721833f0b9602ac36f87f30eda0e5c1e38e408e2f1b44097868b0ca2191438b845b17fe38c460794bf24fa4c7c16c942b25ae4d64157860b17f1303e345845b025e04a4346839108da4cd473b8087083a4fdc91b8581093e092c6f093c5181d2ffe3458bff259a3a142368469280a4c125ffc45b0d164f6c128861b24fa189473884671cc91c5e0aa86d1025e01ec029871717fe38c49f980ab0dbe1fcc3b686f1183652ac6f487170da22ffc0aa807b00a604bc71893f301561b7c3f9876d0de2306ca55868b0af2139c2b492492995306e345857909ce014c73b8e7f0b02530c60d4bff825e1a2c32686450d1a02bc05a847508fe120c23d94a113e6379c73285e30b96335c2f794b319b209bc0fe47178da21c5c5ff93130da21c5c5ff93f3025e1a2c3468e5b072249f49b993cd05e24f6461953cd80c24ca29b9c15500f6014c05586dd0ff21df43908701025e1a2c34693df25960bc40b19407081a23d409c81eb0846025410180a51a9d396e097868b0c9a191434685e3260a396c2e5895718620bc4994c6a92902380a5ffc2510c361894a588de68e2f1b445ff93f30e2e4c1423992eb9ce21aa473b47178c9a19141c885e32626055403d805301561b7c3f98717016a02bc097868b0d1a396c2e58c3105e20c543548e032652068272dc6a71d092ffe0aa86d100f6014c23e8477090239946f38e59067e091405586df0fe61db43728397078e39d2372c5c91ce91b463688bff1cb6116c22f846308ba1b949654e5b97fe377c368807b00a61a2c72d85790dca139c9f994d30782502c7234e5b825e01ec23f848308f638d47218e370b960cfc99d93931c9f1dac6c1c7f90ef92ffe368812f17fe116c22f846308ba38c49654bff82aa1b44097807b00a61a2c6c1857909ce38c49f980ab0dba1b7c3fc87f30e021c843be876d0de2391c5ff8e7f1bd2018493e931f249250cca4094b297ff1a2c2bc84e7025e38c403d815500a602ac36f87f30eda391c36e87f90efa1c8438086db0fee1e446f18e632492363c27d8e5b07ae122c2118bff1cae34f6043841c97ff04bc03d8bff084e504c69e88751bf5391e02983c1183538c6345868d27b60944030927d296a50fc6e0c2f111e9360e0aa86d1025e01ec029847f090611ec9f980ab0db61b743fb87f90f221df46c18de31bca37c419f92eb2799360e03d815500a602ac36e87f90efa1c8436d87f70d9e11ec23f80b5015e04bc3468dc1078251ec72b8d83082210342f780051c8d370603d815500a602ac36e87f90efa1c8438086450906193423f85e308f602cc0978dc11cae360c5ff840c9b8301ec0aa805301561b7c3f9876d0dba1fe4380812f0d161a346e082f1027630c406280090196172c1ca94511b35370603d815500a602ac36f87f30eda4f7ca5985cb275e4ceca2646d18da2373c6e093cf1bbd373e345846108ba1cc26e0cdcf0da2503c9f99305262601ec0aa805301561a2c93e86dd0ff21df4097807b1b82393c0df8e3128264dca718c3351c61393e345927d0dba1fe43be812f00f6393c9ef5481849651aaa07c15500f6014c9ed825100c251aca078155025e01ec345868d048a4fe41ec8e0528b30bc447a80b6a81f37bc1ec940f1ba9373e3688dcf1c7a38d424093e98d46390a9c9d413081a37dc21388751a754dce3548e689c9f1aa47348e03081a21d42138d489b9f1b44029812f1c9e116c03d815527e602ac9828dcf2625395636e87f90e421c040aa807b25964f7ca038e54a62737ac3548df09b9f1a2c93e86dd0ff21df46e08e550d52116c05a80af025e01ec6e74e558dba1fe43be845b015e04bc03d92cb081a108c21284271caa353c02580a09b9f373c73494131c05370636e87f90e020554097807b001204ec0df81b505e20cd46e053059cba1aa47314e4f82aa116c05a80af00f61a3423e84811cae378c12280ab0db61b743fb87f90d9e1c04390877d1b06103400294071c8f37ec43a81fd1a7a080c04d4d83848a02bc03d8423084a109c7238d3d10ea012c6fd93e901452ffe0aa807b280e37ec0da93af1b8d1b4603d80530722117c1e086d127b64fcc5ff8e3d02ae4eda5ffc3910da24f6c9f983c108be04bc03d812900a61a2c0aa80ab0dba1b7c3fc87f30e021db460d84e71b06021c210801f005202dc125810517fd360e36f87f30eda1b743fc877d0722117c097807b1b06) (ReplayFast.packedGroup 6 0x354c0558dd90dbe1fcc3788e27183b307407ec68b0af2142427384f901f9389e08580851aa637640f080b51cfd2cd6123848702161a3459a825d06464b5c97f88f3057a12040e88e26a5ff042c96b92ff26c14b5e709848126c12cd6123848702164b5c479848309022cd2981d3031b194b5e12392d7187e121c085868f0c624e4c12392d725fe186c12b948aa5ff1204a2052d78216384c2408e6f04d74f9c6ec4247890e042c097864d0c8a1a3c1c8826b0c5a091c35992ff1c8f178c9b94247890e042c347826b0c5a091c1e0812f00a61a2c72381550e2e390c2bc937309ce5032723c26b1c8e4ec496b539385e23532723c48702161a3c135862d048e0e44097807b00a6193432293f30bc6391c9c980aa9c8f0e44322864d0bc6121c347862d0d161b7c3f9876d1c8e139c2bc92ef26e64c2a977ce0d1c4630763548e1c84d7091c243810b0d1e30740858487048e23cc345826b02aa1c5c2bc84e7293d23ce347946284d70f04243826b080623cc6c4c2f1187f06ec6ef48f382161a3c3188d4c880701ec029810b27ba02ac36f87f30eda1b743fc870103c204bc345868d276623cc09d80c50012032c1ca94511b1109ae085826b080651cc11c8dde880709ac123807b00a602aca45945f04ae4f84201426b821609ac7064247890e042c097868b0d1e091c9d88c3f0d6618b497781550e2e390c6fb847b263b38dc2f78cdca5df042c12393b1187e1acc96bd3fb25dd3536097868b0d1a30d265fc68b0d1a4ecc61a4c3f848e02d43468483197e1c5c61f931c997f11f42418247276202d41e08391021604bc029868b0c8a1a3432792d706460a9416585171a9a4bbc11b93b7197e079c61553b79c3a13bc6c44d4d8722380c6fe8d87067e353427786f727820e5296bc47d016a121c085807b00a61a3c9db93dd25ad4ede23e8247276202d4243810b00f6014c3478df71be608ec96bc0ab0806170c3188616848f0e44243810b025e1934322868f25ae18b42f182472727055472193738d1633743048cd8848f042c96b824725dd4c4670686a91c45091e9f9824725fd4c2e0dd8df0a5af042c24192d702ae524a96bc10b25ae0784977930b047e3762977c07b29514b5e34680b5015e042c03d948d0402059c97792d70472521296bc0b502164b5a977c0b5015e1a34a4681fd040611f402980ab0dbe1fcc3b692ef2622170c0dd933b1bc94bbe05a92d79bb239fe0da92ee84d70f04085807b00a651cc9db410b825e1a2c130826b00be4ec4126810b08b607c473f942328964b5c72180b70c16256a96bd2cd025e1a2c3468e5b05e252fc47a94b49cff07c422d824d0722119473393f7181e4cd2733ce671cc907c622d845f08c611749658e6f1cce395a085c10b03e2055419694af0e2d07c619681f1021609ac12693b100be0984097807b00a627cca25942901561b7c3f986f125ae39fc73a8de0a5af38e472193f725ae02da73ac68b0d1a51626f0d3f11c0d27ce4f986d118363784718c6a91cb5378671c84731c69306e3688e7708e6398a5ffcdff08e637ea368c477090239620f8c32d021609ac12693b1025e01ec02981f11bc24fec05586dd0dbe1fe43f9877d0eda2ffc3688e3111f2399c60d9419067e2ae4a5646d180f609ac9d8824d021607c46f0805f025e1a2c34694590da1378613080530c36187c607943b0b8638e4a2a8e7504820f1c99741f1821609ac9d8807b00a607c472a93fb0156378471c84751c79378636e87f90efa042c72a826b276204bc03d8de111f211d423d94a11572399272ac48308ee39c20f8c10b04d609349d8812f00f6014c0f893fb01561b743fc877d0d4e2ffe6fb8e391c864fdc55c8e368da31aa49ef41f188ee1a9c71c410b84d6093402f812f00f61a2c346810b0da205540a9832d0e2e363405b85790a12020404388f51c6a34ec71b812b03e11b46196810b04d6093402f812f00f6014c34586d1285202ac36d86df0fee1fcc3c886f117fe395473f8e431c7a38d493e94b525af256471b4e7f849a4ec402f812f0d161a3472d85791cfe399c73082f1186623d42f794b51cad398627380531bf6142427c8d871c02032c08a80f89cb71a2c3468e5d1c063a1493e82f127de39a272ace6f298a39725ffc07b00a6042c135824d0da250a405586db0fee1e4472a8bff27d139560858e6104d538c636f87f30eda1b743fc877d0e0209ac9d8812f00f6014c34588f90af2139c733839518360024a1a48f9825e01ec7428e0311f22ae47344df58782014c345857909ce51725ffc10b04d609349d8805f025e04a4345868d016e23d435493c4924b109c492410b865a042a55cc33f2825042e0858ab902aa1c5c23f8e349573042c5ff8ab91c6a390c23f9438957309ac9d88bff27f601ec02980ab0216121c097868b0d1e1a3472a86a906320bc43148c348633380c23f8dfa82172ffc13593b1025e1a2c346810b02aa1c5c6fb8e4308f638dc2f78c3302562ae2085c26b27622ffc9fd812f00f6014c055810b0dba1fe43be83191c7a390c23d8e37067e4e4a18cc26b27622ffc9fd807b00a602ac37087e50eae1b7c3f9876d0dba1fe4380810b049a017c0978de105e204ec004831928dd37869d88e0308f6306e36f87f30eda1b6c3fb8791276252ec6fe410b87822ffc135824d00be04bc03d80530156))) (q (ReplayFast.packedGroup 6 0x172c2f189572651042e097800b017e02e406080fd0216193432284730bc64c142e581ed0d520f1c74141ed8d1631bc24d937282171a2c32686450d1a386471c8e77297a0bc43548c331ce217bc3048e65186249f423d8e670bc503f60858477181e002c05f80fd00ca38320cdd2f50ed5042e00580c1017202fc70c8e39297a0196178800b025e1a2c346806513d9002e085800b033607b403886b3080606ec9ac41ed8336002c08580630d1a097419181ed28fa104415e858524a6091a208c585048e06ec9ad8dea848f38542338e1c83db042c123800b08b6386447993d28337002c097868b0d1a07b436892cd08221c041788c330c16066a380c00b0da24b34123868b270a390c71e927d08da52fa368c1ed0016116c368805f1cde096ca3e87011c6a119471b470188b604bc73a46d18e02161447c94890da123e600586d103764d6a398c20715f11c060f6800b08b6091c085812f0d161944322868d1c7223cc1788de70e02396493e8e6508ce53249a382af05b22efa380c10b0016116c479824708ca11ac732936d1ce11b46005845b048e042c368825b289651f42328e148da3042c1238e1900161b4459a84670b0a3872368c00b048e042c232846b1c2a4db470e41ed801607b49668411033611b423485850d9f1a2c398441180164b34123868b1cee39c42368469297e49f47324403a602388a0f6c00b03da37dc201936f0802119ca298e02880711aca4794431c0507b622d944e81fb513c6f9400b821603f400581ed0d6635320f6c00b01fa018c346825d064607b415e925283db03f436881d51bdd002e07e8247021604bc03d80530d16382c20193b127fa02ac36e87f90e021c843be8c3f1b121b3c47c8e431c6a49f471b89590bde504c208800b084607b41018207014a34ea47cc9f327fa382c03d868b0d1a0bc4619813b000e032406581eb040e4d4c6bf94330d5217bc72d931f1cad1b3e6c48c3f048e382c03d805301fa042c20193b127fa02ac36e87f90efa1b6c3fb86cf025e1a2c47c8e391c862ae471b808725b211c4a0f8d3a91f3362461f82471c1601ec02980fd0216100c9d893fd01561b7c3f9876d0dba1fe43be8701025e1a2c34682f1186604ec00480c91bd2389c6bf86a90c1223e41cd84e70af1389e23a88f90d5235fa6f4c68d0d161a3c3168c349b1330fc1238e0b00f6014c07e810b08064ec49fe80ab0dbe1fcc378812f0d16381c6fb8d8913e637a42bc8e309bd3381c0978e611c61362620193b1048e37fc6fb8c3f1c0e382c03d805301fa042c9fe80ab0dba1fe43be85850d5223e261fc2471c1601ec02980fd0216100c9d893fd01561b743fc8701187e520c12d805f048e04bc03d868b0d1a0bc447a813b01924dd46b84c3fa76251a260ed35d1be1100e07e8c3f183a091c705807b00a6100c9f980ab0dbe1fcc37886d11be237a47234c1d880603f41c88c1d1b12191432685e3021604bc345868d186630c430494a29c27027c6a74c1d81fa30fc12384031c1601ec02993f301561b7c3f9876d01fa1b446f88dd5183a52ac7234c1d816a52da368c1bb01f9100e1238e0b01fa042c20193dd1839100e1238e0b08061b4407e944f2915382e0aa8e510e2d100e201810b27ba03f460ec12f00f6014c345868d01561b743fc87010e4206ec6ef82f111ea04ec00381eb0406081c1028d3110da36da201c39101fa100ca2b948a880703f412393d281fb042c07e826b01fa091c0858e1908ee097471084032896070c6ec440384ba11dc30f868d0646388432686450722177c15e81d71c1503f6123810b1c3204bc03d80531c1a055407e8e23049202ac36e86df0ff21fcc38087210efa1bc42018e13166a30749d894311be530762398e0d1c46055460e8dd88807042c706815500f6014c07e8e23049202ac36f87f30eda1b743fc877d048e386471393b11be6100c98883c511f2160470d4e279c4638649778475295503f60858e0d02aa091c70c847701fa4ec412d944b1be6100c1e38e2081fb091c0858e1908ee38340aa807b00a651cc6ec80ab0dba1b7c3fc87f30e021bc47138e1301fa1a9c70e4e27821638340aa82471c3204bc03d839128ae4ecc09d80c91ac1091e085812f0d161944322868d090e091c22d845f08c611746e792cb290e4d8459a8e7f24fa4c7c71b8de51c4e514a73fc45f2881389e16c8d91197f0bc41578bbe966b1a2c97b424782162cd412386b3197e35360e881bb0656377265fc10b166a091c135c6b304d5091e243810b0d1e2cd43168247025e01ec029868b0d1a39fc65f93b127f64bfc0aa80ab0dbe1fcc3788d4d0d5230d472d82f11cc215e26a6cb35197e4ec40978247090e042c347862d25fe04a46a64cbf9cfe121c085868f166a18b4123812f0d16389c65f815502a64c0c38b4cbf997e30fc59a93f300f6014c05586df0fe61bc465f824725ae1aa40dd8de91bd54b5e59a930b197d39fe243810b0d1e2cd43168247025e39fc9d892d725ff1a2c7218e351bee49f498e52d7a762121c085868f166a18b4123812f02524b5c23f8e5b0d5235369e28d4ca5af1a2c3468dfb05e230d273fccbf187e04bc1238b35090e042c347862d1c4e11fc0dd93129c8f1aa46f54e278c9a19147238e62997f121c085868f166a18b4123812f00f6014c7068e131c4632fc0aa8249010a) (q (ReplayFast.packedGroup 6 0x7b2135c0b5016602bc00593a128f652d423d84110bde395a0f6c0c108b602d405780530d161a3401a92d1028a009c062820103da100493e936f1bc6363c6b6807d055e043499041ed88b6002c9d0805303da01f405586df0fe61bc413585ef1bca36442428d6e84d7014c6cd8d7f090a37c20f6c45b016a02bc029806304d637546c3807f055e02ac9929366806b030422d80b5015e002c9d080530d161a346d58db524fa4dfc6d693af10ea07f403f8d9d1a5a080c0558035084e4cf404d40658ca2191407e877325a20194059868b0d1a02bc0a28027273a2f92032c68d016a02bc3458145004e080406292d100164e840f6847b00ca05646cd8d910c1b17bc6c34065a7aa030422d800b2742014c03288f900fa02ac36f87f30de2307402985cb1b3635fc242c2af26c90196060845b016a02bc02980651cda37941358d910c1a35ba0f6d2d107221a3405a80af0d1605140138201018a00a4060848708b6002c0978485083e108c0f6800b025e4f540298e851c0637ac6ca8d770c1b01f40b182af021a18320f6d3d50782030402981ed11f201f435748f99c0e172c6ea41eda7aa0304029944500fa07b23b9c0c108b6002c9d080531b6a09243b993b126364dfc23d812f294d1dce0058db52742367c3b9937f08f6182a3b9c00b0d6f4ebc0da8d9c8c17002c6da86a91b6107b605586db0dbe1fdc3f987910eda529207ec00b0d161a3412886e50da203f46d38e390106051400d80b700164e546b4810d2706014c22d847d0906120471b8e3d1c6a0cfc3b940fd8dca0944005868b0d1a03f44ac80fd03da1b9400584031c96094407e861b27b6018494d44038d221a2c34780830102021c6968455124a36b207ec1ed0dca1b44005868b0c8a1a3432780af08b611f42418481025e182c07e8daf1caa3994968814500fe364c28b80c509de30ac18b84028c17002c241812f0902116c05980af0dca1b4412880530d161a342088dab00fa090496881450156363c06286df1ada1fcc08686f101ee23e41578de281fb002c241812f090211f422d80af03da1b9436882510d161914346864f01fa09ac6d68e6900fa090496881451b22145c06284ef1856100e18a935681fb100c9d8800b090604bc22d80b3015e1b94368825100a61a2c34680fd25a2051401380c50352170c99d80650ede09043f28e031b0e357437984ef283503f620193b10016120c097845b015e1b9436882511b42090407e80650846109421385c31b5234b430b804b04de028a201c00b090604bc23e845b015e1b9436882510d161a343058de504d636b4734824500fa100a305c00b090604bc22d80af04a21a2c346860b25a2051401382010d6e0904479c2451ba91ade19f807f07821b94368805300ca02ac36f87f30eda1adc1ca460b8016120c097845b0dca1b446cf824500ca17246d941ed8dca1b44128800b0d161a340f68da71c72020c0a2801b016e002c9ca8d69021a4e0c9d0805308b611f424184811c6e38f44798e3483db1b94368825100161a2c346860b03da25666d78957810605140f8c01b016d07b637286d10c16002c0f681f11cde36ac0418e4a83e3002c0f88083259d07c634586e50da2182c9ed927d00c207b40f8824100fa002c02994cd025e373c05586db0fee1e444ab8e6b07b24fe24abc6e50da2002c9d0840724b107b637286d10c1607c4120807d0016014c345839108be0f049ed8df5025e02ac0f686db0fee1e44a3f848d1b6239a4211808308391b4600580c125ca36ba305c00b090604bc240847d08b602cc05781f1048201f437280530d161a3405586df0fe61bc430588f90da236bc72a92d1028a364c06284ef283635c247cc00b00a61a2c3468dab25a205146c78027018a35b408680f7054a2f92368c00b00a61a2c34681ed1b5a39a496881451b220314277941b1add182e0f8807d0482002c241812f08b6014c05586dd0ff21ac4240847d015e1b9447c86d11bce182c73248f980fa002c9d080530d161a346d58de31cae05140b1840b018a00340198d6c8da3002c241812f08fa116c057868b0d1a07b46d68e691bca100e96881451b220314157940283e31b94128800b0da2100c9d88dff1b4207c40418e4b001636849688d870106357408680332742014c23e8483090209ac701841111e7102c3b9c3c109de01a41ca8701a5da1b12372c477181d091e005868b0d1a369c6fb8083048d100e36882510016100c9ed8061072251ac9b78dff1b423754702807f08ba020c12283d9296a04bc9fc44038da2094400580af08fa120c2408403082209ac09782450c151b4605c80c12979182e03f845b0016014c05586df0fe61db40f68daf1caa1b9496893231b251046005868b0d1a36ac1238dfa8807002c345868d1b3e091c6ea426b80161a2c3468dad1bfa091e983814483db002c9d0840701f904be0ac815d1b2a4b446d840fd80fe0f0402986ae80cb014c03f93332675002e00580bf0182019407e94911c320204135825d08ee0cac96440fd865a019600580c101fa019472894391c85042e6ef8e430d16193432285e31c6a172c66b406580ca002c05f810b292237cc0408d531bb2002c05f93e48217002c05c80c101fa4ffca60877302164ec4a10410b801602e492280c1298203f49ff812f021607b49e6930483db1a2c32686450722) (ReplayFast.packedGroup 6 0x1efc37a80fe8117194432282d901fa0e4404584af055e1a946cd408b85e21a2c34688bb117e2efc5e184090a8a0ab42f7840b019637c4742947b02c615e4273924901fe1bcc3f286b90e4a00340f5802f0116080c7094421867201c4a0a86450c9a1a342f184211c6e377c71a8e430b9617bc305810a88431914038864d0bc60ce4a0a8651028a0b6434682f1084237946c88e6d269a0abc5e04421867201c4a0a86510c8a051416c82f10842191432685e30c1a361415483351bb9183634682af1b1e366c15693be895f1a946f844218c8a19342f1868d17862f042f78df11b32398a19cc071067237da201c0430143020405043398d4a381a038c6510c8a051416c800b0d221a3c12886e500e230b46d38dad19f2367c6c08daf00b60abc19c8481016e02042108402867300d43538db080e31b9412886510c8a051416c86910d161a3c19c84af00c20e44240861f0c1a52d42bc808109f20e9422a80711c6e39447208d3b1c76109c1ea890880e31a2c34682f1117e23d447f88e9080e0cd4038460d8dca0944328864505b21a44345868f016e020422a860d1c6e509c71c89251a751836345868d05e222fc47a88ff11d250b420382af1bc912be328864505b21a2c32780350a2e12bc3068e371bbe38d471e8d8d09de15145f586b385560cd4712460d8c9e191401a85170dca1a3417886b3285a18346f28e571cd20abc2778bbc8d671a2c3468bbf18560cd44f680f51b0a0a9c6c5460d8c9e191428b86910d1e1a34a1685451bd639741578bc3177a101c2768bbb1cf21154227804324a912be328864505b2002c345868d1a0233dc686923f197d0ce637282510ca2191416c800b0d221a2c3478d031bee37f46ea8d8700b60abc19c8481016e020446d88d30843115420388c68673361c34586450c9e00d46fd85171c0613bc2a28bea828b051419c9415095e017432886450841182e5628c3c895f002c345864d0c8a1a346808d0d1a2e349c17885ef186648fc98f85e3277e345219cc14500ba002c128833927b6187c05b931f0022182c2578cf88c17017420e83a500d912be005868b0d1a48fc6e08d0c8673017400586510c8a0ce42108cf88673120c0a2805d01fa1a4c31e86510c8a1a3425783391c7a37ac178833505a238ac08182a7018a27449de8d77053e03745a344af80ba002c32886451a2e108619a82d108234d54081433988b6051407e931b0a8a0ce43fc87150f76104420e84e70ae1107602e9355020910462a284812656116c02e800b1a0234540b1857109ce042415281a10b92349219cc5450902116c372805d0efa0c643538e391c6a0cfc206842725a634ea18cc00b0d4e34320a2c05d01fa4c6c0058d031bfa375402b81451c0e11a418c83391bfa381c2348dd500ae1a2c36f87f30eda37842088e028633002c6818dfd1c0e11a46ea805700ba03f418c8339815651242c283391bfd0c660058d031c0e11a46ea80571bee017436f87f30eda1aa418c833f11f20e5c1cd83b309ce01b4009810488234c7c2bc8dfb09ce0cfc47c839a80eb011c03a41458016340c02e8251028a4f6c30f80b70022008403683a5020905166fe86e51bfe11746ea80570016340c07e931b090612040a280ab067302f49698d32828b37f46fd833f1b42380c2a2845d0016340c98d86dd0ff21df420684251bf2011c03540fd81fa090411f8dde81fb23cc6fb40719bca0a9c714403589064f6a005c035001601c419c82b10d6501c600580870d161a3407e81450052108405a841080174b9401a80710d1a096419182bd00163692038c00b27420ce401a80fd0822095412e826b00e252342f7945a88234b449a7803481fb03f419cc32d00690ac602f847d04b651b2156c60d1b3509ae70a8df30bde388a123c083016d07b62528630806b4b9401a800b184903f6005938c80cb4f749fe8df2806b002c9d080530d161a3407e80351b4e4e547218083028a4e0c0148d69021a019403e82430bde38dc93e84211c6a116c238847b0da238e471e83c102b62362032c035048e092c6fb403581fa00d403293b1049a09ac0f680871c95019601a800b0d161a3403282ad010e49f42108dab00520512156c06501fa00d4972800b1b5607b4030948080cb03f49f980350016014c345868d082215e427380650802021c20e8421084600ac014833906864adc6d48db51b3e4d2401b83bb08da0e6c3b4876b0ee21fdc3fc87bf0ebe1ac438d836306c24e5c00593a10b2a014c98d8da102c64dac00681c3036a0ac415684af2685019601a868b082215e41c880fd0c8a193c03292d1090b160c289441181fa4b94305426b8d161a344ab41ed8016505201ac00b27421a2c05a803503da4ec41358c1b17fe17bc2088e5708e63992135c0b5016603f49d8826b0d161a340578145004e06a4326864507221762135c00b274236bc6da93f726fd07b601a826b03d9104693e93f71cb109ae05a80af00164e84345868d08ea528423d8daf1cca05142f78027040237fa0f6c0fd006a02d40f693f725d507b607e92e500cb002c9d08db51b3e1adc9bf403581fa002c032826b025e07b49d893d5006a4b449d893d5001604bc060845b2742014ca23807d01561b6c3fb86c5082217bc35486ce882303040298d9b1afe3a24019810d07b201a20f6c00b00ca09ac09780fd27e6))))) (q (q (q (ReplayFast.packedGroup 6 0x59497c44218016042c68a825b00be1a2c322868d0c9e069c160937919ee48fc69085172879102e0058d071a2e1a4c348868b0d1e1a341178cf10842081c2c28afd15f211542054409855a00d402f93b10016340c6fe8df30d261a44347937d00d608ac02180471aba34cc9a88df90673115c0a3842914910ab601a93b100be1a4c34782ad067201b6204806d049a017c23a433980161a9469342ad806a017c00582ad0912345a156c03500be0ab419c8489a5a609349d8805f0d261a3c204823108eb09c49878015002206a49d180b68813017c96f433985e20ce41788081001618f434586450d1a0cd43418e4b090648fc61b433980161b9468d86910d161a3c3468cf108aa109c4748c19247e120c72542ad8dca00d49d8800b0d221a3c6818dff055a011402192c3008e35746dc84551a6637e421381471c0a169c54d42ad80164ec49878d0284d705940ca42678d1a016447b887302fa371a097c3bf265d042e2408e6e80db4b4c118403580da00d46cf8da3001633e49be81b11b3903f6042923080db00d40368ddf1c1a002c686937d0362370a038c2570c3d01be02d804500dd01b601a806d1bca3854005810b1a2d01b601a807100da16140aa807b055a099c097826b00b64b4c9be805b010a1a4c347868d01f909ae042800b0d1a340402b86bb040607fc0b3936284cf51cc34982ad0d1e1614316868d04d60c649be822b04ce37546db82f1040a2bfa133c58506324df402d815500f64b4c02b935104ce06c46e5431980161a3468182f10bde310a135c68f0b0a18b4346826b2766310a156c00b1a4e0ab4711406d806a002c0368d171bca3854085d37d03623722036c03500e201b419c810b010a1a4c347868d063202c40a2937d01fb08cc07e81fe828b002c0a24339825e002c69382ada6fa0ce2097c08500161a34683937d025e0054021939f03fd04be00592571a0d01b6038806d02174bf4156406d806a01b4038810b289101b60058d071be601b409743399be206c46e94319810a1a4c347868d25e207f20f5c2f100f61c8435281eb040e353a038c03500e2021412b868d0402007400a831900d61a3412b80850402059c00593631a010c66005806b1a0d01c601a947302aa01ec00580711a2e37946fe805702c60bc497e80ab9bfa38540058d170d261a44345868f0d1a08bc6a0820701762be40f587210ff21b74055856d1cd21614732845508be2bdc72b848908562bd41f28e4880e300d40388585067201b408592fd0b0a002c18c8d2082170bc401a947302aa01ec349868b0d1e1a3411784210216081c05d8af910e62bf42a284091bd602ac0b186e28843002c345868d247e1cc4678406d85e21a2c2c2800b0d261a3c346864f1a0e387402d854511ea4df41158dbd15f2082469b8043014601b491c92630e8a35847088e1b099a308a19cc58528e605540058d031be63754701805708ce151497e800b1a06016c2c28e0300f634cc05d80ab0dc21f943de858d0ae2380427384eb09d2361c6fd8105005248d2099c6e1015501c601a80710266375417892fd1bb237546f386930d221a3c346822f08aa34c4213820715ed04ce01a8071025e4bf4241868b0af2139c2c1856900ae51cc34986910d1e1a34117845506720bc40998e191a86081c57e8af90817101c57b413380ae055403d845d081634dc6a280c30156492436f8d2b0fe604cc9a2440b88ba0bc402b805b02aa01ec34680bd084e02ac57b86db040e08243fb8dbd0f22011424583b300d90ce6241868b0af2139ca39815500f637cc6998dff1c0202ec22e80ab28e21b7c6fd87f302670cfc1de93c6825f4bf434986910d161a3c346822f08aa04bc178810b0266386473882070a8a2be2085c6930d1e08bc345868d1a6e35242a2810b15f104ce345868d084e2bdc60c82070a8a3872097c6930d1e08bc3458df31a66380c6ff8545084e2c54085d37d26a101c6a39815500f6002c6808d1b1a06341c02b80c308ba0bc40b180ab0dba1fe439081eb0406081c1028cf119fa00ee040886c806b00d4005812f19f100d601a800b025e343201ac07b006a1a3403880850496080400e81fd040621d49d7815502165184097800b0076345a097c13300e100ee0058d2708d2340402b803a821701ec0aa8035266a4cac3468071010a092c100801d03fa080c43a93af0672102c085812e881711d405b4339806a1a3403880850496080408582ad8016349c0a2c6a91a4100d63468071010a092c100800b006a042c67c403580e20514240868d010a092c100800b006a042c68641458d1a02141259410806b01ec01a86e500e20214125868d03fa080c43a93af03c24caca4a812f02671a34042824b02160802097c00b0076345a085c01d01fb0054035403b8016340468d8cfd19e2091401d8427017a022e9dd809a80e31934322868d00e200d4a0a815502a61c5c71b8ddf1bee390c6c6931f0bde178c71a810b0b9604cc61e40358116369c0ac812f006a3602045c15502a61c5c6c68035a63e00d2038c0fd26361944322814505b201c4a0a83390842022c71b8ddf1c8636342f786b30196058c02b83910d162fe4a13847f0af2139c07f86f30fca1c649f581a08117194432282d901fa1a2c34682f1011637946c88e6d00ae058c06582af17861aa43048e69034211fc2bc871b09ce) (q (ReplayFast.packedGroup 6 0x12c0504c1d9a7a52e41a19250983730740a98c1a983b307484c815b221130760ac815502ba426a60dc15702aa435260cc0c1017202fc7f14c0f80aa13bc3e4927301fd2ffe330865d032d189601b83bb072e1c04034461984a2189423b861897f303349d64be5819a04fa2a6c54d0e2d2f0e069827d027d2f060ac82af01ed2efe25f855d0ae6154a5dec193032a09fc14f4bbb868214244634b47817a00f4215809a966b04fc97080d50aa5175613880b5094d0fce1f980728ba7174c2ea8658962b0d341a5865895ff01f412092e895fb15942274af9868a0e1a57bc3330d412bd623983aa958b0f9c1d74ab98f5e1ecc2a349f384f60a724f6c47f0215256601093ac92af0cbc350492580620f34215806911f34eac04c47238022495a0a2c723264e0512121c24326611d1629784b70e8923de19d839491e7139c08242cd820a00a41d442c7859a0b1c32c48d984ba4972463c47f075122ee13b82f290eb10ac04c48738ace137a436c4ab0fcd1ffe23983a88ff70d041c347f980560e223fbd26b03291fd632d86a08dcf03e437686e68fe7133407347f18682042a3f7c5670d411fae93581988fd312041a083aa8fcf1ad439947e586760e5a116c473021508a6116869d045112be2508630844b0124112809e868f0d041c54345868e0d1432c4227844e12ba3efc1570ef51f6614782b3096b1cfc39942d7820a19ec16842cf859e192c16b408b80f2022a259c4b30969143e28785108faf01f49d347d3818239f23e8c07f15711f3e12292488f93119c99147c78cb649923e0c68d24fd1efe03c94988017002c91f47bd87ae49d23dbc65b249d01a60298068826b01ec09a409b80f2026a09bc07b026d04ee03d813a872f01641cb409780f2025a207c07f081d0e5602c8394873701641cd439980b20e6209cc07b0271068602b81a081ff015407f40f980aa03e207dc05501f503de02a80f6881b01fc206409980f20262209c07f082507be03e81ee855b196c15647af8fea1fba3d6c7f50fa11d0e3fa87428df31fd437c47a18fea1f1a385c7fb0e1500363f9800c8dd71fcc375477b8fee50023aec7f70ef51d463ae87508e7b1d7439e472f8eba1cba389c75d0e251bf63ae86fc8f2f1f043db478d8f821e823c5c7c10f191de63e087788e231f0438847858fd21f7a3bec7e90fa51dde3f4878a8ee71fa43bb476d8fd21f2235ac7ff0d691da63ff87d88ecf1ffc3e7475b8eb61eba3b0c75b0f2d1d663ad87668eaf1efc3f347558f7e1f5a3a9c7e50f791cc63f287ac8d631fe4358472d8ff21d8231cc7f10c711ad63f58638801b1ad400646b18d620032392c05f17c91c8633892aa8e37021494846ad810a1ab238cc08525151a1e32d86868833021c20c40a38102028a2ddc65d0b750a8633082a0834f017c0d3441b810e106a20fc087083d06be02f81ae8357017c0d541a980be06a20d6c05f03590806042820083f302140fc41fb810a07ea0fec08503f907fe04281fe85ff1a3417f44df8cbe137a2aac68b0aa9155e34585568ab31a2c2ac45538d16154a1d5c0610755042602e810880e7016c03940a581020292083c05d020d041602e81048b7319742dc45c18cba17022dec65d0b7916fe32e85be89cb197c27244e18cbe138226ec65f09b9138e32f84e2853f198414f42a38cc20a8a14ec66105391a1632d8684860b1a3418243018d1a0c0217ec68d05f91c5e04192248283020c0a0413f810604fa2adc68b0ab50eb603083ac875f01841d743a980c20ea238ac401020500d604280348dff002c9af46f58ce21b0a379c66124dd1bc61a492688dcb011c92a46e380be487a370c00b1a4d1b7e0058d1e8dbb002c68d46db8016345a368c00b1a291b3e0058d108d77002c68546b98016341a35bc00b1a051ace0058d008d07002c67e4681801633da31ec00b19e918360058cf08c17002c67c456d8016343229bc00b1a4912be11286a0891309749ba44759d72051c75044218e7210463f4872c8817112492044098c060ec6187822a867306542ff86a08633180c11542ad8a6e19cc340406b80860174035426780ba10420f5c603089d05160aa8057055e4ea204fc081013d042e03083b082070cb401740ab8eb61e12036c7f70dfd00d63469396805f4b9401a93b1015636b4a0a810b1b560164232806d1b46369c3498337001633e49d88da104824c6c02f937d00d63674009802f0086011c10281031a5a36a46c080bb08520564045406d815600d4005806d19f102ae0558035028a38340058d0d276237dc71b805f0d261a44347937d00d6370c1158043008e08146b48d3b067238ca0a2c00b1a1a01b69d8805f0d261a3c03640ab828a102401a93b1055a01940aa805f0d2618f4328833726fa01cc035801500860a840558267054a4f8c3a987f90d4a388c6e9816103d5099e02f863d0c9a191417681ab0d020fac2ec410380be0b0408140ab828a00d402f82ad0d260cdc03592c30086005403983b30d1e4ec49be822b08120bc403281552636096c08581a9034e099c2e182a505824de49f187550eb21d5c3f987bf0fca1db43828725282e0c646e4816101550c660aa940708ce15141cb9436828b102417882ad006a4ec40a280350d260cdc2108015081505160058d170d1e349c0a285850c5a0c62205d3b108160204349868f0842) (ReplayFast.packedGroup 6 0xc8c2bc88cd126e07942b5894e926f021404190fb21ce0a9c87e482f82420c5471481e511a2021c041895b129e226c2ae85570ab224dc2b484a91c4a20ba714c8a712b202b404283231c29386606f8e269c2b455485e82ab23390aa64228121111621ac1548e13907e2612154c92d012a0aa40f2897e855325640568081010a3f5c7d482a906463f62700c30d053937f60be85b09b17362c7da84251f61362e213842921b5251e33886fa91a70cfc97348cda206426c15590f6914f02b4438c023034d21164728121114e234442288cd10e1234629a8dfc919b04c42a180af010a020c46885790ad643fc0f288da914f0484043808311a615742ab85590c92160c342483f8aca20fa31cc63911471e3426748a18bf21a82090c1211c0120fe2fd883e912b14e426e48918b56223e3b6873890bf0c3c040808504de384a42dc27501ba0a4242bc275052121462b1852d1a5920fe043808109461152413c17d104b16542d54821815a021c191802e902b1654408c1e50be5202e2038546824302b401181a705d6256409088211016212c408881501ba223a408c89b00220bac92b883f1022205c4138131104a215c29d885090af004492b8083212e3b140e1909c90a3004492b82db015e0094041885110ae43d427687c721dd215e15781b5262d21460418ee3055e0cac775484b8a62230a41fc89b0106037444888a3026220fc07a8111021a22842988ef4907f020c84b8ec5033e019c45387211129202e00880ad0046069c92b8845101620fc29d88c310ae03d42b18afb109634c4390885b032e217c0bf819f213d208609082eb05b62564042808310422114423880b107e09e414887330e7e14ec4288857118719cc361485184f238a2410c12111360bac0568023034e0b6c4ac882110a238ac40b489b810e020c2af8e1890a320840908011015a008c0d3925712b2214429d85631a5a23c407a900f1d5206ec19a901290a320840908d8d128d208609082eb05b622fc40a888f04ee0a4439d86890e2220840a581270262019c4698d8b1185208628c8d4f029604c4469412185d60b6c4108121117e223c466827705221cec388878d108a20540438083029604c4469855d177e156446884a91c292086428889b1022038c410489b81be037444d4851901620fc07088509c5319bc07a8e370569048600882eb015a008c0d3925705b625647148817112209d4148873b0d120cd4195812100ce239c29f8e33201e06ec8094e339c660454157904a8243048475982af1d59251e4ac82db05d602b401181a71c56372c4a34e339d660454837494784f202140418e3505221ccc7198e3701ea0abc4a38131204d38de80882f1201538d604188a3114204c407a900a9c6709e439f874705ea04c44a38e318cde2202715c27901062044413829102621ccc80590270e8e0abc17a4e29802202b401181a724ae0c8c18a90451d6606ec19a90589c4f12ac70ac51d09a138064838e1510d604c44b1855d120e3854435813112c6239404380831c02155c2ac89550ad212a425c8943106e389633780f50a3a037c27987fd09a1388e2ca81e5080e17da70ec2911c371cf43d14e198972156270ac0850106385470c897f03ca0cac87e4e19862a239270ac88b061e02040428335045e17f44c24e138bfa08ba708c7850e9938363b685a89c1705f46cf4e07815a09c2701d06f028e3fda695c6611a5538060438083097e15626ffc4b5056937f633986849bf7094c0b681a89bf30594392819106664a626fbc24d1be537d602580a282e705cc0ba86589be705940d4441388ca0cfc1cd8e4f082537c620d94b90ac2364a6f7d0f1085243b26f5c1d51bb245c26f4c2170145379e17d813e8877159421d86a09bcb12041d74de3849607ea6f0c24b042a059c0fc4ddf866a0cac8d94dd99bb23cfc0df91609bb3074c0dc81d11e41375624c858e9b8f01746e34dd38b2a16ba6e7c427084a3e626e5c6730a6a1b0a6e3c0610a29370e018842701311b5e10380970dae4e926e0c153019604d23f9c0410fe536f60428255016d1ba61e884cd00d21ba40734db780aa50926d7c04d005936ae2d08da98cf219626d3c47f075d362623c8d88987b30f40a74da58a5a14cc1c34da386360a0c17e4da1a2da0aa485a4d9f8b2616aa6cdc7670f8536662b186a09b2b19d437d4d93897e15526c8c6530b71363e2ba841a9b1b14ec6a74d8b8a7e353a6c4c3490755361e2d48d858f421f726c0c07900fa05f410841498e2205226bfc2950c6a16ba6b8c5f90c6135be2cf81850b750e3e68b8430870b0e1400b838e9adb012c21e8d6986860e1a6b0c6c30c8e16ea6aec73d051d354e23884a6885f1ddc2174d4f8abe12e426f4d4d84fa49e26a4c4b909c535161be84e29a8719ec28b4d418cf60b4a69bc3771a6712dc2704d3186ee1392696c4b709bd34ae18686a09a4f0c3414f4d258ed21ca2690c37d0b7d347e94793909a37121c28c858e9a2f1da43c34d1586ee4a22688c59f005934363d9879d09a1342e39687929a0f167c2ce802c9a0712e42a94d0186161a8267ec71119f3038c0a74cf78e8e1c2267ac26f0c5933c613b82f699af059c0fd4cbf80fe01f4637c5950bed152e256854a987f095417d8322987b1ddc3874c33810202da618c013032130ae2b08558984b0d041f183a89847))) (q (ReplayFast.packedGroup 6 0x20741d9806100b6007c007881b070e0d647b152c98d86192426f52c380b6018402e8ed50b0a16347bb84eb1ee94a462dc865309c54a2e030805b25224a2c7b15291a3a63db41da8f86a5173dcc1e58f78a513018402f86770bbd474e1df91d2a47348e48fa52278bf223b2269c79b09a53f669138fd925124a2c1e3858d21154a2e02d858d1d754a26913805b07820efc76046bd8d7a123a913c06100b64a24913907ca51316347ec527f8f4649d639e8296a4e73ac483183c120c949be1e183cf1ec5487e059801f29a20cac01750f786621a827ecc06100b63f6475b921f1d793f667ec83c7078a423a7ecd0f70ad2371c030805d203641fc2758fd8a4b3018402d926324b125462778950a41b48348fb83db23f148361e8920ca4d30eec1e383c52401499644785b0a4c70f141e383c1242d497605984432222129a92cd27b1f12018402d927b077a3e1a92ac565070d494e7bc83b71ed9493e9188f74a493007c007865f0cba0e2a922c03d040e022a91fd4750d6d3df638a86da9d473df42148ea2a4730f648fc5235803e003c1c585ff070d48c67b483b91f1148361e9920c9cf319ec73c5225a44a0f5c1ec920ca44b481c1ed920aa1ef43dc030922520fa018402d92279d6e0f648415225a1ee016c0308eb72102420c1ed858120fd43de87b83c1078e0f14847908b0b02424a87bc05b1d7e016c87b921f87863b0287bc05b1d7a160487b8ebaa3ab1ce438f81dca3a70ee47b351c98b3616ea7dac6530c8e144a2f0cfb51e4117762f086470bb946ce2b38d2ca307180c93b5155a2aa0f6c8bbc3c523ad45568e983c723c9351625b85671a89444600f800f0bf617e41c44e4f9c9e1032884c0b3003e43f2881c33f081943fe0c085b0a1fb17ec20d50fb80c2016c7a383bf1ea143de030805b1d820efc75b50f580c2017402d8edf077e3b52876c06100b617a41c98f78a1b717e42dc50d78b2616a2866c5611a5503c603080f1078241ce1e6907281e3018402d8eb7076a3ad2077c0f101de4b9a85ec67505d21bea85cc3c1077e3e2a84fc3c123a9427630086a09cdf19d41738e6ea13713b484f46258676189282ed111038e4572805c673201541660d881b51e7941160dd811b205940d676681111d5d407602f805d00b6407476490278236403a80ec05f00b604540888eaca02309d40bf85931b3e19b496e500b80c2017425b85129fef24d40cf88c89fc7186c2f04fd9822a208a4a5c6750d09233e4a5819f119d3f5e08c810d218d3ed60d88f3e9f631cd41484ef5878e438275cc06100be0f1c0e191829d1306f477f483b86121a82403c83b100d3a1607093910e761e347134e7fa0ba3abc0e190409cfb386c9c84e7985060b62415c82b10320e4c4114e7784de065273ac1bb036a448a738ce7105c20b744074e7190260b8c4464e6f80be017413d82d49cdb18042e04e6980c2017c733c59b0bbd399692b8015034d398e365876f07820e5400280689cc30c2c17f4e5d86760edc1ca4e5b8086492a72cd26d07551c1624083aa8daf0d0c20c41358192051c09b400382e2069a000c2f1040e000c09a8001000e1b5a001c7050e061c9c36a87d70006025a72bc54502751b5e11b86d681ff054c06580fe9cab0cac19882fc9ca30d4432c4e49847e0682723c5330b1e371c9134e4388fa0d4420d4e41825210042ab4e3d8f0a17c271dc7850f6938e63b487329c6f041416c4da3860e368a71ac4010be138ae7158e35132e03845524e3581ba038c50f4e2b938e299406f8b88900f201c40e80e3101d20ee715883b01c22132715c0df01ba225a714d035207213b48064e1580ba041401080b69ad316542cb8c948f6315243d8814c9abb025440649798d1a0c1c3504967896e253e33d8658845b0fec11683fe92770d7426b879f0f461db439e85af0c6a0a4a49bc35d125316542d44901897e154c6c4851691e316346a748ed8b3616e246fc78b0f9523362dd85b9009a35a245fc67b0a1922ce2ca8d870be1221614082a090f71da42f8486186d60dec016480d82a23ba426a41db82420aa4406886103b621ea441cf1122ca0eec8b341db90be0c3c46f8973033e076c42f896712e60c3c040808512f2165c44187c31b3e16a40bc817f046222cc301829d1252192c1af835b0d0a24ec29e891c910725cc4bc85970cda067c3b386090b9d076e04080850c0220bc1178231116609840bc82dd03b64e1a43ed15322d217bc8b9487b855221e642f898490c32184154885f024225cc2f489850f6e2472430c2a910be2184338898490c30aa442f8121108f1bec4c248458b2a16ac41ccd5d0f9920be04080850c02062c118480d8552217c48042a9855220344834817a3423fcc10391ae901b0aa445f812112b2021c04188d1108e23c4406853b11da205c25580df01ea3894805901d0ad215142c4855711e9203609088d111e2229c45f8959015e02b4342867111f6187c19188ff0c12203407a8816901b435c86682a721710aa60908959108a0aa446888a7105e21ec406868510c22212406c839010e020c29d8879101a12ac06f80f51c4a402c80e85690a8a16242ab887c90c3256405780ad0ce2220c30f83230c120c5486b91c9055645da417c121114e25640568085105e21840f28323062a3852417c121114e23444ac80af015a020c41785430262) (q (ReplayFast.packedGroup 6 0x5b41298200a5df004c09f4de783e602da0f8c25503e2379a934c2570c35000611d80009bd7018c6f54aff82aa2bfa074c04101d1398e0608e62981f056c607471b8caa1c6a753c4871d4d39d60df8e749ccb093473251d3878e474a906d2692419395e0ab8e5692cf197c4b34875817a21d2975c24f016d38962558e24895f17ec2574925817a24923ebc2410fad1f4623287d08f9301643e448958ac6225287ac16f21e9254622e89508f7f02e43df52e98162017400f868b016652e402f934f005d46e613e91b8a01714c4805482f862220ba410c68d10414b7e2fe85fb01494b6696780a2a5af012405152cba59607ea969cd3d083612e4968c34309c54b3e00a8017259b07ec05a841aa597095c125862ea587155432b9278a53f01ec03e8cf0a5171a6c92c52898906095c05b527b88fe13e4612526384ea0b7c0a680dd253d49760c08210a4b314e42c7525582ca069a924c28305a148e60708e26a4631a6c26e86490d09489629784dca43f137432486c2a3730c2417e4e0b8bce382a8aac24d0359441e2f3817d0e3b07746cf87c50e3903a626680e8a1f7009c00981968e370bfc182830b0e3543d615c81aaa1db05940d5505d8caa177a7ecc65705a93f5e13e830905fd39260b18e489eaf47748f485ef23413bd61af8dd29c07380c8834eef8ac6137a08ec11d1d513ae633d867907593a9e1e086e69d3f19e42cd85d89cf339e493d47bd9cf23e1c3de8f889cf3498c9124e69996e0d7c64f4e4582ce06526efc55d097215526e3c5a30059342e1a087fe92a30cf4212840c926b0c8c491c30724f11ab60b686ac853741740dd829a90bb2174522817f149d21760bd817d14c9185e2ae81408c2b185405a861690a709340d4482b8096027a411cebd02264082079c3c9085602f422f833b01e6491c72e44cf8f2a122a079c3c9085600f405e851d06c2342c245405180ba03cc02884cf10460f141e390e29047017402d8edb07863b7a267c58d00ba016c02884cf21ea3b62267c0f300a201741e08ef480a303cc26783bb07820f1c02891ff0b1a208a40dc56709c5133e411858d00a24a2a122c4ad099d0146028882310a603cc7ec8245021a0ecc40d805b1056444492e88510b0625447c2482b87664924086881b09b6487c87b481b803e003c1c5881b0b3639a4944867f0a81206e02f805b103620ac2e4858d1e3520ae49a80df10b9206e02d858d1f0d091641188350a76214c41188350cfe0ecc079801f001e0e2c734853510550146028882310a60ecc07983bf0782492402d8ea7243e206a028c0f310463f6406388530072371c6ef88510b0601441df83c100b63e0485c842709de248a028c583017a022403c83bf08be0f0424380b100be016c028801d24b6180c0fd8f211f023cd485c833f047e09140ad93b89bbf214c1d992490166007c20d801f016653446ef4dc78766492400f80b30112371ca68800f070e377e198843a9b8f0ecc91a801f001e0e1c243925a9a3b153c0a049458b0e1a82498c1910b7d23be1dd91fe8993132432c482381e6496407988ef1fb204342c28dc7104613bc07983c7078a486a477c0f324b23f64477811101e613b4030805d1046161428a48ef80b603cc91880f30766214c92c805b1a3a1b7c92e81a121ed214e7ec805b10a623bc498810d02223d32498c8ef01e6017402d8ecf078a4322477cfd910a6016c079805d11de3b3c1e0858d1fad23be02d88531fb204342c6893090a7016c42988ef126343ec7a548ef90a603cc02d858d0b0a3d346e38f4f09d2208a429c0f3078e0f0403091550b1a4782401c15b09de03e2079c85301e6018440191d707b216348e8485381e601848aa880381e6018419a880310a646e41ed91ba90a7200c079806100be214c1ed88eb8376461a429c06100be06ec8c2484d886a48dc40ecd4f070d200e079858d1005206e007809f01421624226927690070cd4030805f100620168c381bb2375200e1ec8eb88dcf48e41e683d324151ac61e98e44888f158422a429b836a449a11cc00f003a0a6c0c840f380c2016c7ec8f4701e608e2122c07d02c61ac211cc06100b609147ba805d1daa031c02f806100b63c5c02e8ed50036160c7bb8335065616340ad8f3b1eae3dcc11c80c3055e11843e793571dde200c4028e79027d091602d80610766007c0078245099613347b183870aca48d402d80611a261b4487b424580b6018400d881b048a0504777424580b6018402e8ed50222206c1228e9f0a32344c368800f0142027c30186e7088e20744a281311a0223ba40ec603236624c40988d0111d5111e030805b088e112c7b983c91ec51b9e42991b31099091602d806100ba3b54063881d1dde054c3738244903b006c0a0481b8a32018402e8d4f125e15cc28a40f380b601849618f7301e61ef47ba42458072051c07341a1803e003c2b1925481e7016c03092c31ee6017476a8f471a261b441d9801f001e206c07a80f30b12160c7bb83310d420684301860107124a2a0d0c46100be018402d8f17103a068411c82451bbd0686965805f00c2016c78b80b100a200749989369034243b2965c0b100c2016c00e807d21db07ec796481d80c2016c06183351e7506860b1823f21da068240dc05b00c24b0c7a388350a760cc402d80611a261b441d9881b0aca4a2c91a86a09037) (ReplayFast.packedGroup 6 0x4ebc9b480950aba4b0c3508129276617c43518d4725ae37329d9c7e30e2605329b4d36919154ebe9b48b26a6674da465a52d9890e09843174d85a6664b646c28acca68f146437a52d983e24e5c0f8933325b21a3420093a7060e4ebc9d9859503020d7c77a87c30f961da43c585f1268e10b29d9d36915854ebe9b48a9ea7531a8c2f853a78d1a4ea452b533383e24e5c0f89333274a1a3420093a72756025418393af26d233929d7c35f0aba4e729d5c68d16864ea61839368a74f36146504e51869e39429d2cd8517694cce0f8939726654e3616e92f6a6ff4e4c5a053338aba05d49c693a50802038c346808726fe0254999830712f21fd4321896905fa0c74196930f016d4dfe0ba8d010d1a10049d385950302368c18389790fea18ec31f8bdd04ea0a5439c8785272617c49bf8c9ea74f1a349d08c9aa603129498053a58aba07c40ba938d01c61a346d183070fea2bcc961827502520b7414893a38e761c440a553a1860e1fd29cfc65b12f14e7607184310f121e3c3ce871309aa33e425481290aa94cce0c0835f266533f60948cfd0e754e360f8938d272f24c420d939588e211f431449318056005c49853938b2e18242f8538d8aba4e32994c6070c124ca456f538d83e21a3420083070fea2eac5c18ae3270b0d7c04a84310f121e840be8ef4a7070254218537f8c0e17629b7c60726db12943144d298c821a820bacd2902ea1a34936c30726d22ab20bacd2903e249b40ba936d26de4de66c28cb8a6df0784346840126de31bc3f1872f060e4da45938c8b26e7060404a8210a6df361465a536d9a524d9e5c88d858cb615744bc4d2983e249b40ba81e10d1a10041838d291b0a4da45664d85860e1a3496c93691b094cae42e8ef49b0b2a7c5618d8514ad4b66183868d26d229b2694c30703e249b40ba92d903c21a349b380e326561574183868d0fea25e45a18d2919414dae39e8294a657038c200855d03c225e49b5864118de15543f1812926554dae183868d0fea25e459f8c9b1a5302546945367a6ce4da45da536788024d9c9b4c55d0fe94d9e5718bab259a2e0a9aac30705060c6c17f53238252052a966c09506be0e3c6374d858b2a0d7c63781811b0a16ba936c02700524b320bad2cf02ea00ac498c351068624c20bac41b02ea49b20f8c30b03e24c8c9aa5365856612d442b53638f961f3439e878d26934d2414a536188e2163a9aac26f26a708ac117934f809202829a4c63709a94d1e30384870c514cde3c684d6a6673bd446f8430a64707cc0f893229a37135c68d842ca6571c4c0a55323810e09bc987947708354c3e238930ea627131c09e8554a5a305fc6cf52b386be4a126dac6770bb136c634682831b5534061a48479083533761fa804707f9336623e861e83e307c466e81f10ac2310c32e8cd899bb0c2c346826f045608bc988843f044e52e4321802902820c0a66cc561082a0c2c346808724ee09bc321822b045e0bf404e831d016e00740cb4cd382ea0802638c567086a11c426e84bb097252e2621c68d1a0130e62b58546984f1e846e94b63a97211c422c4acb810e4b440164ab5861e1fd20f8c1f126264d3c9709333156a159465d8aab184e32b4098830f0fea36c43518db4956b4ccc98981e108022ad45db8acf188e4d4c6704ab5a6264d3c999865b268e1934978927d0c8a178c187922d26b6159498192e103c210045b18acb156a379c92593550c161acc36885cb266d2ad662184ad18724d8463787e30fc21c4c3cb854718e215ac55a4c71895a038c26a835d25523052621ccd319b24cac6384acb98862b2c66e813118592d8e5b18a6b17422ecc99192b2a6674d24989c68d06164ccc98985650fea32ea999c30b0d1a078498984010aca1fd49a38bb719da19745678ce119ce038c256936109aa13441ae8519266632129b0c79f0f321e1494985f50d46151a9afc017032d4d7600f80b3297132ce2b287f4987332cc560935318714d6e29a93598ce614329aac65d268e19343708de724954d4e098854b0e9e33c29a4d34f0c5618a4125847126914d463c687caa69f11f412b9348a69b0d441a185b882eb05d40b385baa693080401594b8a68f159493b53458ca6191c286534386ea23b299ec0cd02814cee31b84d0a66b11f430d5333893e163a997c59b26514cae2f28e78a65319c42ec53278c1231f2992c56b1c492bee07a8afaa64718245d75321805a0a2c985c4c30cb139e62ca930b126d1ef673c87bca4ff49fc26a531f94da037c4e746af81861aba98ec4a318394c6e31d86a0a62707cc043826f28f24c4624b930f88fa18b2947ccf1251e4e1a985cd850bed4c1e1c985cca60b0d7494341f183e215842aa85610d16190493b5303893e4c0629f858ea5df1cf442b4de7870235f60c685be842f12841ba83f883e3158420a868b010e085c6f392ef03e249a493b865b1afa4be656780e3197535f66ba8d670d5235f26f3c68b0ac20c2c350863b0cb6154420a80871bce0174030851725f2260297fc7af0fb94be6251826f0b1e12bc2a052ef894604fc013801b0402520445ac2570c59085e2b0868b24ee4be445a865d0cb64bbc20b8217176e128c13784af0716116210bc5610d1649dc20a865b042e10e461982570c5a2eda97cc561082a1a2c043830b0d42379c45ac65b11694bde93f84d6a5e3)))) (q (q (ReplayFast.packedGroup 6 0x2ed448583851396037c7cc435782ea17ec2fc8401071e1e2443683570b2a06041af8ef514921f0c3e587cd0ed21e2c3c6873d0be210b43038487269203849c986a30d4a267c485838513324ad48f5435790da0e3c0ba85fd0bf20d5c5618b39121629dc547827506b2265c715852105be17b670e84d686af21b41c7878902ea17f42fd8d0125be1a6c20080e3012a4e741ab8359149e2ce453885c31f363e847d1846b072e17b43aa877094e305ec2fc890b18ea2b7c5e64a4f81c617e434d8c7b094a163c299815114763324386879d247121b63c4838f02ea17f42fd8d010bf221b454d859503022a7c4858b39151229c41ae82750cd2374c3e186b5095212ac9ad8a9890db0e3c3c481750bfa17ec2fc91090d361a5420080e3149e16540c08a4906ba2b744368671279a064c39c8785275240ea436d31318a624cc2528bdd0b1e09d43348533052a21b46484add8bf617f456e8b3912162f1c6278adf84ea49b49c94add8bf61a6c64f8c53272612943ee858f0e6e1e7428c8cfc949f038c680840119362ce45eb82750cd2293c56e86f50ce2146437d84d105b64bbc3d14add9ad24bfc64a4a4f895212ac9ad8c8c9493038c9b18dd28f1305d42fe85fb0bf2293c524835f0f12295c48583851b62291a42cd3370f951e265278a4906be16540ba85fd0bf60e3c42c869b2626442434a840101c624cc56e8d110f121f7421685f1090e181c35186a5256a41c256ec0e30bfa1a6c57982dd10ae1ce439d87771a3529463518e3c9493293c0ba85fd0bf60e3c2fc8a4901c62c7c485838516060d742f5907a949f05d42fe85fb071e216434d93130bf2442434a8b17149e038c59f89330dea242c29a8aed070a2c245948107135e0d6407a901890b317ec68085f90bfa100442c8adf16fe2b745284b7f86be1a6c20080e316fe1f2c3c58d1b8f1a346a688c7370f3a135c26a85190c6e493416d829096ff05fc77a4b398506368c18d867505d21ab41684adf8bf617f458c93930fba1e8458f890b276e2c0a42cc5fb0bf217f458b8a4f1672038c9c987dd0f3a2cfc4858b0906b24a1c26b84d5165214642549358871f05d42fe85fb0bf24b7c42c838f15be2dfc1af8d110bf617e42fe8a6d12160e1452d8db1832621742f591409a2310040ba85fd25be17e42fd8859071e2b7c9c28b7f8bf617e42fe8a5d1706064c0be89bf01be40f42f5890b16cd2b7e1528b7d14ca02540c98e2b1f223e8c0e781c9036e3a2c7ca8e651f252b769c987dd0f424caa1c7c85902ea17ec2fc8401071e2b745a58b53270a296256ec1750bfa17ec34d931322121a54499c6790d1a021c9aa8da30aa24b3c0b98db100590e3e42c81750bf617e4200893316962d4c5aa8a5906be0e3c9c9485982ea17f42fd8d010bf2100456e8ad710b229142ca835f054a2b7c57186f50a32268406f84d70f3e1ddc3c2842d0be2121c30393290c5e17742d1872495bf17f42fc8add0b2a4c5456f85f10fba1e842d485e515aa242c571493382ea17f420082831266368c18d81e10d5a17d43f0878b16fe344433a82e905a13446688835f08624b3604a8a6c9a2317ec5c14b7f8bf617e45be8a65012a10c41ac8bab12162dba499c5fb0bf2368c0f0860916fe2e949668a66871f02541c7490b8d364c0242cc5fb0bf217f434a868d08022b7456b8ad106be0a0c42c8679121611f4721841b069e1962485c5fb1a0217f42ee86ad1b4521662fe85f915ba165498a8adf0be21f743d085e70b5105d60ba8561263e216245ac5970c124c1a44bc5c10b760e04688487780a2242a42cc85902ea158420a81f1273e021c44b88771266060465c84a3010e10042ca88b50f861da42f886070c5a24fc94d4933894624cc9e24877894621dc9e248978946225c9e253a184ea0a3a9cbc88f052d4cce9da8630a5ff4bfc9c95323a79218c242cc1750ac2216498fc65d12f1221e25f88be90b305d42b0841503e21a34043888710b24e9c98f818126464e845665323894610042ca88b50f861da499985f0a63f1a349d08a6c92f703844c64859894621649e248b58b2a374c1aa84590c5218c4044860704c217c46928212910f05d42b0841503e2021c98f80e3110e4ecc9d58181116a4e7c2b08c0712f209d43209323052922d62b0939f12f622d299dc6ad249133f699d8294910f07c40ba931f01c6158420a80872766221c0c084a30b1e14649cb84d709a20d54254863708b2155414a808919f9221e9cf84a3110e4f1618393c512f14f366e68296a72f1e7c3d1876d0e264e5c6e953b38ac21054043939f27654f1e70e9238a76725a49e353238e7615543889322a74b1e8c37e8126a72f05441aa808908b14c7e9d28401272e16549d985f10fc61c4c2b0868d060e25e43fa86410aaa04a498f814aa78f0c1c4bc84a3278b190c05b929b063a18b412b82fca77f128c2c753978ac24e5a9dec0f502471e8c37e8122a76f179449b450d8cee0e9428648b59b46128ca4088b5016d4ece30392b0a75f07846d153978d1a0c1c3fa8baaa6f312843144839907216ba9b4c43111be16ba9b3c35f012a4e72999c6070c5149b63ee87370529361629f86c29a8f10c446f892882eb1a346c2926d1b0a4de40f893971b0a05d40f8868d08024d9c18393330b2a4ebc0c08d46a5871cdc1478dcd85b61bea6a3c68d060e) (q (ReplayFast.packedGroup 6 0xa3a9cec3a70bb1371e33b86590b42371a9cbc93300590db61b684e2a72b01341c493858056065253bc7a10e6e0a3c31a8a76a6ff14bc696536784ea19a43d7535d874a0fd29adc5fb08b121661af88591de94d66147934d9c3613529a4cf930e651f9e3f38294a5bb4b7477a534384ea0b7c70e533ba6a23bd299bc88f1ba51d4e09987530ae121fe141887f24912b7e2038adea6571ad43e18824a65309d416f80e105214c7613a866f0f5d1de63bc87caa62b19d4989c2e70df5430e08690c2a62317ec3fa53078b2a17ca980c18121fe4bfe10892ef8e5e1f3296fc18110894ad65a482e11379441e0cf91068b9f067c2e74493892602da494c4d526a224a2945c5e51b3d49b60c093a0a43f4df41fc51eb962a042a884c35f048a42069a885b0a0f3096c00150718b7201340c84639895618e280cc4c124653e8606881069f37130432c4f998cca1daa7c9d2930a911e2613a817b0f113e3e43085b89ccb1ab415e82fc9c6f0dec2de4e1d81c24f1a6f1c1650bbd36d623d841a9b630d649434d1b8b36346a6d4c3a507f9361e0b38de29ad3166c2de4d1b874a36d2688c5f9239133f62fc85c099eb03845044cd9802a00ac1c34cb18cba166c6d44c9780a2206264ac0511125322614482fc98e30ea42ee4c5b85fe0c04042828898a3020c042830085130a24145802c987b02d41384b6396c6115a450c65d114130e61a1841a97c7197434682890b3e19625eac53d243d2dfe2fc87f496770c6c1418e36964705ec1474b1b8bbe176c586c48107512bbe2ff934295d349ac0c84adf896230e254cd33907f110c66d1831b26750d3e1a1841e82eb05d41a781751b1a05d432f855f15ba12e42aa8129085a25e454c8bb5159a2d0c3c5865f0abe25e42fc8ce50802320c5208ca106b6037404a8c3d08612b762fe8c42959717e455fc47115534d3420d4a79911e367a216c175085a158c29d858f08e231c4351841b09720d0c27047ad8d3618a2216c175085a0d3e9ae878b083e00ac0148017069e1eb2499c6790b46196243fc6ad05f91f1693c82ff04aa07ea3d6c56315951e2e32f85fb0ace25e2216c1750cbe100425c855f12f217f42fc85fb085a2eac5368b8315c6165404a878b06aa0d6c26e853916ed1e2e0be9368885b05d4216865f0abe25e42fc8ac30b2a17f452b81810bf62a7c884931308022a6454a8d4f06b614b42d7899f156e1f343d6873d159224cc53e827505be0a3a216c1750abe197c4bc931314f21e2c54c865f0abe25e42fe85fb163e165488484011a9e2c3c28c835b0f8a24cc579852d05ba26dc59880dd01ea215c39c873b0eda1ddc34485a9085a0f6409247c586b616545a0937f0bca361a3c5c1750abe4c4c32f89790972155453c8129153206042ca865f0abe25e42fd91090bfa12e42008d4f0f1624cc3e2809526d20d6c5e9926314111f162ca855f09722f7413a8669154a1f742f886a50a5a286464882df01ea1f1443f4aa58f4229de53b85ae8f17165455280950f164da49c9835b18fd2a966298c9f0f5a14b46484a798972157c2aa865f12f217ec2fc91090bfa04a49898401167e326c04a878b2726338c4998c0324c628ea3c5c7e10f1629e23d6c6670b2a18249c983930bca1f743d685cc9533129494547c58abe12e43e24a91a72e374a3e2c7c514ee374a53cc095086229de1aa84e294e311f43174a5f8abe12e4529c04d09c524c62fc893094a317e43144a4f8bf234f420f847108fa33d44984a238c96177a50fc76d1c15228e1ae893711461f2a50ac35f149121ee2558cc290db17f431441f18c961bea0bac1f102ea17ec69e84710bfa02d420f802908fa1a74043814125460cb4317483985be28fa3abc7570ee11e2616e828e8d4711c43c4442f802e027a0f8c1f102ea1a8c2174789894634f23c3c09502a11a8e18380870aca1a8c4bc80b52622190c19692a305fa050401381fa8d4752e400b809f263910be9ca8d3c871f4ccc66c43578aca4efa0bac35702ea17ec2fc92df0bfa0e3c2178b2319122aa465880951972242c1c28c5b14460d6c7cc442f871e05d42fe85fb06ae17e42178a9714962a940c08595155a2ce44858a731516264413a835b05be20e2217c38f02ea17f42fd83571a021a6c98985f925be100421785950f0e0604351809526d20d6c3c4890b13f603740c98f908f13317c252858f0a66289c655810501ba3e3c7cd84ef1f411a8e3c381810b2a17ec2fe8c8b1672242c5ea8a0b189209d406e82df05221ce43b687851ba616ac2f883b90d4642023c3c5950bf617e42fe8b11164e242c1c28b0516720d6c57489a904ea037416f829120f2294439c442f8bf617e42fe8c87164232d404a8b3912162f8c1c28c57143e38ac13a82df1f323e6c14883b5085e1ce23aac4a50c5d0e3e0ba85fd0bf60d5c2fc92df08022b645bc8b8d14be2e2404a85951722242c1c28b6906b610c47fe87870d4621ea1abc1750bf24b7c2fe840106ae0e3c55f8a6914a606045668b391216288c4cd8a7910da2a421c7c5fb0bfa1a6c1c780e30eaa1e240c0936719422ce44858a1517b23144436c2df0a4224ea3c4c5fb0bf21a6c64b8095273a33941ac890b18ed1d5607185fb0bf217f458d8b3b06be2d0c59c890b15de2c344d982df0a42215c70d84d6871f17ec2fc85fd17022e9c570809506be) (ReplayFast.packedGroup 6 0x448c0e481b722b1448e89181bd221d5366a6c81d3039a070488654d9a9ae06cc0e291609ceb376473a54d7a25e44540dc913aa9ab159c272520586b616a28c5c53b0d85460690291810b8a462a902c5c90b8e4812a69c017249553460bd817d17552bb6a688b5302f62bb2a68c17f02fa2b42574c04515d1533667394cb8bce33aaa64c5eb19cd531e4b6888b030222e2438c871016d531612e861aa98700941c454c18062025aa5fc0cb01f152f60b981f8a97712f408254b78a860502a5ad2e50c1552ce175924c9a170f8468554b1867e11941cb54af806201a2a56c471187152ae2fe85fb161e025462954a9812a26daa53c13f294b004ca5242f584f20bd2a52c02907111d663ac86d8a94718042dc53e9a7d20bf20b6c16d04a6069aa50c0cd0209526623c834902154d860c9935984f60b946934757839e3ab2307c5c507361d5c30743b18bfa0ec28d5c69d0c613ec612d81ac963303847d84b038aea4d842a94ae781c6215a269c4d3163d2b5e026819889a7134c58994a1055a2b5a269d4a115ae134c9e28ae689a7528456b84d31b092b5ea4c8b030bd217ac58c8b1d23562c5a269d49915ae528458884ab09a60b6c32386711632179c58b8b1d0bf2436c2dd835502f24d6407089a6a6b309d49ac54a18a761b0c3388b190bd22c0c29e86f525562c6432486470bce345458b549f83460642269d24d09a614ec58844d38df619cc5898671163219d4573924d0a32198c323949915ae12ac29f89a7160603d407085e507262c7458b84f50bf216e43d3835509a5527618482a0a937158c2529258a9332c7ca4d89472931526e1758b1ea9332c642f48b1f16060bac3db54978b420e9c2ef54958ca615542ac83511b6936ae23d84188a23195c32585108f7719846d545718ae204dc97a87baa9270c3417289f2a8f716543b6878528f616aa866c68b219952460268fde8e9f1d3c2a445cb8b96171c8eb548f8aca2bda8f5c17103550b0e87a810b23d600ac16181aaa91b056c275943ea91711ac72e548988ca0cfc1ca5487819a3472374c0330dd1521619386a0a9070cec1db84cd06c11dd63cd8774a8ff0abc8e2547d82fe4cdaa3dd30702f2078411554478bfa09bc31553038aca4c0a731c45f1cc5379e3018de69a4317fc69051998aba46626b7c6011add4116184944686730cc419c40ef80aa03ba719c10d1c65114e0da904488a3114c34d8450806f0f3401b8068a8f309a405b5477896251d60988548a8e7038c9c8547186221a82a37c281053d51b6954929d27213ba625680df09a23ba49545323a64618a27a6c82320ce3d3408690c8a8d708cc11882690401115e040808708ad51a604180870ab1493e906924ea8c7040416a541ba81a506aa30c25b0c55517e2ce83710b71000605d8000a8bb12b426a545b8cf2177aa2cc41f005d515669e802e9f3719ec7cd5443a29e3e240da918ea617492c36f48118c12165c4084dab84f636aa96dc1e5041946662b98d92a25344ec7f98209234138e60f294251c7217ca88fc6b925b6183288dc67726153f96041808524f13f067e09129040e446a7efc087288529c624b8a709f873f0c8cc8fe5041244b27e1cfc3040a082c7ef4fc39f86081c88f54538bba4fdc3784c71a7ee31c2a28c931083546ae2fc91aaa57f079417951aba44e4afc8e45133a3563fa41059132a57f013495f8386a89f17e42dd52dba5b64ddc10386b690eb00f443a544d82ce07fa838c65502d241c2a25c2e128930b8c5ad544784fa0a7a76dd35506563f5c1764823904604640878eda9863009c6185445809a16e2a21c3430059510632a85baa87f031c07c543d84de08caa1dc25d064550e632e86a10c9a16ea12ac255040150de90c8ae2a47f4b1c91f5435a9a200baa19c1652033041416a494f8cba253c32e941b20314fa632b865527d150c63298558a85b09640d4542b84ba187a9d5c47f0755253e13d894e85af0b5c167470595ea1c14317487ba75621ec6575429a61e34f29ffd3ff20dd509e33c940d0cb13cde1a094169ceb3cdc7808e75221d50960bd9386a8470b54a10c0d10cb148665b281e51769483e90790b92431507e1df83d91e8d506e33d930aa83316ec32a829ca82f09fc140802ca81b0a14a0b4f37a81a3cdaa0bc2870059505676f84ef1ef1504e12d81a8a8232214150827f0059503e6228609188150360e381b11e21502e7a891af037645c2a03c67b09860a1c32c5405917e19eca01c65705a150064e2856b13854ffe869810d1eb53cde8ac8e751e6d37666ec81d703a6070478753fda7fa45640e18f36a7fb06f40ea8f10a7f70c7405b53f588fe0ff29f9d3f527e6148428e8c6aa7f332ec521851d19a14fde33b85daa7eb32ac513851f18bd4fce504851b14614fc617189e4a7df4eb42894d8f9b1e15629f6c355266d4fae5a0818117614fa61a98288a7cf0d041d653e58b2a17c29f1c5e519d54f8625283fca7bf014448f528d8ad64a329eec4a527a94f6e1d2853307f54f66299858ea7ab14cc9ae53d38cf2176a946c4b125194ece1af93b2a79f019c78353cd81c224ea9e4cb4503022eda9e3c17d15b14f1633a8d84a77f199c3348bf4a76f360c3c953b58ce23612995c595030209d499552a7a54e15229d9c35d18a54eae25684b1195538ee71d9228a74f165c2f95337a66e))) (q (ReplayFast.packedGroup 6 0x194c2ec80ef1da60e2c98994e281df0cfc23283b90852393c1cb4093811e0b9c0578025002215e40cd8677012603bc29985810716474c49040ef9c2604ba049c4b70a5a144a047c007011e13ec049819b12c603bc7098d2d025f250c4b682e7004a00441c6892d07f60d7c49083c31ed103be2b2856311aa25fa049c0832331023e05780870042020c083857905961574a18945a811b001c0438085010602347728f2f1d963ccc2a28092811b02340038021011e4eb404382bf05963d240e08f18811f001c047809380424eb404380830cf20afc165945b0ca6156c37d8962811f170c17380210106023c3b892d501264eb2047c33f08ca170c010808e81270a941658e491dc6151478f408f91e60e6a046c2e7010e02040418ec51d1a3b7476b854508d6055c19f808d081a1e0438181351d51023676e80871dae020c7628545011a25944b1408d8ce2021c76b80811d1a0094008842308523b4c1c492ab0719001e2e182e700b2021c0408077004a004404280831ee242f44ac80ef0126306c0478ec51d1a3b2c76e8ed70a8a0904235833f025e3b6400387d1081a3b8421184292a863b4c1f68388800f09042a282f10f061e0405587270e0650bc72b8139011a001c3eb412f80b202f40974093a17a2564077819b1136104c23a8085010e3cbc0408e950ce2009400893b50d860e2c2c080931e5511d60cd889b0ce2021c04080250022020c1788e8f1de24ed4361838b0b023bb4049c45123a6024a209c19b113619c404380250022021404193b50aba1b0c1c585590b02195c8e9830511cd066e0578dcb0af1023e33890bd12b203bc2e18081010a020c0478ea51dee3ccc178819b0ed64bd46e081471d7d066e0438f7f067e11940128011072e0ecc1dc84131ed5023e33885c3010e00940088085010611ac277808f1de23cbc178819b07360e6419d83b31eca104e8c5838a8337020c0438ef101021dac97a84751b81023e2e1808101061f243b592f50336023c74782f10196395a0cdc7c90ede49c4277808501063b9406580ff062a066a047c5c30f924cb4235815900b202bc0568077010609040479331017602f47738ef3114e4e6c2ee40ef8b86021c0408077010a020c74d8f591dd63ca40778ed1011e3d72077c0871eb2020474d8671004a00449da918b0d860e2c2c091d31eaa1144049c4291211023e0a980cb067e11942778545181e1f24209876b0ede4bd46c192711cae04dc20680f903ce07a4047809301dd552eaa4952e9dab3b544c25549810a020c7bd5547810a020c18583009ef70c1c1804f7192da26142f58ed5a62624826a6c08501060c246a6419b810a020c7728ecb1e661f240cd8e5692cb021c041855d0aad248e74a8efd04163c9246ac94312da021c0128011125a0e341af84071ec90af6056808501060af449a42e785ce23544bf80851e5a021c7b885ef1ef625b405780ad0c3620fc989892d2a8a24841ad8f6291ab19c437d90bd0ce202b404280230106069c2ef865512460482173c9652a8e179c76a80ad0022008c0d48f17036e067c78188d505ce065aaa3c5e712d955160128011125a0e34203889b12c54c4e0128011094a20fc1fe94f107f13b5637d80af015a008c33a861f035e25ce7bd85c71e2d25964bb8ed512ca17ac48c93e112e53b564b280ad0042004401185eb0352246478b82ad038206dc082894d105a3d1c7818ed501ea19fc0cb931311ad550e05780ad0dea187a44bc5ff112d47568ea8292aa83128434f869d06ea11642e0938b095d54fe2ff85b8aa7b17f43fa553b861a2212615c029098a04fc6155539882a15d42a94d7d8c020e0c6be47ad8f5a163aa95cd232a5639ca977c21325de16baa9bc2e3144d237e46f8b90868f0f041e68346aa6b14cca99c5730b1d54c64dc898b93ae038c4c5552f90be0aa2a96c65b0cbe15021a3c3471cbd54ae1e08e5ea78f031c0ad80f891bf0d7c5c140fb818e03ea3ead3c7171116c621988df0b611b0636087d4aa4b4bb43d55517aa565494a8b552b8cb6197c3309529944e273c071899e8e031c04a4455278c1229026a9c4391aa5549632d866101c2037c53643479ca601341a35523a5da1d7aa90c45f248e5222a8fc445184554760ac943e806f030401b55118cb6197c330951118bd0d1e32e865f068d546e2bb8e46aa33273c0c08a3aaa2f196c32f86611722289c06e8aacaa2b2ab40708a6caa2712041fe551199ea2ddaa87c61326e954361fe8cdd24ad542e4e1899301c6286aa41c0412905542633c82d8aa0f09dca82c1e505ed173e33685ceaa073ec48aa862aaa0305fc16e8275108905be12c92bb034e05bc70054ff82da178aa7ec4f90de1450e12c80029e0b3c141e291428ff300543fc54fb858a069aa7cc27f053953de300818b239153d630085baa9e7159c1be84dca837506c0165161833e09e415945e1a2c217847845161a2c206ec0da912ea2c344540e39160a9e30e3429c8388a9df197c345855f0d4153b634d869f045d53ae02180a2a9d350d41a1802ea54b4a1425592a4a9cf0c5413c82f2a9cb12c440554e389065312a70c5ff0b81489625b922495fb128c57e54df810a095c9ba54dd8cc20a7c3498658a9b7333451f851d196d500e3249402a9b309640d354d784ae08028d7c473075d448ea6c912329ae46bc0d89170a247) (q (ReplayFast.packedGroup 6 0x81c8514959a81a35024a6c94d12b2292c0708a4492b3037406f8ad8929b26a44c380e3134124d66e79076924f249c84284291f3d249e21584251f39248e32e866102ca065a48cc01501412426026838c8c1f0204307823091ff03041eb88fd8922502403448fba73212321cbc015072d23d6004839491cf236c89d9171036a3d4246dc8db038606dc78048dba21e073c78848d791ae44540eb8efa91af072c0e68f2091ab266455380e114cd234e6ec93fd2815229e838819290e30fcc04745e1836e070c7854547895a34342a340ed9cfe03b476081bb20990e6e069813e81db0e6c0de8eac811f178443880ed011d21e626683b713f521c62f081c9039e06dc787484782624aba416c3c1076a3db23ecc8cd07091f4600a802b07151f267c283c72411108648c8421124d1e0e04a80e302a11c8e2ff87228f0312b406f84d08ee3021c0408085010602547ed8fbb080e04c447f442189421082393c3771b222252391c56706fa115a38dc37724491b9e2b185391a61183e0088023032d12de29c8eee88eb06446884421810e02041ba8450882717ec9bc439b8386075482043038ce237320ccc209040e40b2003c007015e00940cc8dcb07524ed40854199800e0c0c4c288790332222c41f892d010a25fc040808310d602541cd890703ca3eec098841312c50e6e056802301064d541cd864b0caa0e5a0ccc985107e24b443c888b010a25fc003808701020044011886b012a104c4b184071fb634fc0f289071a9a10842b189790bf2188ca6381991f81108645c886b010e02044a180e31f39104e41f892d10d602541c880af010e020401280850106226c2ae919928d2155c4a183a912aa195c2b484a50cce0e6c48381e51fba3f6c21292a50a3a20da1cdc3071fc90e5e0d385da8607001c057802512ee004401180211cb226142f384a512da17e499142ef8c9619542ec42e7812a10ca0f3c3c70dcd001e0f3800683d3251431841e7a17a079c090894703b5079e05690bd010a020caa489350c960e6a076c1c303aa073c886408b88ca234a003c00703ae073c0e1808b120e353445c808326aa5524472831304ea19a43ec408b92fe001c0eb81cf03aa070c0568011010a008c04581a9034e03b474f81e71116079496d872b0e6e4e1c45c949305ca37e48c941e7815e02b442f861a81db001c0318f708137509421092da81170bbc435800705ce026c07681e7011604820f3c081010a020c8738fc9028e40fa076c0870102020c7ea90f1028e412204dc08101063f4c8778147208d022e00382e70102020c1e3808b1f963ee417883291f9d022e19f84650bde07a40f281e700a601dc0108083017200c418190f921d243941cb808b01361b4c99686c9001a5224a5780ed09ce041484b4397810e020c21184271bde43ccaa285b528b61862181c12b025a4b9a173c053010e020403b8085010645a47e690eb22ce454c05c8031025604b4232833f03ce07a497341d991ea07944ad401985063f92003c019217a001a077c08501060a0c1814007803203bc003897712fe008c05681a900320044042808326aa217c483888b03ca495c20940efa17a2612003c019000e02b4041859b1d3e516c0ce80ef04c20b9c138882f0c0242f49aa91c91172241c0bc883705c6076447e938685cf001c00c80110046344442f819ba6b20642097c30d253103be391865d0102021407785f91a2204bca76822f0d2649da097c011010a008c0c893151a9a25fc483888b03ca3c940e982e51e4d03be05780ad0c35006609780af015a006443885dd05ce186c077952e825f066c003812f072d104e79685c91e190e5e0568011010a008c04182710bf2552c0ed83251a9a49e40c89440825f066c39180850106076caa38303065204bc32586fb12ed066e3918397033602b40428083126a04bc325897707370cac37d4397833602b401181a705cf02b40428083027224d215ec923057a3a441028e96857b081c1048efe8337066c003412f815a02bc30f8023035e25cc2e4812e83370204042954905521804187822e8273192c82e40ef8bba021404183050e36288a046c55d0ab1001e391808d000e03bc85e897681df023407785e5217a3b52077d0bd12d9023e7448efa811b001c17380210022008c047812f0b9225dc46b813512de02346a686c3105a4eb40cb80ef01ea06dc763408d815a0c8c0464135815a02bc30f412f815a02bc30f80ad004606bc0438f19010a024c79185c512dd03be2e48087004a0044042894d055a14c448c838b07723cac7b28f6f047e119419f85ef0c1d023e32580ad004606bc0428083126a0c1404688db12de23fc2e483151e2502364ac80ad004606bc05780850c3e023404780930b92235c18a88fa81273c342f78f22811f3ca42f78f60811b02b401181af010e3d6476b8f1923020abc46b4007815a02140418007011a192c33c8934811b02340478007015a008ca7d82bd108d023e05780ad1fc502360778093011a03ac00382e7015a0214041808f0ca6195428b8935217a021c4b1897f12aa13bc7bf8407107e24b2047c007015a008c2ef94fb0bbe001c15e808e81df001c04380830aba156432486530cae177c15e8847011f4c4c37d896d0bd62482046c0070b860b9c0438081004a0044041808d011e3a3476b80930a86226c2ae85590c92) (ReplayFast.packedGroup 6 0x196c183868d062e2e043d48b7309e21a846cc855d171a2e7c06f83590a4209143cc87a5115214d44a28b990cce3d249468b3916ad22a6846856b11862e622e6cbb50cb62d8418b8b810f522dcc27888ab115e29a42e688a90ac614ec35e858f0dea4a54570849d014a01cc4788bad16ae025469e8b9f016e2cd40cf8067062a3a6c09882591f7122a65348bb5062e2e043d48b73171a037c1ac852109ae1e6494988a91b962e62454ca69095622a42ae8fe3173d22a618b8b810f522dcc1ac85cd14d22ed432d86bd1aba2b8235ec5fd24ed0c5e4858bb50aca17ec18b85cd15690c5e25184f10f522dcc2b283570a322eb429a8b990a76196c61683930cd617ec2118e0d08021bc47ba845906aa1b9437f8b61171a272c45488ad14d2037c5229485254a41f483680bd0ade057418b86bc9eeb2e344e58b731ada396c53480df20fa41cc75b4e0d89461594528c5fb14a130b625185650bf62b740ba8a5195fa20ac22a490b894617ec5da86310ce20cd437d47a98f522ed23d8c35f0b024aca3d4c4f112161edc19a81ec8f4f197c6cc45cd94d21a3434592e5185a2d840988b9e89e32ed46e584f08b0338343cf44f18ad22e647ba85190a7614fc5c689cb16e612ac27885810f324c149438ba706aa489a2c0c6670f4a13cc07a90bd16ad13c65cc8f750a762e34255853f16e6160428c8569175a19ac1c984f10f4e1ea43cd877d0b9a29449828ba68b9b2eb429f8b730b021ec430385cd212e2e9a2e6c5930bca17327bac6f50f6242747ba8b72a14317a40cf9186a12f425c528509d894a18a484bc48326453dd637a8bad17320ecc1c98da70766272c28f806700e63dd23d8c5fd15c217ec5c087b1014a29a404a8bb5139617f457085f9174e0ab40c9807316e63a460be80671d211ec62c18b990f6217f457085fb170217e45d389cb14d242146a78b8ca10b0d7c25580df1ab91ec62bc80b517322e7c25885fb170217f4570869d0ad222bc4e58a69014a02543d8812902622d84951831b06562d5c08480f505c23eb2772cee5240d3b9e1878ee6a0ef038c26b507181c6052a82ec3850716012c92d504999d618246764fab86ea436a7d4cfab12b63ea2823c277052940fe2f38d9e94f3179c53c8296a03f0b4c16a82591d2d07c617581f11c013f9e29d924c9fc715aca3a4fe182fe44224a7c27b129d05c60b894128fdb09e43f64fdd88be12323acc03d06c21d6404c4fd58c124e9a7e9c0e11641047e08f85da94ef12e453b4f618326065c2fe93c291af235c7b04fcf890650aa311c6230d413f2e32a8287050a218486d4fc986ea538279bc0611e6d3f067b384271ec93eee6c590d89f5702244ad90a1041642ea7d2cb1507513e8e5b3835f16d1235646a8fa301be038c4e44fa3944203745c54f9f81c64bda7cec4590ac252e422847d7aa4a1492374c4710831058e06486e8811701fc045414582c605143eb4e1188e61452360d1610d82173a179c5f31c220bca7cbc07128560bf27cac5b90b3a2d8a3ddc27b0f764e5a7c8c30f0bfa53ba7c2cd0703163b5a7bfc31103165042473cb150759235e47381c111ad3dc66428f6ba7c6339a7b0c8e711ae06fc0d98f089ebb18ec32291828b5b05fc2d682969eb3009c00981949e4717ec91545e18bc246448a881b51f1917862f08f23039e445a7aac35f28f93d369aa8da3063603346fd82d89e9317f413786309e6716f42e086550d3a0a822d4c35f0b510dfe1bf881a9c6f166c71b45ad911e16b2797c5a127393cb62dd869d13e53ca692585369e4f05fc4224f25874a399a78fc6ad2a112aae299851494d72aac06f80e114d52aae55580dd171d3b2e7658aa301ba2e1a765c0df01c2298a104cecb040e0824892842b22553b2e765820b232a10ac8cb4ecba23210ac88e42059d963f9c7e282051fc13c3656780dd176d3bde34e83369db3127c92841199dee407c86381191db13bde77b8ebb0226419277bc10f021a3d2a2a3c0e30a8d3bce7a6811d1de2405408d8ece9de304540888eb09ddb192432b82d29dd7197484e4ee784de0cda772c973079a3dd26a0c05f1a813b8e13b81812a0e079492e814705293b8634585611dbb1984a384ed78c0216fa76ac6eb01cd38760f294e6904709d470e470794be3a22381c1890541047e32a864705a104764118117023e047236ac46102ba1dea055c43d069d001623080bd084e151409b87070e0602ac36a840d000a0262765cecb233608248974ecb8416081c8904ec5849a4ae40b28df704e24d84913804d03353a2613e949c9a8305946a04d3186820ea2522cd31148a3a22698cf951a623e8a75fc435094d3a2e0b692b9046134c65228e8b03ae34c274bc171035123ce99688f307291f9622f83b50fc93a2674581d51f450c1673086ad060939fe22e848a9cb309449ba4e57876a23da727c1730401392634d86309c2712040854def82b209026e7c1a7004e041a6e0c45d067a103a522cfa31b823e5c0e68a449b833e8c9be8f9103920cd47ca4daf819e5082120c07d04824cc26a0c3451b5d34fe009924a9a630cd47cb4d1f808e495a686c4352959303e2fd862a954f153c93e4a67808e292e1f2924a948b4df47c84a239a3e4e3a242c4850a2d25ce4b98f69078247f24b9c3b507763e0a4b2c4fd09ee19624adc95b041208147d5495b9f4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x260425283f8816724fc8ab8519027225d49ef853312a64a143cf876d042e24ac059916112d102ce9ef8139016602c44c084a50bf2187c314421780c2016c8c08969042e26028c0c5e721ad45862c985e70b51455e9ef91211301417e28e928489e7195c777413993024f7c030805f00b604e489085330a72129428c8953127e0fe441a84ab06aa4a143cc87a509e6219c8ab80df065a0cd482f515780b6018425283f92242007c00784af1ae253c2279c66700be017418986a72a1213cc07a88e09a93157c6a450c3a186416a89dcec903623b1a855c1b5215544be15e8fc3022a3ea2895d18b0a76192477744198a861062892c65709c524062b98900a243018402d93e09f773eec86a511f80be016c79e915f038646fa053c0a700d144762778f46a233405483184ef20d1350e030805f00ba2b846a14eff8cae0a7a0dcc1b91dfd445e2fe8edca22b158c92c51098ac6163a881c1c71e3944067dd90d2a1f30c247914ee38f861f343a3872f0e7a3b8a879c4b90e2d211e258884691df23bc67185eb18fd23be2f485e718f520b64168f8711de482a83cd157037e3cd2177c6550c96194432b85df20f20bba878c04d17793a9e7a490de905b3a9c4168f788acf17fc1be8567252143be1ba953ea1d31b0c32385bc9a2b191c324853d1a292f8e32e868d17c64c8225ac4b5056d439e2cf81650b751efe21387bea1cb100c99c856503d5437ea648c84a1b302545225077a0ee038c77847e5885600f41da833b0fca548c1b150cf86160bf2473c5ef11cd3ed633d85131f6a193c32b8f9aa18f14e485dc56309c9427691084e29f373e6ca0d4fbb9f7613bc27591ec9f7747bc27691f09f67096c0d344c58d16196426384c50059362e6c58fbb1f6610ac86f50978896308a762d4151f153a2e04292888fbf01ec3ef42f985f20e6a3f7c65f0fdd2f0618382fc8e3305d462d46eba406468c2f791fa8d5f015402b90b68c4b011c1c6420991aa29141048c9c83df29ac4ce80e3139906665f489e50a3a2fd20a2c4630d5d04ee0cc8a4481cb469480282072379034e186829f05024a649d6904520ca431c02a80c701a603948d6830d25320a8c14f803b02d20a04101821b0736467c880807d046e054c97e8f4b023200cc05f86eb028a0bc48b5805f21da069c2e1825b23c604ec36386ef277201a407c846d08d20ecc27391d10de2476a09dd34125ea07bc09d85ef0a86476c93e949123a2473423686248dd7470c95d81bb22d50396069938b01c9034e06980e5861a0a8a069d0651fe200e486380c7208a0a34069820306220a7c140813f2202051c07291ad01761baa072d04501a60c4414f8281027e440494c8203218e088410a8e8b212e467c8b5832d028a470a069d0651fe200e486380c7051a034c8d68ec522d6425c19691c317821bbc33280e5028e427488040d3a08a098406981670e320c3419b509d9786349a069cff120ca4114146919f213a051c880813f01a6349a84ec2070176419401c90c7018e1bae04b86d30dd6039484bd37d023142362b2907d89461152839c4e909d6433a415c64b0caa176a22ac4551056113a3bac51b250e1dd41ee50718bca164c9024f939f261c2273ec6c30a3239f437d506f8022530a80bceb3022a405a836c1a91bf609341144fe38202035a7ecc1311eeb3dd4a394eed826212b43a7c74f05e933de67b938084b33bb412c8ae092b302b4a0689589d9701ec2a284670ea500060a3800092b319ec97d8958938b3b2c50e80e313893ee623493569f1f41bc353908c9cfb0b6c73e8f429eeb1cec38890709ec354a4a8a80df01ba2e42786cf0d14853d7613b8f269e9b19541438f8e9e5f08a46fd808e9b272efc2b9858f093e12fc6c98be50a1d386e26b8e1b208d3bc670d82949dcb04fc8cc4ee189f62f946c94e4f8c96190c32886571c9d3afe32a864b0ca2195c0b992f129ae176a748c13f0ab13a0e62892a2822f045c7784c2b850e3d32416c3bf1059105e20b8c2a96071574581400182aa00025d6c1bb17593706232910291cf10946e047a98ac61ea231fc63f11cd39ae2b28f5c9caf117c72b4e338c063b82710c6771e5d1c0e188870286db159c1b64e05a5e6447a6f5c55d2a712bf62fd8afc9b6702e4a5743b184de0ec26ccc677292d34de088948c9a0713a4a45452f8a5e34da5cfc5fd173d316e2af8d0283b31a2c12e93d125d212240038e6b010636cc2c28e830a8a1a341968e210d26020434794df045e4ddc0ec8e04985b0a1ca114bd5861e51aa5dac0631c652ece333928c975b09846f54ba78d1a48fa5cfc30f28792e661bb8bd492670a144994b8d86820d2c2714b81860e316a5b9c153297d2d8610394c096af012c1a1843d07112ce62388ebe864b0c943504ae18c923f624b9cae112e60f141de83b71ecd2b865708b3907a20f247b94b39a3ea0f5c7b14ae19dca47da473c6470caa19344734a698aca17fc24f8375089d272e12c81ac928b14c4696490b8cda4582478c5fd04de3d84a1e48af8ce24cbc73391c904b649523f8c3ff0fe20ff2456c1290ab122ae2a6851282ef068c0bb48a984f238c23d4c53b09bd16062c093048b9b120c30d4245848a2eca278c60318850c5e2c985ce848b272c2e6831717021ea45b98a69048a17e42fe8ba715c202540c980a500e63a42122ca69176a) (q (ReplayFast.packedGroup 6 0x377a78fd36129253a2e3088e8a91e30c3c4784e1585060c6c9aa8da3267a3c7a169c67905a20b4c0d28e149fbf3df47024fcb8cbe224c4a7449b893602da190c321016d3f06187823090931a5431843058506492442483049f6b08ac750822e9f4b417457e4f9b8bf64ac2778c4ff05a93a8e00385fb094622941ab4e8b8c2602da3f5c4b90fd539c62398fa497c704045f148878ae6221a6ffce712721341e32985da823f19e41278251023d30b6a5082d894bf068ca2d47eb8cbe1a2c52f87ea92d330b480c492b8956038c77884d08c8313044b4453d91c224aa179cc8517a62a5460b8279062a19a463d82f30a7a31cc7c8885114122c3c63580f50c822ddc16f8dff24d9190660b82f3152a14f46398f91161e12e434585631a5652ac64181e529ce1d3420887851d46084229ec279062a04c44288c6b0ad612c495742f3952a09e418a8c5f05e62ddc29e8641161e341c14a87330e8e22ec0f28c828c830bcc5bb8e8b1f3631cc2ae830f0d1617f4350864105e62ddc13c831515ce1ccc3a39381117604a40f08559076210040bc828f19050bce7cd8c730aba1a2c13c83150cc20c346958f23222e52ac9d98c53161e320c0f2859529ce0bcc3a6860708221ddc10792d908653e6e13c8669026212b49c0874b0f5e16546414f858e8e22ea7bfc5fb299d3d362fd90cc9d9f07841d8450f8a2a143c1d38d889d4705e4637953b08023a42420c56510813a86024819682e705cc0ff4e9d81ea07540924e9ba67a0b6274ad4a5001d3a3e2148c6e851f0a3c39c8785105320a4a234e8b85be282271dc5fd0f4d22b620088ac9c4738ec711428b85164fba73bd391096239c609893489cdf1f0c3b493069cb30c44271805b097a12ec0c481830059371e0bd817d16dd044e6c581a10226371c6eccdd9084e10947f54dd9a39610ac7f741a183423a8c212842b1d41371e7f891db085247326dec2e305c22d226d7d0bf214a071c7674c27984e1d2a683cd0716ed350e14c90f09a0f06045874cf5833e41324bdc86f12f5325e04f8450992b0504644cf591d11003e007909c9867003c7454247801e091a5f1c00f1f69131600784c49733003c7cd4b81801e2f8a5bfc00f17012566007895895c3003c7a64489801e12224c0c00f1efd25d60078fca92e3003c7c24969801e371a3ddc00f0f75257e0078e5892a7003c950494f801e509a4a4c00f1a0d24fe00793209273003ca87492f801e537a495c00f1911247e00793e89237003ca3c4917801e497a48ac00f26e9243e0078fde9207003c4a748e1801e4fea46ec00f282d23660079410919f003ca064493801e124a144c00f0511225e007889690c3003c43048c9801e5202462c00f1b79230600792ea917b003c61948b3801e2362458c00f253522960079260913b003c91940b7801e02da016c00f0059224e0079220911b003c91148778cc243e2437c0e301be26f2433c35f13f12126a5082d29083180c76e483586be2a2215fc2bf021120c659a85569053181c9f248198c062ad2409c88f1c15203e2518f48900f101c45947f5826202540a747219bea138a2c0cc5f276631ea29eccf518bd13ce2ff9250895317ec928423983464f4a10bcdaf020906867e08e9c8233062c300941881e3062c11940b18bfe01862b28d2a80bf17ec3f7405d84ea0a4a02dd125054101462fd8d2a803f13cc150401da0823abc0da902c8037037c807400f80b6017c0288dd9001e014416d87b7003e006c02882db00be0174470832d059d006e007805105b61eda007c051042e006c03082a505b639c418680b105b6017c02d800f003a376473b88d681634ba45bf86fb0342191c86d40618036007e11c80508037085c030805105b64ba4058805b0036003c00e801f11c2204c32d8e71061a019c79188c5208a0c8c45e8ee7108204fc050886f03f2025474d8e8f05e23a5200fc01f217a20d200fc05d00a20b6c02f82cf064e4d6402e805105b6017c167831b042e0184974801f217a17e4450890310ce1e9c2ae893f12be1484774401f842e018402882db00ba017c57092e900b6007c007811d0b0616342c48d43023254b4791838901e2138c403421780c2014416d92e900be017402d8217130220c446e92951cde0b3c29d88b1127203842c68589064e04643fa923501e108e61708834842f0144170883082730d742c9858081670254109406180a2247c40c82e105c62304737889280a302cc10b88d1042e1edc64b813910ee0144487821700c239bc46080f500a2017480a80df1091018643b8051121e018402e805b192a3bcc07085832231085e09c805105d20bac6e58217121e21dc4608c951046325a10bcdcb02720bac174853f276a085c2548239113a2294446819f105112a67fb892f1052232211cc2e91b96085c9da853f00b6038411c88cf0a3a3af419a81bb223d08e602f901d2095085e29f9121106104e611c87b70472085c390897105d608e42b18b990a7a4a5410b84a9201623740cf880f1052252409c889c9053017c02e80f5203a42d2407c80f027220a211cc0511236014429d92951182158c495891709524ba411c8915027232541758d2b222248c211cd2e916fe17e49268d61061e08e2495c671231512a625487a8842f14f489040b3a7be455c29c80b28273179c80840b381660d549ef806100b6) (ReplayFast.packedGroup 6 0xe0e906925281cb14641729205061a158c97483832a3e0394a9d882121be40644178e8c90430cd4047816d045208144db851f16610e0e2c787bd08fe34c20edc3830a32158c18692b31e961aec69581db09c2195c25d84bd053a22743ff90df241a3d420edc30d2566342c0ed90df22ee3d421c1c8370a3e2552007c685252227cc00783830ac61634272412185ca353409048058ca619244464383aa3e0394402837107062362402c2e51a160c342b192e921be14dc69584430c0a1fe440282ef054120168368f2f0c3241242f040e59a1a0c342b192e901ca0df42db818b0baa42fc69540e5809a0c342b192e921be14dc69584430ff241bc449858d09bd003e18686852522158c4f992e905ca0394007882d00b6138c5c686490ca60eb41d48b1b016a4952007c00721be3ccc0c3818f001d0396186856325d20b94072864f0c8a193432892e50a6e1b7441090df077e0a841b886d1113a0eb41d48b1b01ae02d46e740e5861a158c17286611a56039437893e706820ea458680b508fe47bc62d82a1009a16dc86f83891082391496a921d235217bc90a40e58ac634ac0728371070616dc46c40e5861a158c97487bd09b20b9433080e50542192c17791eb08770cd404740e5a1be0c342b192e91a560b943308299009a03944208183294a243c3de8583241e316c96a40e5809a18147ac8e4504d6113421d81070f7a160c72a813f18b61ef419a8583241e3b1440290e101ca482c2778b309d8b3e047628ef90a8a330a402c3c110094ba6037807500b54b9e36e86cf076a1b42746ca43159e33445a28c091946019c04a80f51d19419e5218b4500ce0af24f9c5631e9627cc3ff8d0b0976163426e49f3861a4acc4f9858d249d27ce18692b30d76158c69581db21be16348f241db861a16dc1b883831c0227cc37988dd05de076a7a5c30d25661aec83392e71e8b3d2c97483d907963d12974cf51079a473a973c66127ce0d041d48b0d016a0a7c94c91eea5b333242b58cd4a5ab33442b58ce091b30b9418688d91d120482959c06f05454a4629d94b2a32f0c3495c94f90e49419e8cb8f5123c20f048eb46fd8caa0a7a342c30d0dfa14649f982eb25221a1237ed2a1190a4a842a08a43159e334465d80df1c321e8c37e906705ca4aca833ccbb14862b3c06f9066a567302407a92a2a3bf02d4191509fa13e477a958d1d922e617248f4508186ba420498251cda54233b27a5d1e11e960f4c8e652af8f461bf4951c06702491dd61ac8774a5430bac186929b8df64a46325829ea51b0bac4a35289893e0d5c2fd88a49b1f12e46c783430ab14a1631984d48b9f165c30485ce8c1f17f4042860ea4c346645df857323a110be2178450a4bf431c9108183003d363e25c8d8f1bbd1c0e0c583770e05496e0bf93a09c7b4aec0b691b894d7101c71e879e9303037414b41ef83de29ac512497b8c96470a4b8c86f12f6296a442c10921c51c0e188888512e23b5c32a8702905f20bc300945f0b820e0c4c0411f849a047a75fc6431d7d2d8605c8b60868f0ecc1a34897a2c2225a11cc5a30471216e16f885a8953128c25451618b3a45821b6c4bb06d93146349868f046600d411846c18cda1b0249fc68d127d022e02c808a8f7719843dd4145847a051248fcc51123d15c60ab85709f2b17fc7ca41638236058a002c15700090d1e1ec834692e320bc4b85259820e0a04693523f8bfe16ea912c6770caa489446e523586ba0d6c5055233a4422252918c10d21c548961d385e2a39700a41d391caa4470c54454522186f2224c25b4b5f862a2d7a904c2ef053d47de2b1937e9f6714cc8fb4d1b9e4a3ecc68d520784f254128e8cbf923a1087e10f80a2a3030ddc8c08f32a40b041c25e8eeea40714e46a751fb86aa4f528fbc4bf0ae614326c8c5ff1b2147c668d8f2504b647c28fac275233d47c623b861aa3df195c325800310550466188811885df190c1774f9d8bf212847e483751f5612bc9c5859d1f3947b632a827f0502478e43090da901712b440551db8b122bda54cd4991531474e0158017032a0a828e8cd010a29341e2ee8d011a0d472e26093eea387195c14093ee9a0f154c3248d06a35b09fc1504de39d1618ba446cde31119469631985ae8a7b0c1c29e4f258cee3c928d1c12924c5467e07185eca33717f4188868d0f4d3dce05a81a68fdf180c3f74f638b3644920f3c1e723a63d8c1e58f72a32f507c7a583c723a13f6e20381e5012a3f6a873d0e7032146563148d0b0bb93a462ae8e90a327162c695518784ee41da8c0c187031e224c44a516186de54fa88ccdfb2231455e2cd8e6706822c6a80cc5ff20313f2e1b88fcaa24b0df4a9f51218252541a720c1e52a0e39042fa50f990c216f224cce9f21f2126430d511f8a662efc581841aa08315ac95240f18c0203c2249c49320820fe288cc1a9049a08aa888c24d04e143e690f85bc9f97166c1c18fcaa1e3069430d50bf9c0a00ba84ec4a51e9136a62998da89fbf3f7c017508d800e21844a485b8a0bb1204a865041a932114280ec06f00ea17026c8c37d1b2253ca80cc0070b820dbc44b5015800e1226a238f4909123b9a7cdc631092f125c05b4e359f3617ec71a908c90ef1a3443b438f9f3617ec251838f211938d63038e34a0231574350500b8056005c0ca4ff79dee18aa7f7cd49294e))) (q (ReplayFast.packedGroup 6 0xc341b890df0a6e017c0308841030646b41508e890cae192c14082f303fe0cac2c193ad0b1a04fc2428ee524fa112402d82bf089a081403389b48893306c79f8ef91f023d7c7c38edf1f16030c11d870480b70f3402d418385d60dc486f853700be210403082e5001e0c344288e89235a0bcc0c1844d089212ea0c1c2f303fe08140c18bd880bf0bac1b890df0a6e0b9400784e7061a198426d852d070a0a8474486570c960a04179832b0b064eb42c6813f090a306c7729243011e000c15f823500be0f3479f8ef91f023b7c7c580c30e0b015476544db85d60dc486f82e5001e0c3442882a11d120e1414082f3275a0df425dc01f09760f441e48f8689773db41eb91fe86fb161470884a686e3048417283710b1a18bc6f189e086e30c3409082e5001e0a8414093ad0a2215dc2c280b70c5e096c04742bf9eda45040e391b6854f079c6f1870483072c9c29089b680bf3e1c02dd14d038e46f200fc92f003e0f2c1e68f88803f3e0c1e99216801f0c34153800f0ac64ba2007c183054e0c34007805b003e0a6402f84db09b212ec2fc837d06e22284a77834f25ca00bc15f80d68977060c02d801f001e12ec7a4939509cb0cd47bf44bb854e016c02f84db003e003c186951f1a16128c9ca944704de17f488b9457045d017e02d801f009a003c153830d1e56137c32784bb00be22841c4401f80b6060c172830d003e0a8413f84e51e291a8e1a1834f1b6a3fba272c2ef06823c6a00fc2a7061a007a02dc00f0306048417582e5054e0c3402d82990ac6138c2728e590c9e12ec79088a105e6163419a86a29e5f0cd43174f2b8ac60a9a790c30d21e61f02007c00f03060bac6424f1b8caa192c1778b1b1ee6309278ac1ab08753b5e87083cd21b92ef676f82af1e41016e153830d0ac6016a007c18305b6003c8e64183861a4acc0c142cfa9420b3a46ec64b0cae237446b4183977a060c46b4bbd8306380432b86510c96524c46ec30d0cc2465c8a183368d0b1a14788489d91ba2822351c1e7161a18ba089cf450127024c089437191420dc429b80071139060e0c182a7061a3b5c026935905521a8c0c18ed7009a0c345de4ed7854e158c1868f148553353415448dd85c22f4a089c11305c229023ddd2c51bee0cda37eca310ad628da351c37111b9060e18682a3054e060c0c586611fce23bc29b8df904423bdc96288d286a74c9c6404183854e3b5c04386f103063e4413785fd1dce4c3c35189530c59060e0c4830d0306021c46e80290cc20d0c44984e10a761bf40c590df0a6e37e43dd82211dee361ca29825d06a5237646e829e9daf06240c1818b054e0c3476b8f1b0d1e180c83794a50712224c3dd834124113c6e153830d0cc24b8c6fc4ed7854e0c3476b869b1e2b3bfc2714f079b0e234a76bced703060a9c18686610ac637e419b89790c9e095427093530b1a113a76bc18b054e19841378221128e437c29b8df98ac649da683cf17076e3c522e2c5c50b8e17248ec45c5a2ce17148b94cd799ae3c6c1e8917a99af0f5c1e48f1493c33ec40474685a2ce0f048b542a780e60a9c7448684910b17e49208d708d0b1a141539493061a46b40f889e119ae023c34282a729260c348d681f113c2335c19a88850bf2506266bc1ff27e6150439281ab1a220bcc7bf80a51f862f642f58b3e93c30ec4a6b9446910b0a9c0f89493061a46b40ff93f30a822214179492fa40247f41ec8f68910b510c2f58c3b19ca2cfc51d81e500ce3cc23ffc7ff20b23c1c0dd912c8fff457c88191128b433c1c8a583c122890a9e0378685061a3cbc4f094b3054e0b9414c83350b4218bc6b891d3161a1ef41798e550c4f059c96545a193c252cc9f986df0d0a0c3433085a11e5e2784a5993f30cc20c3434286df054e189c14c87ff249e0b947ac82f31c7a1f0472a9241192a185c49785fb0b0a341c477908f1f12221450447ff8ffe11cc1d7922723a5189e0268e8d0b4317e492042a79e5e2784a598685061a189c153869b0bf20a7c13e827f04f6065417980171e561ef2153c6270b423cbc4f094b327e61a1418693330c6218a466b832d23723b5c0c78df9059e0a9c79a87bd17a53cd65868de50682489a76bc29f04fe09ec0ca82f3002e2c343de462793c252cc9f986df0d0a0c343308f350bf217ec3108627053e0e147fb86570c9609f413d914305e620ac76b4f3593c252cc9f986df23253cbe342830d0cc23d242fe848905d615049f986df24813cae95683a89e333c640dd90c29e33412c08690b49daf46bc927448990be1222762c6f11ef9368678e917d079a463246cc19f189d0aae46c8f1c854f3684153947f21910a9e15582a721a536866d0917497b33e248a79443038e1c948df49e1861a1504175929a822727840898bd89d1b4e141c54dcf88b234f26c3d2b925760cda442c10d1109316e76b860124ee425c5ea48d9a2fa0eec8c2468591b21a1416d830d0a821684959811d14851686186929924b10d4e2d085dd266a0d4a4f9c2151b0d2366342888d861a0b6c94d4093911a03940e08092911b075c0df9079232217bc8c4482d83a2072c0df910c806300cc0188a448127024c78c41e783ce20b2417cf2b1ede17bc7b24821809a0a8a0edc1db079a0f647ff41dba00a0f4c7fd40e59f023cd42f78f8c801f1a149488563001e14640ed80e509c9) (q (ReplayFast.packedGroup 6 0x51ea447c88f21fd2ef604a8fc4962b05ec8174aab802a06aa527ce2b02fa25324f0c4a50aba54d24b3c4a50aba54ca480c101203d0bfe1418c2d05fd221e33d855d12023b844434965938a26524a4ca4f020521fe3468283060e0c6c43f893f0c8e259a49fc283060e0c6c6d186ad059d05de142817684ab0c6c12a49018aba240249ac3771ad1083e1078210925f09bc5cf8e5b011d2376999936d0c3e129482e48d98c02472244ac0e3269a2b9a26dc47709b514f633b893e83ef07dc29e4885a3e236a2107c1c5041d219e6458095164d21063028d2a906b332466a8ce529ca326a417c5f903d9208651b840714311fc614d8f1703623cea3e7cc9b19aa101c67247c99cde2092382c27d0612325493c46eb86de5382374d00b1211087e024821e8d5f101c9b446a392120a82078c26f0bfa0c440c580f1212e1702320c26f0bfa07b40004627835643b4a7c46218c422fd43358c048c4319b43378ccc8ba72cc404a8c90830f061c2e945d58b0a22922e9c94923c5006e0cf80f5003516069fa87f08a0b1a8ca528e9084bb09742c041138226328a16ac2d519c913f65938c8b012a2ab2264c3551129115e09d902a868b0d1426442cf859e0bfa1c5c025010e115c22a84a10715136e241858e8977320c629840718e512161ce8aaa889b192c1d291c28343060c0d0810d1b1506be05a81ae88933ea408682bc879f37948d7862887072a2c41a8a8e864727ec4338a0085ab30ec0f28b3e854f12b465c42998bca28f212fc7c907b242e47bb425d84ba32d41ac835d193509761ad835d1915088644581e5120d08562c48edc83cf1a2c80841898dd2490c1fa411386be32ea000c0730001024e28282d4801f1fa43de4001861a0004971935900020c34330809302262214244830d0002044c1c1833702de079c007900b053e195c325865504fa121419191df0756097463841138cc20c340498f230002003c137826d014a0aa48cb88b103ce15dc0c4811311421624288829e822712740f386611e4623449ca829f0cae192c13e8bc3090a52f4179919924861204089418980020a9a049c001061a0e0c6c388d30706024c0c581891082198410a82211bf234ac000800f11a20c34330832d248216248dc837d05e5024e186800101263c1c1c14093865a0aa41868001053e0a0432a864b0cae0e0c8228de1001e21449c592b911a204fc13881e723320944242825f24fa0a64058818f0baa48940498ef301a70df450440938b06024c0698f450672376426d4299a7ee0a621c1c00111ba38021b8c6910d161a3c01794e91b9d0ce68b991630d5245ba153ce0111ae09fc3924299987a402c1d5426b874e0bba12fc8211e6d09364ea819f142508ee66b8da083cf51bc9d641dba11e48c47c44001866a00020b5c6cf077214da06bca3906ba2892030c24d0005016e2bb88b080030bac172800f00b6035c030868d0c9a4b9430586b90c7a0cac017856d02d6062c6a2953f289a35b435b80010c1905ae20086ff0a6e1a3c34682f321be0ee43188d0d0d9d018606b80b10656035c02d829902420bac172800f0cc20e0c86f806124aa05b48768e3d04b602d433b82f31c4221444208f5904d6350409f8049233252e4228858d0e0a1134224406185d60e0c86f832b01ae016c14c812105ca003c273866100c221442b288410b0616341b88f59275a1abc11d816b009a01240f3864103b6114460c84f708f201e42008d8924fa02dc2e98543046a097c0f082a7021a290465d8e7914750a9e849908b02b611843a9416b9d1a0ce40f3816b12c908ee7af8f3f1d823e1c76f8bbd1f1608ec0618159018e1184471935680c30bac1c190df01ae016c172800f23660dc41e7806110823d64153801f009a3a32153d3ad0656139c2218585086e2efc0a082a707a245fc0dd91b6879f0bac86f832b05ca3d7c7608f8910823d649d68edf177a04444f143839efe035a153cf89237e47cc8c792132436438c88580bf08ce1f3a06bc00f10a20cac06b82a70d1e1934466802e854f016c06b818f001e214414c82eb061a198444282a70706162469585b70b6632144b281e6870732141bec7bd0ff6007e25d801f07b60f3c1ea8f66854f163492084a70b6e11cc64280e5a49e4834937838281af0cac17580d70d1e1a2c29b802f2852437a06bc05b001e21441c2829902420bac172866101ca0a9c86f837103ce12ec27e858909ee34ac9358605162a13fc0c4821d005a340472a80d7177e4b821b8c2f31c7a0dc2153c32b02420bac1728f4920160a9c17986272371039602d800f10a20e149a7832b05d60b9418686610b1a490407290df06fa129c9d68bf908e63d6476d821d05e60e0c38240e58cc20c34920858b0b1a016c0078851070a4d3c19582eb05ca127488b862124c234f47ac81411db60bcca2688d901ca0f3c1ed85eb105e3392072c38501ca28ec5208a2727661baa072c0670a42039465c48d98e0a17ac51d8ac319aa30ec7748cb48e0b46fc88591a723e6423c00090088c833b5c76f44db91b22f1a226c5211975112652086eb07a203921b8ca0701da317c06f8a94857f446c320802c8307249c49a907480b70c3402d818301621944150418380b60c3417582a11d1246b433086510caa316ca278f331bea07fc8338c8480bf3aac0d88eac80b70bac172800f09ce) (ReplayFast.packedGroup 6 0x313c00d8c4a874f067c07a900e8703534c1d642cf971a0eb2164cfed1d320f047f842c780a601647a34287a13e3d3a12cd519136d08963248dc48443459c235916e839b15742a9412f844225fa08ec0110046217c23a402d85b604bc01690bd10fd00b69ac802c81a719840f3409d83ea05da016c225005a4f1416d84891be900b60e682db013a234474682250c0200b48e4818d091240746b7865d0b36214414384c1074e366471081a501a6173445f40d385b623440e68e8d0c021974069858924ed034e7b0863c813b073416d8d951d1a00b433c82250c02166c2dc915723920634167830f203a197412c93f30a82027436f8af90592047492080d284b30694300859b0b720c3c32e81e71bf23d8c669834f094200ba04ec6010cba159404e930b24ed00b611282db1dae1974300859d1ade4074244849307020964192802d0b7213041a0834310a219ec3dd8e6f24ee0b1c28b857b0a251eee1878337005e2bdc91e8589280916761128ed70c02197416d901d1b2a12242ce82db1b2a3b3a2cecdf90aef412430a86e0860b0dec1b5830510c1130e7578a18850f233c0168b9925ca0a1a192c65d0ca619342ce832489430c3c196935289270c3c3dd9118870335bc1878601031a17042dd91190096191c6ce946a813b180400a818d013a2f52192c67b119e24040164305820209644ac81a885a3194c6be889284b319ec6f04225844a3b5c12c82d10a660c1425291f0860b3c940d183a50cba4d7466e8be310c10b4612c8225217a3b5c16d88511ec20c146889227258201341c385651efe17fc2cd865d070201d41b78e590c7a253c5cc83250346500a12cc2250cf23b5c16d83051a223b2c9138c3112ea50cc430422584b2089442890bd1ec23a4476b82d1014a2ba452282e3259a2e0a168c5f90cba159425184a112f211544438073126218f4a5c8af7261d089685e82db1d2209644288ed71ec2089457480a5148a2b3c17180951705089632e85650bfe25e41128533093e29a41ba8ed91ada163c04f8577002e52e2112c5ff0cba15944bc867b00e6221c31e92e1290a1a841438897044a229c1688f94850f0a1c26142599dae42f412c8df50bf23d84748849315d202945228dcd04da0cb44a48db90afe162446e93f31f1d373641793f30a8201cc08e905b020a082c6189038892717e47b085650946124c22a93f30a8201cc378908920fe3af41e08dcc84b3158c76b83050ace09644a4c5f90cba2bdc345894884b30c142b182db1dba12742c680b709be52ec12c4edd9ae23b5e0e690bd1d19369e6d39499075a0d2c2a94a9995de2a62767c5411ec24fcc7674ae995d226da54cc49f14d217fc1ba8a9924a13b3e824861521212ba650c8f61014a43644cf44a189420dd47e4921f07423e72249c5f90cba128457783751f923eac25793330ca61934323938b15d2124a168cd4105a13b2e33c92271a22455c026949e8ffb1ff47a1425f84be483a757c2e317053a4657182e3136d3a365d582e3147539e631f93e70b712e9e5d386829cdf07bc31e41c5892e4d6a0dcc1b9038939661b78381119d384616d8d269a5f546c05b41cda6b2073243fc8b905c620da3b4c6a5260d1ca694e8150841f2b340718cb883a732dc0718ac883a32c9c0718a56839b074416d83051a5e083c80a85eb039a074c5718b77127e091490c8b650b2a4b6c39587290f421da46e985f706aa10048638afd11bd083e18282db091234bc10781d115c605f42d281931c21083e16d887f03a234bc536856315c60c1412292190b2a209c3e187cd0ed21cbc2fb820f080202545c18e518bf641f2697c30503a20b6c697901505c605fc2f385eb03a626dc51f8a090cf210c452089f725b61cac39b87a1208e374c1aa90c71ec121ce25288729a5f0c1416d848903a20b6c17189b7127e34bc4fb4e119ec240f2182c1d11be90b3e1878283060a368c18d86791bf60b3a6facbb705c6290a6e6cb7711470b8c504482d9146091233ac17f02fa2b520e8c6751b99072e522813b041641420e2d02d03a23aaa0dcc1c503963aba0d9c1b3105a06e477d41b3838a06cc0e58f0e9bcb05f40bf89a09a5f2904697899e927f10c433d893e9bc30a1ca314dd99ca2107a12ac22f0466059c12a4dcf8aea10544184dc98a764a526e2c6530cae25a249bc35d16f122d699d8d0c8cd719ac2f289371b3622d2439c8a529350e26439838909c134be0c08d2e914712ac28d88a29b7302dc24e82709b430e4c8a344c389863f8a182c31b0609367618d92489b270fb48f24ba7974e1ae26c7c64526353626015935e9adb105c2b08d9286e70dcc86348ad915a31ba6a2c1791d9d350e0f980b6907f128c41f85650bf618b422a8415116134be771882495af1fe456b4d158b2a0912686c35f09a9335e09894b4992b181ca234323a46a0c8a443cbbf1b12221a638c1811779316e00880b698a3350c0c943178bce0c5a616c83f25112d8e2af8d8e953b0b7492d497b84f625ea0bbc5a302ed1c9e2fc87269503345495544e3a4ae4bf4022801518a21a4c32882a10d22193c02384e31aae253434681ff1b72371434580170d1e2d8c20f8dc91a5e10a49728d9d028e2a740f28a8085a70a1c1694c1b88f64b4a60ccc9525c12b860ab8eca850b0a145704bd985da3bda282c4b9240614146a44bc38c0e)))) (q (q (ReplayFast.packedGroup 6 0x8c0c8859104ba0e148848f6102fe40ca3decb7718f6314c54a8c5f02fe285464145918b1e1a6c3188335249906860d087fe87eb221c88041918b1e1a6c6b083572212008c2c7855d0d3634443038cfd0b760d5403a87e90b224d143de887b16ee314c54a8c5f18e6320c0718a6b09a9008e2c7802303221a6c0f6825107fe316c92b419189020fd2011d05d0b1e1a6c0f683571846008c128950d06821f1c05b88c9066a4274003887f2252222a011c90b121a01349be83fd04a2120405b909d00460642486d37d07fd242e2c7869b03d9227616e82e113851c5616e8b9c8d73153c6d546b39b9614fc981849f0b01115e22481cb8396115a121c07d048511b60e88ae2828700d4a68817f15c5019692b808e806b534459f4025802e0094346924b006a01940a1802f1efa477c4a9868f0c55050e00b8029005610040a1416ba9b21c9419b4065806a005c9258029005601947be87150287243c0b586fe80cb005c92580650d721acc0de853680cb00d400b924b0d1600a401593b10e4a53640d386b70d7201942b6802f016a096c98c840124fa243c95b8d3d0dc21bfc97386cf0c16108c02c846d1aa60554922860c806b0adc00b924b0c8a00d435d86fb113900d6486801724961a3401589130d6600d4488890a806b005c925802b121a244c359868b0c9a191448e8329006a3df438a856d0d6e49f437f82f10bbe1724137814303ca2c2a48ec90d002e492c0de86b892271a3c3929461034d24463268645033a06f46cc85df1d8a1ae2486c0171e51242e5dc819f182509ae012826b057d21c6000802d256a13de16e82e3005a274a15bcc85152600045ba90bd17a209d415b8a0709ee216c399873f1c6212d2411c59501c60a5439986b5095612d239ac4b10ad62ae215bc735217a2f4418a8c1506263dec0948a93056e31e40008b75153a1cec3888a0701ba052a39ac2b718f242f45e8800116ea2a7439c878503c21da464042b7940e0adc0008b74856f0adc27bc02d05be2f4215bc4f718ba0adc46881e3104642f45e844f79fce0ade17482b7096b372c0f1438784ea067c25a8788856f2f4450380f5070e31f4334800116ea09d416d84f7033e0ada27bca0717a200045ba87410e6a216c549438797a200045ba82db0ce213dc6b48dcb03c6455c0ce8a070cd209d407a82b70e822c641c344f79b96000427b86012582212e2cd86711636495405a825b07524cba27bc1790ce21b0c2cd800116ea23b44578355009a0d0427b8b99163513de3618519123a212c27b8a0718ba2e040708e1b18290e1e8c58c5c83c7078c0008b6a85132a24773420d85da3b9a0f1c387160e2f1c0f18c6502f6083460693870e661cfc2598289179512ce18a890a841b0e1c5468c69041a318c2fc865d12f212cc2b28b07151a312c402c0a521b112ce06e89fc870f31ac634820d18c617e40f18c65217a2f2ca818f49033e4074359858b156908360bf8bc7041a30340f18c6506df164c9c382bd8e721db42f385aa841b078c632859318ce18240bf85e70b561f243e181e10ece173c6d18bca83c731a463381e3041a318c635867100021bd4137918b16d614647bf8c5513fa05fc62580e110b1078e1068c6303c6181c583800116d606041448bcb04ea31ac3388bc724da1ce43c28c6918ce4cdc9f2835508022bf48c58c4b1eaa3152106c20d051342f4635420d98d2078c3099227051235bc0d3820d22ad0a265e58d1102f2319c91385f9160e0a246068e1d0e9a104496d82611ae231ac68588ae8513078c6889227009a18442cd865d12261a3415e836f05110af66889227009a0af41c3800125810af63468d11244e01340f185f90c22166c32e891328be0a2614483a9100a1964106c67118d5078e63590bd000231a40f192270bf23444026944721ce46520f1c00118d231ac37a8c6318d62f2c3348b6b02fe319c2ca8275178e24444869447160e064c93692df0e721ccc99b84110e8e1ad470e8c0d0d1a0c1c54682bd041a084c0f1803d012a12cc6258c610ac24c4215ec26103aa18ac31785fb014a21c41f9816d05792f1e01682dd17952e6692a80b51849026e0bd809a8b43168478283d7077a3c0a5c6c51f279d2c8622f8490806300c40344acb94fa2bcc3c38bdc8daf17e456586291c8611f486d86d71ae253a42fc865d0aba2bda475cb2111d63de40de8f1691d707544754b21a3763cec0e1915c95f30c544fb4a8980020bb2534ca6903aa070c8ad4a699e7206f4789495998fe18246414949a36a45d40dd8f5a9263194434982a092032c840bd8b8891eb01341bb8e4491bb079496d8d25260d10ce1af8ef502f23d24a2383b1173e121c30381e101124c1c68b8432889f1bc48d793e7089d11d632e8474917f26dc0f289f6912f224c9db89509127117421287d28fe30ed47ee429b8dda4bb4277846b11ea200a0d0c1a10536224c0d887f109da3b22449cf0309da3b1a14dc29b038e06ec84d44538236114c08a900e8343068427690a321563b32443d0731f751eee00f93e70f7917364d689a7080e26ca2ced3ff0a83405c08d81111da1145e07681db0a2e044408d8ecd037a3b2228bcf191e3a06f479e41db83b6044408d8ede8a2705b48aa822889831384324918a894305043e244938bfe358223ac5ff245506863f89126803706845e38a891892) (q (ReplayFast.packedGroup 6 0x12bc73442638116301441c93368427338c0488c7f06ba1224a2382db0c0e4cdc6a2930683a7026c65b8ce319d20244675812d0fba20a2096c0910bfa16540458c0504f21e840968bb10cd21ebc2568cdb219a10cc64f412d8e6e022c54e8c04813733ac674809104de17f47c88cdb0136327ca1484070cbe37e401786db08064bca04dc80f0123022c602812d176209d404d8ce327d633a42ca809103a6098c14a8c9f0e721e1471a8cea812333a4096809b19c64fac5a0808b180a2ec42b1821306e631fc4288ccd04da336c0488c410f163dc482486150cfa1fac8a8426d8b2a19bc258931d26561f7471a8f6a8427026c6718ce90b2a04b49f58b411592327c04a821319b6101c9b4835506b6431c63f421396822b2464f80950ac6026c6718ce90b2a04b49f5808b180a2ec442884b9199a1c84552872b0cfa4dcc10987eb04c228fc08480f512b5098e2118cb703a639a414a93630e7608be2d782018f1a4a120fec71102a1026e04d8cdb0cba04b45d88ac90116301451f80dd05be07f42b285ff12f251b462041fd959204b45d88a3f01ba08045a0409b825a2ec45648b4101163014674809b188228fc42d87330e8e387204dc55d0d160c1c04d412d947e00040968ccd0f7a338c2978cb71592037c5a0830d03fa1a3423a8201900a327a0fec001025a33343de8ce30a5e32dc0458c051592310451f80df040207f466d42018a6646642b984bf1ada2f94242911e83fb04c467b92a8825b2d040458c05025a310413c8315147e0b8471887410e923874674412da08a022c6028a3f01ea0b6c2738ac919d604b465b94db01be048c70c412d80021c9c3de8ce2825709e470e83150e961d0c718409b914233aa048cb4103ca12e42ca93eb154a1d2c3ee88ad240d022e564808b193e04ac04d873b0e2202443c38b4082572b249ac8bb101ba28fa04dc091168218ec6209359176209dc0168b22812333ac31d8c4126b22ec4564802d147e03749c8873b0e22052c094813119b63e4465b8e8523323332045c26d0d3e18ec6208ce9045e2d040f28ac926b22ec410081fd005a026c0bd94251c7233ac1318265251e1ce439985950b3204c4095812d08221e143a38ce319b608442fa9541082e390404881472756022c82a426d8c763104674822f16822b249ac8bb1040200b40f2817b1c724a3c2ca813119c6336c3458474845f2b249ac8bb103fa180c675830f0c763104016826f076208bc0bc8a3f01124e1c06e8728840333a4303904904022d04251886c840318ec620802d03ca05ec9c387330d4a3e120fecce90c763104016897703c24d645d88ceb03fa0c4c18f92c71176125c3a5874d10da1cdc3c2860727224c1c0e9856719c507f6675863b26b22ec40f08ac9188200b40fe8a3f01ba4e44399874719e204c466d8e6b01fa20fa0fecceb0bf607f41368257271107f667585fb0c764d645d892f1159225dc0fe82011c9e0c3c1378015004e00ac0b382d9046628fc082849724ae22f406e886d0c7a30cc53887ef08ea15947238fa48c7700b49aa880d0c764d645d88ceb19d20c1c3468f23193e28fc09483070d1a2b2406e814b0e1a1c2439b929305220a5c31b87e9245204f466d480d9856368c9aa83070d1a37ec6ce82e517621fa41728bb1147e4d54094802d1592201e06e93a3052d1fa60bd817f1682338c30b8eea8f7b2b240008b41147e201c64f87bd0fd1201e1c78cea8fd328fc0be80010846025467587e9196e39a484280df199a20344b384ad19b51fa621190c719d20d542ca85af26d21f2c203871119b605340948b628f7b14e42998cb7210a33322c8c02d13b2000444e44d795de2aa21bec37d0002008a1bec58f0d36135c318401fa8760cda007d10906ae0ecc0078073003d003e1d9837d1a2201cc0078cfc86fb008c1d9910906ae01bc0c7837c803f0ecc1c2801e89af008c2c7869f213a0cd4a86848111624a6415442319c92163a0c8c19114b621bc5b4419192e22a2c06e89fa804716440c88179004644241ab82310b4a097426b87bd153e322c5248ca08f7b135c8848357004608c42d2825d032205e47b087bd0fd2343431993630b5d1fa63f487cd0e7a0a5c14a802d04ea2fa23f4cdd319711ef63cf87a30eda1cf46bf44d7846206440bc858f0aba44241ab8ba317062e4426b84ad116a0912118c1910046163c2ae910906ae08c45d58a6d17462e0c5c88b77095a0d6426b8d5d0fd22b8a26bd1091ec108c6884819102f2008c2c7855d06ae08c47b0819102f2008c8848357100e0d5c01184d7032205e43de8c53152a228c14b873b0e220544044842b124e419419586d68f7b0d5c884858f0aba008c26b887b03220d643de87a31e86148450c487b995e324c1ac8c7289af0644011858f0aba442443d8caf157a31cc07187bd0f46135c2908a3690f744240c8802306ae3d840bc87bd0f465174403caad18be54dc14b873b0e22054443387e9831a01bc1be47bd82f21cf414b8295005a09d49f8423184ba2b0c66a8cb5095a038c26a87a30e7a0a5c14a802d04ea300a0c8c0230b1e157434f869b22120d5c30381910b2209743de8ac319362eac66a8cb5095a038c40684d51aba02243cf8b3f04621e140f0922f19c91ef61ab91090b1e008c0c885910f7a09742ae86070fd22e8c5c185eb100e09123f4c3572212) (ReplayFast.packedGroup 6 0x34041d986f109ce11e421a843d22d63f3405e846107ae42b403a833a87af01e48218005018e056c6db8235048d0d8e788813707660d0c23c8df10de104de1d986f129fa45b41eb916b246e153c8cc406da086051c06486c50d8e01b49a58363026d11ae82190eb028e3c4405c800522ca24940b1846322d50d8e821814702ae05548b7916308f62314460836287df0d0c02383ef10990c862a1923682bb11c4043858d048e08d4235815d02b6458c85680cd027e0c849d6446ba2da01e4238808708d602ec8ac895f118245cc24dc6a922c511ae274846b00b24cc43a9932d0a86340c91b916488b7410c0a3845b08c716348b6445ba0860324235800509d215c42a1923722ca340c7cc87f2883b1074533841d068245ac82180051e2200cc06084630752116c8b883d987b223f2231d16b1e2203048218033000a0ecc03491710d9a001c3b0849108b6118c05b917304a2234a242c58322dd107620e916522d6160c8b78461090a3c44246c3eb00e51216002803708661b348b487610fa6108c6804447823e234a219c0372812224a20ed16522da410c2668005249a289a1e1c0751e210d8e8a98b6122b10cee8b58f1107ae1a1427f916c85a716148b742cd9b6602e447c42319e220014118424b9e22001436482319b663f34469938b11ad089e9eb917083d711440f5933884270f0c8b84021878a13b43808db2800b00847888213000a088e2c6916a804300148b583f300e645b4002916b257a459482184cd0b0a45bc1d983e922ce13a4681876f0e62148a002c00500424bf4788402180421624109c21322d90086010916708be00142438ddb1bba00f478886850182088c052809f2086108c009804b021a122c8b290ad0f2a0cec47942239bba376c002803d044e49dc1118e74807b100c8c193388043001497e90431e2200848b283cd0182043408d90ad22da13fc08294a1005243ac01e89ed2932384c8b7916922e615142128951276e08c201ecf11021a42b408d916d09fe04240109165020a00f4002808107460b4c04bc8c111a500f6a5090eb0de20b348b4847f22de151444b40219bb637741a09043021a046c856916d09fe0f8c93d8109294208943788eb922de43ac2ad91690a8a45c41ec86fb18e5001600290ad004245b40889042804300f48b28005215a1b94788810d208500161b18097083a10cc00284870d0a410c7e694a121d6051c082802105be00e40849171049645a422385c50bba365463f44338766001404b90431f9a5284875814706c6041401082df007245c41259169088e17142ee87b70115092e2138270800b025c8218fcd294243ac0a38105018a00f48b2800507c60f94242916c800b2eec378916f000a45a204bc03d22ca10cc9d680132086025c27f916d0236292c78840979f9a10cc1b193ad00420b7c05e916700b2410c01c8bf921d6051c9d680c50052004c013832d22c6055457f915304962dfc04b448582363c42223c25128cd10ce82188d110a2105e9ac8f6087230f648b84363a2e200f48b28d1f27f909c605e88fb013100f601e83b3079a01cc788403d9f9a10ac1aa8487007a0d8c138832d072109c616f8f11085609c41018b470db21d843e94271865a458c16f8f1100a610ac05e80790fa61e4c3c88d83082e09c411a824b04a21dec36a915322e605640aa916f11ce42b4875948722d1105e19982df017a01e42438ddb1bba22c41ea917304921dec36a815902aa45bc85690eb0aea4cf21eac9170c4616241be4391a2c6020c04280872a9243ac8a9845105e223a21b1c03d1e222eb48ac403d9f9a495c0088013008a443c82191710b4e01cc891842b007a0b7c1b1839122ce1d8c1f58365099a45b21c8c42b017a133a1b1c42b007a0e4419d87e506c617143af891725da45bc72b84ef09ce0c7e08290ac85bf118c2309173122e45ba0fcc42b0eb1025e03c81f929ae080c8b9809704924eea136c58322d9098e372916c8463118c24642159cfe45a2109c11b208508361ea917083a73c448b383c722e106d61e99170831713ec856412d9af635e435040f1892e111a055c5db0bbe1204934400b80160c3c23a409ba07a3b040da904c801719346f392e50d161a34300916129ea44942dc817903160d541ba809b271602ac2228e5b1ae21b7429b82b7077e0f5436886df24f6002c6568c351576461c5d0409ba4961a2c32686450a6e3f7c200927d086a52e437f86dd08fa0efc31485d906a61b82048d4550d41022e67589770122026c620808b1e92511c23b88e08117024467580f101160832078c09101e217f467540f181e2338c04d8c41012204b410981d302f23a22109c27d0cc21a34187826f248218b47cb8483042a08c2096c091013631040008977063a04b467541d3a996026c62091b919d241240f087c881e3026c62080910cc2310c0788cea81370244187809b0c0233ac0e98bb1031603c4a1c41d38122026c300865d061e098c0458c0519d6024404d82dd062a2b24300865d0262074c98b8cb702f21c9c6fc8b9f1cb652d20e9cac90116301416e8fd8825b126c7a4409b99d6074c04d8cb719d2338c096874b1002084c5d886610116301418a8669012217f418794e7270217bc355854504c7079c66d421399c633a404d8cb7025a1f740458c0504f2084c0bf809104de022c602827904c6))) (q (ReplayFast.packedGroup 6 0xe63b793c124e21b34053943e804342b4018916b22ce00e47e6858522de056c0108f110dca45b42769043001245a4002943f0dee4f041099488804300248b480050b1a00848b640398062547c8b54031884600248b48427084a3f346119164801300e42c6808722d600248b38479016e0014043916b008e00c4004916708f2526402a90ad0086459478880370d92030402988d305be093c46491631bde454a02ac109088e5192004c005008645940188f11006e1b343b086c90182014c02380091f9a00e402a90ad020a528400990eb00f601ac0ab848480d7117c0219165010e4cc411a80b708fa45cc121823d22a61fc48ac84231bd1015601c804700aa0014021916500623c4401b86c50dda200c2424055a0860314063831e808f010c8b28005008e1b1401b80311e21011e273804322ca00e497686ed1cae459c27c826322dd00c600492fd1f9900260219165007200242738031008e459c1f9916b017a10ac72b845f076a491a023c031091a00e2018c0090112010c8b28039000a3c4405c803109f245bc13192710d96089a018cf1109ce010c8b28039208600148b3888300621b1497686ed11ee02a4110943f0315002601c80432086011c875814700120fcc2354047808e00e4a5090ad0b0645bc0ad9043018e015403c804322ca00148b580bd00d611848b384790de2091c1d983eb046a4c34118406b876a117c025c80309de1bdc9e088f6808700e4821800500863f34125836322ce011c8b58009017a051c87586e51e221a1401886c5294242b414d8484808f163401c4043809610f405040398192011c7e68039008601b48b7916d208600140508439087a53548b5916507921334035852509ce1072035d0430f561bb469b806a8193011c7e68039008601b48b7916d2086459c27480a1084610e421e916b22ca395ca919482807301b48b780471f9a45b42008f11007203348b5815d22ce0f142749043000a547c8b284cd068501ae03590ac80db07e40238fcd00da110421f8ddb1bba49da036d043008e3f340fc843d22ca10e48b5842300da43ac064809f208645b426680410792001402180491e22443c01b86c70e5a19941b2817f01d107e60fc80171b6907e6023816381423f3209bcc231f9901b610f80471f9a1004036916b019a15a4201843f0b1d033678880c1007101b60238fcd08e210e405080170835011e8b68087208600140238f11017203348b383c51b6604dc875814702c601b4004832122c904de200804703f245bc788916d019a459c1e2948704190336200804703f245bc788916d019a2a9c87540cd869202e4821814702c60b3409b9164808f011c066827187d201ca066c04708f245b4821916b0012051c87580cd215a09c4553916e84e302f423084eb07ad011e8b69167008e45941f7916b077a09c2023d16722da0e4402390ad076e0cea023d16d208600149258013008e04148b28d3310f10e468b3916d208600141d9827107de4594266858522de13a41a1c7d71a050cee8b39043099a0014276833b1cba02a4a1f86f70eb6149a19dc4cd0fad09c68b3916d208600240a390eb019a08368568005041a087e8b7854f1a3a00a4933420d89da0a6c3d58528819b521c06686170b1d07e678880b9007105766ed843902ba0fa48b88f11017e456410f88da82bb10e4921834908f2354c87e81e7061e029201cd16d22d2410c7888033000a00e48b5846111fd00e68b690431e22001401c849f086a53548b280e787a2026626689fa807311c47888099246e353c01c8b3911a6235c1f0821f22ce3f340ae845b21d502668b69043006600148b283d100d21b149768d031a02459a01cc343094a43f43ec83850b6a235a004d16b017a410c01c8005013245b407391650792133443a81f90da6002476a40e7813245b48b590430072039c8b4842708ba083413840e781ce0d0404c916d22d6410c01c8005026e0cec8b7846104e223fc2118f112486011c1f2881c8677039c09b8341059a299c78842cd810e410c01c80051b660b3421192430d72150c03690ea81cf0264821803922d6459c22f916d000a23fc68f8f10813345ac821803906760e4404c916701ce1b948b240e788be0e5204cc0bd208600e400283eb09f213fc8b790ad04c6031c377934b0cca21d404c80e722ca108c26580470ff50e4619d916b017a410c01c839122ce0fac3789169084e117404c86d90ec2123a1c8d16b208600e422f839122ca0e5621583b504e10e46372833ba2d602f48218039000a3c444929165067636cc16686cd084e1d848b4824b06c62c848b3436387c61bc219dd16b07223c42131d043000a139c27f93c72159092e1a184e7010e001403c826307660f8c1f883ed22ce3c44163916b22e203046d9845f04961b143ca92ed072a0e6400485c5067611f485684fb22de11eca32426389ce410c0028263026e53f427f916f215a056ca1f92710d9636cc3728f1084c7088c1e184e70686459c13180bd000a410c01c80690d9a1d8422f86c525da0e54004833b215a13ec8b7805900f2021c1b1847d016e11ee4a982350daa458a1b1d16708be139c0029043007202f403486c525da0e642e2917086770014731927108be2dcc40190eb22de507435c4263890e459c1de82630d0904de1d9833b026e0f0a19dc3b322de0cec03a83628677) (q (ReplayFast.packedGroup 6 0x3f9c3db800105c2031c4a380b905c62d545a785e90726019c84183811d81031e06f80dd169902e6000802d1b7902be01689cf05ba2792054c5510e2d029e18381f3063a0c0204ccf7f012e1a3432289bb1b0a1bec18a8073065215b204bcf7f0cb615942fd8af68127273c2b282db0bf6196c37d8f7f0c8a2bda03bc8ed239222bc02687fa80db23b4034c3e3115d015e07a838680ab140c7d0403982fa2b6a018c9af02f6271a010c05700aa00b400282ad1e4a022c2e485c7004200c435d867b0072197446981c31e8e3d4c1d08069060a187430c89751de20ffa034c67b02d2024c9354057805a4d64156852f1ec241aa010c055005a0014152803109ce020c04280770102021c0038ff31ea246848ee9105017208fc010806d219647a40a980cb1f7100861d9803100aa3c940168069000a021400391a1047e3d440408ff30172020c882808723ba015c273806d0042142457091e680db02bc05680551e4a187a034c087000e47740408ff3015e02144b788d31eae187430c8421084e478202ac0390062139c1d9816500aa170c1d28d1b054a00b41638069010602140408087000e3fcc7a891a123ba475c88280b9296211943b7932d24e203fc86582cb238e01ae0aa824080d3197402a859b0072059468d8031005a1aeca03886127b5015601c90ed1be602b40b28305258a37dc02a8ef70b71015601c90ed005a37cc056935902ca37ec6fb82ad0b660c94024818d0a5e015465d8bb714862d140708a4520a6081c82b4055a82618aa01ccfc9007233f41bd8d1106d617e401884a51b4a4db4a899322809706e48179057038e3ac201cc03900622212023c94f000500fe0478171008500e61569049006200e430a804280730ab401f8039006230f430e8e4b0bc1010e02180471f1a071c8a8404783aa07247854043a3823d040e79130807f0ab401886011ade0c3ca7a859b2232412430a85e08073021404080370c023f0201bc007010202147038205111500c668f937d0b821a6c38d8fc91cda53ac156869d0b7a167c32a803105b6495c0098f3306560cd401c8f61006d00e600981ff259e00e201bc65505fa072c09f8ae3164e295c58094951fb22cda018c03726fa0ab40188d1f0b7a170432a869d053a37d201ccbbf094100c69be80311a3e16f42e08d690b3e214ca168ef680634df415680311a3e170434d871b1e663d8481781b720d500de9be8cfd06f6495a019cc0905c2290a010c5cb256100265208cb901be2b32002c005084600e48b28021006e0f848b58009007e45a2002c00500623c4401b83b3208600cc010803922ca0f848b580c100d21b343b08009042900e601b83b3006200e436382308073410c01c916d099a00c4788800922d20cf401b8033076645c40e7910f0e5a0d842118429269e3f3201cc03700623c44010800922d200141f383e322d610cc8b2403780623c4401c9165036a011c8b78043007245940188f1100420014025826324e21b2c01b82228097010c01c9165208600148b68d330131011e021803922ca00c478880212086001427c850122da13840734043808e45ac025804305a5012e01c9165006206d47884043806208c40f1800922d2119c021803922ca0cf4362875d0ad61032021c02100860ea400b803922ca00248b484230852058a023c00922d200e48b280311e2200142194043807245940188f11004200248b4800508e610cc8b5403980420d0401c84e707522c3401888d322e6008423f916f065a126a01ec30f1dd500e60188f1122e200e48b5803d215a547c7e6804307b6118a021d043018e00c478880051b661b1437680f902b60b4a01ec02122e2001c0188bbb007a0ce44af88d2807b00842399171000e00c404b4039a2e2410c0188f11006600248b4800508ba03041ec40318042299c01c916d006245ac0049169208600148b28041067a0f2421284cd06c21d94398852a80731234010403184e20086010916b0062459c00491691bb6377401c803d1f9a02f42139521077e45c201ec403007a112c8724039804245ac004916922ce1194788868500850086010858d0b0a162c8b78039001245a4821800502124eb45fc8d2d177e033c8758d270a8a259201cc58d0042376c6ee803926b216344a5858b208634b47b040318062139c0108ddb1bba042401cc2250071010e00491692086001401980c1086601a48b286cd0ec2122c211803f884e04da01cceef2086042494a84168063139c010800922d2410c00281052942004c06880cf0b0643ac693916f0ab6163492b85450d0a27fc4ca8539138900868b390ad006200e401090ad001245a48b38047291200fc3778d831b82150c021916f0a8a43ac1d98d3f0281010e8b3800922d242b40108047291216142c1916b077a45b201fc00922d2459c8568021008e52241d9833f08ca00e482180c700b201fc00280fb10062dcca8e82a522de43ac8b1806f221e00fc021840f0efe00340b08c3f22a5010e04188b30012010a023d043018e00248b4833f08ca00143b5876f1b0649c420780fb10062dcca8e82a522de43ac8b180831166010e61f887c807342b48b3800922d2410c0028f110066010c0e980392911010e8569167006313bc8b784ed04d9008682190ad018e00248b4916708ca0014211803122d600848b284291f9a100c441804b05a5) (ReplayFast.packedGroup 6 0x4c149a89070823b44ac4e74119939e1bd408c853b138104664e389cf0dea19c429a8d85138626f42f5882c821f271c4e782ad137a41c43e187670bca14d494a89b90b9e0912081c56509e103fe2f58fe0812300b4048824481f70aec08340f9832223541c9950a81e327fc502840713f103a671881e2819720845204097a88a16ea048c2dd180d021e04b92c115e9008e01185f90122163431885890cba0cb457b86d7005d008e04385f90122163431493330c621624011865d15ee4e2c06581c4810f17e4048858d0c62162432e8086812317e432e80910b0a15fc4528631010f021c0818af6812317e4078858b0cba0d5c55f80910d26521407440918bf21974920809103b2040c31540f186fa18a2074c3310bf21a7c2c784a5093a008c32e806f066600044bc862b01d254bc05b825b11a503a624485f91862229c16b81652826047449c40cb865a00bc23e94e8804717e40118d610b1a18c432e944f0c9a476a04bcaf524760d342df4023812e0cd404b85f9065a0ccc04894190c52008ca1c4097812e20bc00085f90cba0cac19881e7012218b401188a10c9a00bc2df834f087a4c3c60e40918cba17e40f384a3093a162c0484097905e000405780731a22022c2fc865d012e18b4251849d0b0a162c4bc86bb007a5214a288b351cea37ec065940f12b21afc0339526819746c489e81c71ea5025e4178073012e096c73a40979a2220bc03980971f6239d204bcd11026a245432e85f9105e000401189790c3e120c987858f090201cc01686bb007a294405280fd012e14b47b0804a812f39d40d48027020a025c0258a0908922c3a04bc229050e0b2493980930892019c6d7911d1661003e2c5857f001e18b2049ca192952267a011c5890afe008a024c0491d11004604980110bf61a2c2b080cb263e064a008c5610126128c5288011094617ec6888415264500462b085fb012e1a2c0658175012617542fd85610021039e0a18dbe8063379401840118022226c1c540d782fa300a065c6611075025e2b08e51012717ec2b0868b0616024c4508e330c1e09bc04b822b03e630cc24b862c812f025c2fd856106161a2c35088a11c66183c04980cb03e6086c07840cb84de190c185860f0bf6433c4599388812f024c18585fb0ac21a2c2a784150d420c2c3218e61118a49e2049c0930ac21a2c18585fb1a52154a049ce3302e9014601689e4806700b416d80b9006627946e587b7249a3f9c37d867113b2274c28c89d70c92191c33189df0726014495292870ad215ac3cf89e313b61dcc3be809313ba17942c983df037e1742049c55d0aa617e486d88cd086a37ac991405186aa0d741ac89dd2a7e2752019c0b905b600cc4cf8dcb0f6e3f9c37d8671132626344c8899900a2265c335899a80a302e4019899f05b61bec02880e90ce20e3c4ce4051817200cc16d899f0f6e263437d86711332372c4c983930cc6191c3248fe71322493428c898f1b620d643cf92a50eda26742b4856b20e226540738996806702e416d80cb0066372c3db924d1fce1bec33885190c92191c331805113f2284c5068a0b0126025c1aa90db142d025e05c89f90726282c9528a170ad215ac2fc8a0f119a0732049ca110bca04e2028c03305b61bec3228565103200cc16d86fb0c8e191492685191fce372c05c8051012609d404b89b5144a28bc4958179030248fc51c40938172024c4e64051911a00ce06580b9005a0b6c50c8565015e0c3414f865100a200ca065c0cb01ae02e416d84891485035e06582db0912032c07482db0df6198c92685190ce23f9c3db8dcb0172108c4388a2f070a03e451e8a3901ae28d41c982990aba369c8fc40f9944a28f406b8393208103a616d86fb0c8e1914338924d0f6e372c05c811929ea18040378ab51cf215742c3857b10e2097c16e94008197108c05c82db019626dc6e587b7249a3f9c37d86711356269428c89a90c92191c33189b11b620e4c1ac879f254a1db42b4856b136a41c44d689af01cf15742fc88cd0aa5032e04a80cb084602e401682dd01ce273c41b8033061a0004708865704fe47b407492331476289c1af80a501f23ffc6288fc481f307040eb8fbd26fa3a4a073c0b905b6372c3db8fe70df619c42c88001084627244e089bd07260d642f480a520024f9c7ff40cb81720b6c0bc82dd02fa032c37d864703e2271ca2789cc819702e416d89cf106e00047008a3b0caa09fc14090f8815f02e405740c99ec2291205cc0b91b960324016944a819302e40008533061a00b416d829f05460a049be93ad1de502e601682db0172032c0738661061a000406482e1053e0a8c328864b0caa0bbc9be8d870bb60e8c1f388d311ca09441ea861a81d300b416d816a81930b6c01680b90192122401940c98172032401682e117ea03a45f48e190f461c4c06f80e7000203e4616803281f300b456540e981ce0b6c000830d0199039e17080b9005a5122065c2e1017200b4a2482db061a000406680cb021e02e400082e1019200b40458bf517d238643cf87a30eda1c4c073909d0065039e5798e0b15962a6460140cb81720b84016830d00020b6c92c80cd0332189c064808b0c422fd45f484ab01be38643cc87a5019613d2066ceff096d032e81285c9201d0326170802d14f902e601682db0f6e000417080b905c6296205cc02d05b6))))) (q (q (q (ReplayFast.packedGroup 6 0x47540bf817b1562293430080731d7a18f429081bf1541009603981e300ce08c492682db252a009475e852117be19b40cf832b02d63ab437190f517820c54610402583c6019c11885e9249a0b6c94a802503b22bac0bd81dd052e008c39c8a1f17d907662b1924d05b64a545f881df052e1ce43b6882503b1077e2b1929502fe07665f681d90079009694a924d0ac6078c03382310bd20b6c0cf827510b60cac8ea873902f205fc38f81df04c20cc410382350c9e1a3c3268025005e13741198d2116ad08d67758215198d081e13a81e30bd2019c0cf91d502f6081c0118b2e8463078c92682eb05b64a545158bef00ce08c42b181e3249a0bac94a8bef05b628ac03392c904632e5c5158ab310b61cec34480dd03c6329c2908126845f05fc1af82930e721cec3b6822e844f045408d900c80bf017c3ff420782fe081a0eec17b052e1ce438f81dd033e2fca0abcb2f17e6055c66342259b12242411642238c122cb2110c3150d81087e8c790b70222413210ac30f2a79084e1558d0707a20f148bc41af875a0ebc01581ae841b037c04c420782f62ca2102c02319d908062c4803c83ff158c428949b096e14e426d84b90af107de5bb80dd1529017e00e845303ee044489d401d803a017c0e381bb205107e658989a70a3a2c420fbc453206900160cf800483e317e42fe8c1883cb03d476941b3809a1fda0c6c02d17e905ae13a936482c727dc0b589ef13ea06344f881630a7e12949e282ad03723d242c089d10066268c031910682c705ac4f7818d13e2179c07880010132058c0bf89e91b3e42043e689eb0e7a234454e82e913a106360b589ef251a4ed404c816301e2372c0bf89e90bd642044f5416382c627bc0b5c02313e9058e4fb80990a76372437a89d113e203fe2c98a9d02fe0af2002c6270009003e00781631366165407885fb134e0d6c07f85a5051a064c6f285eb0b561f2c3c6816b1a0206344d58945177e0e142e6913e831b269c07884e71b6226a429d8eef0dea0d2c1d6416b801e058c4d9859501e217ac1468de50b561f2c3c685a5032617ec4d38dcb135636c44d4853b0dea36844d8416381e2003c6e589ab02c626c41e785e507261694146817f0326451a0b1c00f00660a3407886710dea462c28c89a91bca253449d40ff851a15942b1855d246a269c4c3894d135226b4a2e879f0eda41c44d886f51b9614642e689ab0ad6151a007c65b0b4a0a3407885fd01fe0b6c016894711a216440b582dd04de277c0398393036636241d686d10d7a162400740ffa2560a342fe865b01e20c3c039817f0bd603fc659856509e21aec31e82e926f65404422827713a103fe07885eb0cb617f418781e700e609bc2d29235070a1b3c35e818d02c6263c4ca80ff0a32003a0c6ca0b02c242f44eb416381c605fc14b85ad04021cea078c0f11409025e00088d9012e0672078ca0701e2181ca23818d134a058c0788a090b4a05f43048a030ce2251c16d8001217a02644e98275266e4b0c3a58e1d13ce1a340f2416381e2181c504865b0d3a1a4c34f86091406251c4ab862a81e3058c2fe802303162824000830f013205fc07889e70d1a42f43d389d3131a27ec13a8669104503c6504865b02c60c3c2fe81e70046062c000809902fe13dc13b828f266e1004078835515f9058e011818b0b2a28244d281630002026427b8e3913ce1a3418390bd13a609d40aa9337140619c40f2c65b1e46462c19141d98c9e1ea20e2cfc926fa07120ebc64721dd074e0ce8d68839b00cc0b4418f8a72063a0e2d3b50d6502f605e8dc2838343b428941bf8cbe37e20dcc37d0f5903ee06780fa836b168c52f40ad815a07da0c7c31124bd061e0c78186835309ec22640978d1a166c32e86011ade025c29e82bf050609aa012c68b004a51620cec84b22c24b04300945f00ed0636011818b82e200b45e6800105ba2dba0b8c18b161200045b78c7b217a2f343c4817118221a341838c7b0cb631e40c6818b161200045b7873b1e4631343888c570f062a3a0c6c18d179a372463d418d98f205c46088c770f163134000818b16120a9463d853b151e029437a809518ea064c304819f1b8e3f1c7d88fbc831705c4608868d18f217f463d865b031637e462b418b82e2304463d8a8f000231e42fe868d18ee196c5b7818b179a0c2c57380e30e721cec3c2878d1966079c6268c6d080e4e4c7a1934718e9062e85e8c7a82e305c40008b6e82e331ec0b890bd179905c61468c79062a062c399938702f206343a08749117607841d88170831b062c399938702f20c54334827718f20acc0ce817b125e2c220c5c3150e7e062c0f188a91401062e6e58c7a82e3371c584416ba1da1b8c1d841558bce382c6cd85ce81770c6c773893e808306042ca827703ca4e1c94793370e721ccc02084110f0a1d1c92e92db0be617dc45d80bb028e10a4124846902aa4cfa0b4c27703024e1c39c87330f0a1d1c40a86a5257d058e500817d134905861ad85eb02fe499454e415d8e7e1f0a0abc813153905062e98ab68273348c72f83bb1ca504de06e8a3a826b0dd4279411d852e411c0168bc481af035c57941198e7604a40a4410f852e0a54016827513c902664e6810f139e026485e89b8821f04744e089bf0046271c08c89c9021e270c09a89bd213a00c40c989a1014a26242f38bbc826b) (q (ReplayFast.packedGroup 6 0x18c68f937d21765434252809f02fe28e20d0d295249a00942738109066a01940d0912b03b1071601580171b1206ac92b81a080cb4934175833506564ed401284e7252a196ca4c802f036205ac00b8d8900c905ae9da802509ce05aa02bd24d06564a5401284e702124ed432d8057293200bc0d881c502d705ac6ea810a838b493417580171b12495c02f41b1835a02d41614057a49a0cd494a802509ce04249da804f00ae4bf49a780a11556068202bd12b276a493494a805703820cd401284e702120bac16d81d9173e06840e28063013e2d6407a81ef03610766926802509ce4ed402782eb26fa08920e2d24d252a070401282eb05b62e7c0d08063013e05fc71581b101ea30020d8d0130362403a04fce29018e2354715819f049d015e9268335252a00942738109276a013c17582db014a064c895809f02e238a44a680c711aa19bc02b417195da076412680f502ae13a480d409f8326027c71480c711aa38ac07a819f049e046c853409f95da03d45278a4502ae404c28e820b15b1013e01284e7249a0bac94a804f013205c42b282270212027c97e8d1f29aa12a40d38073276a4c0c24f856903d652640e2885d15da38943ea41c583de38a20d3c1c500e5027e94a924d004a139c2b281090662027c37a81c50bfe11d42278234813f4934175804f01324a5401284e702120cac2ce8331066a05c4113805f02da196c0d393b5046206ac0ee8015013e44ba0d3c1a70d063c8c0ef8b8d1691077e57d82b6834f2bb457d8dc715a9013e02781719cd61b0a027c02509ce013c9da9303093e5434a4c89ed002e0d9c64b404f8492089c94a924d004a139c08482eb05b6092c02780b5092a01cc19a81a102da069c00a809f03be09440bf803115da2bec0b842519c52168407880dd148d077e0bd912f0b4203c2027c24b0492089c94a924d004a139c2b2810905d6196c0ef8073094608d412890f706560cd4198840b088610dc26081a102da013c48f883104b607bc71481cb02fe15ac599425b83de408a128c58503bf092c1248227252a493401284e70aca0424175858f0ad201cc2bc8d8d049a077c714424d82fe21740188aed1c4a2402125c565004a139c378824b0b1e11fc4638d31085d092e01284e70dea46ba124c493044f493417581931862089a11ac6df0d0213b43684227804a139c94a8107249a0714037802509ce17fc2b286f5089e4a5487682eb0cb61b0c6c8864512ae03e647580ed0a2e03e2111c0f5018d087e07881911e323af2103c16d22aa08aa0ecc17b02fe3f4c018416b88fe1f1a0abc193204240e407a8aec80bb223c93640398b5218cc68640258dea493417582db252a0924111803902f243b487d810702ae05ac0cf802501322e541958335049e2ed48138f18804b055c94a924d05b60bac1248223007205e40b5819f26fa43ec08390ed00ba00940ec8335040d009602e924d04460bac01c8193049609240128993145e038c4788a1b06f2130202ec157252a493416d82eb0492088c01c817902d6067c9be90fb020e064c876805d1d5a412c8078739022a1df45148a2f192a0c5a0b5cb4f13b205ac53c8bec82af00e49be8249249a0bac01c8a2b172e2acc06e929521da0cd40764039a52a493416d82eb0492092c0ab8223049a04241958251046a2d3c5bd8b95033e179c12d821f0072097c113810d214d087e94a81c1043d096e5308a45012a2b6c0e0904c846b4a5492682eb0492092c0ab822302120b6c126832b04a20cc419a825b15622fb464680dd033e291404a8b29038208cc6ad869b0469096e0bf85e704b629d40cf824f044e453a12dc5e702fe037481e425195662e5c5f78c8f198a03740bf8a45201a40c404a82af16560704814424f8bce1c72126c099132628ac5068a29145e179c5cf8c711355088e1249295021200943618647049a513c30a9295249a0924a7a8a2f21d20dec125833524ae017c02186e3225e088c595424d80460924517924d252a43b412483350212075e9be851682af00940ab81d70d85055e9268249252a0bac0ab90fb020e0094125824f066a4df412641578492009492682eb05b64a54128806304b6097c19a84af02ae332a12fcb4f172e2b6c8838b9484b74934125830f0c060cd41194251a49a0cd494a824902124a549268025049212bc125824f00be28ba127cfb10dc606ac87691550382104c00a8027145e041c92b912f165d092e0129295049e092c37181ab21da455400a80a10812027a127c6c30c8e43bc052934f29e9092e92692fd05d6092c87d938b269e092494a8107004a09362578517145d017e19a805e8497493497e843a84930ab4012424382fe05ec58b4241813205fc508401d803a1b8c0d581c10632246211fcbf911561452118c6e321ea272c5e0420782363c62012c8c30049031ea9880c714e6038452c41df8b4206420eecad1062a2b4a0edc18308a20932012d24d05b60bac0128099252a27640ed88570e721df411881e30bd2173c51641dba49a00944c982eb0132038c8958a1a804b078c11885e9249a0bac94a8067004a05ac0cf8073252a07640d58027020e076a0eccf1d02220424764416b969e037453a402580e608c492682eb252a00945a7819f03c6019c1958ead1d661b8c87a8bc116bd00960f18067046217a492682db252a009453a819f04ea) (ReplayFast.packedGroup 6 0x232079c38504ba35aa046ca43004628ec2ae809f0132267c0768a191482285451384b90a0a1c6460d808d0b06006a076c56500a2027c04c80ed01f2058c346830708ea28ec08780f309e1043e52080f902c61a34183847514761654076809f0132096408787390f0a38d452140f981f226dc0ab816b81ca28ea0abca41013e073404c40f981da1594028809f01320c3c30181570d16079c01e80f882af267c028809f013228dc0988a83007a49dc07cca3b01e705fc6aa40ed933e290404f809910663d842b38373147603b40b180f9136e0c3c301922d0fde53bc1bf8a372496335a076c09f1ec21e2c5214051813e055c0b880f30c063d84028865f01da058a028c09f013209dc0ab830f01e648b4301856502e229040728a3b0b2a05e44cf8f61103653bc5528355146e1d2c99b813127020142079c179013e02640b587cd0e7a03cc0b88157061e027c3468f611c76290a0b8c179013e02640b8816b0f9a1cf408741719486203c0ab416b81ca28ec52081791ba6055c50c835b14124274521415781ca027c0c9410b86aa0d6c8638a0881f301e4019804081e7058c057938681db027c4bc85631ec1034e2f392d0813f034c0798a1901ca28ec07689b7013e05f45138093148226dc45f92ff1de903ce52180011e9a28dc4cf80f301f24d644f240f98e8a289c25680d302c604c457c874f0ad214cc1ab40f39e9a28dc0698163133e04c4186866114621bf494b87b90ea24e044f2949326fa52d479140d3948621dc0728a3b01da26dc0be80d3144e28641af8a4304fa0c2441b8001094a0124049829f05ca27940798a410b2a4bbc1308de281e7022c118819f1f7a1ba47e840ed8c82290a069c0d301cb008c52140d3813e466c521409f947626dc0be8a191482165404980010a72431c1aa93691a9e032a024c049014501fe5c18a6d012a2b8a03ec245170629b45d18b651fb62b8a03dc2b91cc901e603e80150a7e000429d807b00f201fc44c881f109e42f493188ca80ff005429f80010a6a146403f883d002a146429a853f000201fc40480150a3214d429f800100fe027c3d1873d265242f4421409f802a038429a8e2710a901fe03f870d0e6e1e7404f80e309a218dc0198290813f026470c889e80ff01ec03c8cf9013d01f607280d312fa32fc3f187e10ea203b4444830f00fa01fc48289410d1a06fa076ccbf0fc61cbc6c040d381a603964b580231305034e4be8cbf0fc61cbc6c088890bfa260a03ec07b00fa4a7c17b88b704f24d64471407f90d201ec03f80790e221e5c67c854b116e034c4b0409f841a053a047c1410a3a13f2032d3c30465017e3448124809f0dec1b588cf0cba0e942cd81b5057d010e32b828a8063358c6b286a0804b19dc8e5401d82ca3a8200dc54d1ddd005600a85632591005601284e7252a042437a924d05d600c4027802509ce0b6c94a801500e61bc40d793e7075a46bc00b80a1003a006c04c80f10476067c4c581da8037139c00d804315f6031a00ec8d5003a010c02f4015a49a0bac018804f004a0b6c94a801511aa007402f80730085017e5b88c5926862f3a021c0670a3e3af200ec8d5013203c450989df144209d41ac851b0bd90056018804f004a4a5400e8487002a03c403283930bd2336402181ab21410056012924d006201cc17584e7252a0cd400a90ed01f1005692682eb00620074039832b0b3a0cd400a804f004a4a5402f816d046206b40e08457016a07744a684a71c52008c0b84065806201cc07280f0802b49340398487009e009494a934f2a3e028400a81ab00be03c41c985e90426067c021c9d50eea275a00ed24d05d600c4027929500864bf4611897303220cd4198934f003a0292021c031009e00942739295008601d466c81ab00ca1eec0784065a49a01d419a8516808749341758031004a4a54032804300e625cc02f832b066a05b411881c10b3a115c04781dc808749341758025252a01bc876897300860e9c19a8bc90a3a087a047cb0526862b92032c03101e201cc4b94043818e23540cf80f5216a42c48578fa701e642ca018c0430d36023c6b09295004a139c926806502124bf403182eb0ac615749da804f05b600c42b4857d1a3e495c00b89ed1b56027c0768099048205fc715818281db03b40bf810b0306088c6c5410b94ba2de47128b4a81db38ac0c18bd71536389464340318086162c021869b011e358494a802509ce4934032810925fa0bac2b1855d0d3e4ed402782db03720cac19a92570466347ca8680150026005c0c4810b0c2e02d474181fb006203b40e58fc302223ea2076c4e7129a060c0fc8156806302640188163270e1ce43b680ed041226c2076d03f1471023e9be806580ca010c34893b5004a139c92692950cb6162c04781b12a19023e21d924c80cb493417580430ac61a6c9da929521da0cd42c5863103de03b202bc1b70ead010e9da802509ce493417592950cb60cd419880570d8619147758065008605ac0d892c1011d010e926805700ca0cc43618d8f1502008c19a832b252a00942738109276a0baca86858507ea096c1fd836b0085019668f937d21d1010e30a802509ce08b42db86a90085015e9268335252a00942738109276a013c1758065038a015c0d081ab002a4ed4116912b0719015e94a924d05d600949da84e70212019402b809905b6))) (q (ReplayFast.packedGroup 6 0x2ae1818058814706748e4406f80de008c15b406f8002062c2c9806f0bce028c02c8015031614d429d80f103c6016406980ff0f961e3491c90bd179101be0c58059002a01bc0558ad50a6a14ec07881e316d2382c3e5878d1c32296a055c18b00de016400a8033008e19d406987cd0e7a0a5c9c380f101c202ac2b2939e815702ac02c406f80b2170c023830f00de32cc30a835300e61b82037c18b0bce09bc02c830f002a011c32d806f0a6e07a2051c059002a14d429d80a303c5011e15b8059008e027400a80010d3a1a6c3478023262208540c581930cea062c07880330a32016429a853b03c60e140c890330706058c14b87390e761044344878d247231245e48b051d3a02ca055c53b1815011e04e800100b21a6c34782b7004608540c581930cea03c40398f09207a04348548109008e4eb2051c059002a14640008b670f622da204ed0bd00b30adc05580a326aa027499e80ab0146368c0f08c83063600045bb82831242008c02c818b2a1205fc4ac88ef0f91028e0518023031605fc5e98275017a17f433480ab0d1a027463981bf18be12b4641859501821ad462987c309463a9c41240bd8046062c5878bd30cd20274639800116ee09d40c08c830b2a02f462984bb0e6a078c060885118bd03062ca84ad25b902f6011818b161e320c2ca800116ee06045e982750cd202ac04e8c730f16317c54a84ad01c61f9a055c0ab0046062c60b800116ee09dc01680bd161e02741378c831efe12ec0bf828e817b305c0008b7710e2008c060818a8157008c179409d8146008c54a80ab005a0274587818b0aba02f460b80c182d2320a05ec0ab005a0274587818b030200446d18c531906078404a8a150422317c53b872a81570274587818b03022f4c179801118a6025445193a10e721ccc208873f26e60784028827524c604a47bd9199062603a2051c00116ed027640785fd0d16008c2ae92771f22544407940858616350c17e408381f230ea037c06f1cb62e7a040c08105a101e603c84308103061404e407da6aa25e406a861680f30a0c18d830700d50086172802080d7399417f405984a61ab47a48915288d013e18a8b5c808f03c40688029002606441c4853103ed010603c8040808b01e40a2403780f204ca006c0790019008601b8021000e01140d28047074602da023c1a50b36436c24c40458b3600dc86d85b90cf2399c2ed83a3298a186c08f8ef6806f19e437d804506f606d401b819b06d60084003837b119e01140da8037005a4df435d8cb10b6e42341008082808b00b433c803726fa1aec1b58021000e0dec4678cb1009e166c32e83e30d0e020c6a08968806f0084003859b0cba19e4a2789471ad2472471b836b0d1e253c01b83e307ca020c43081a3015605da01bc021000e35a48e4868f06d619742cd8e37129e233c34e94f51e5a24d44a38aef0cf200b40da945b10c2131435680d51bb21f14051807d006e295c2368b3728da2c0201bc02d1ec22c52010caef0b36197433c802d1c5e01140da945b0042513c4a38d69239238dc49a8f2d29ea0dac34e86ad006e2184467894f01aa131c3e2906b0146376403e912903a100860228021005a475c0238aef0766170c9be8f5100b211dc035837707da364c61c868723ba52c49e086cd010a02044aa89431fe614746d94085805a01148eb83b30b86011c02c847715de01ac61c91dd29621dbc938837b06d6166c9be8f51036a38bc32e8861018a253a035c59b21b606b202cc59b008a516c9be802d23ae06d402383fd00b20fe2022c0470bae0e8c2cd804507c60fac86d806a808b01141f280470bae0e8c011806b91a6047c30d40458d0e00b40238aef1a02477403591e10bae0e941cf8e2f0b36197433c8d69239e0ffc2128045125a233c4b4406b8bae2bbc2cd83e707d20f843438d692946473c96b8ff30852234c496895e808f00b4577859b0cf2176c74f8239034a340402383e707c21a1c6b494a321b6444496b86ad102e3d5c5a14047a3c20e7c2cd85db15de340403583e307ca011a035d1dd15de166ca5191cf0d5a10947ab89471941011e2cd85db1c5e197434383ff06f601ac023886101070344779805080d702147ab897e80b300b49be8f5107da16dc8f0805923ba11f426b40598182117c01080590766170c01694b1067e1dac3b7932d1b064d2c93880bd05060a1475f82c5010646848e3806b220902f61bb802d1c5e166c32e86791962031443083450102150c7f9840d0f7e025405e40c5805a0a9406280d101aa432c882906b02a6043407b41ad8cf2516c87885d883570afc2cd819483430d7c0bf818d806608bc31a86370b5e4d446864189a1da081a0b8c0dd00a105aea5c8f4d0835058e7d1835b126d055e4f991b8825f17ec7cd410f80664f32085cba3198630dc65780f99d0a0142076c53f002903961a483510bc5033e15d80cf2759032e66f8acd188a51dc667409f805a2ff416e8ba281271c540c6408d8e06460444d8d4d0e46222c4358963125a04bc3b84051813e03b40288ae901ca027c076808d00a2024c0658a19148228ec12c859502164da2028c0ed011a032c51b899f00a203e408785fd1485043e2b1865f037e25e497281630262182c6d68403083e00ac5ea40f982d6289c04f80ed1432267c520809902fe2852046c09f0132290c0118a3b02fe) (q (ReplayFast.packedGroup 6 0x4b609b8ac281df038c511408181de0a0c34680811961047e3018565013d045660383151889043e0c0829680fb25cc1fb8046803b007403e410b803a06ca081c01d035500fe00e803e81ff007473840f7803a3a5a079c01d0d7903c600e81e680c3007403040e9803a2bda073c01d02e5038600e821681b7007427840d9803a3c8a069c01d2909031600e948e8183007456e40bf803a24ca055c01d12ad027e00e9276813b00744bc4003803a000a04bc01d248101a600e86a080cb007432c4053973a037455b404d82fe2402022c561001900e61aa835b218e011a007c35d008d0036007800c806f0074081400fa17a003a006c03719c2008c66a85fd001a2e8c01c8c3704ee258c007802d008a337c79385eb10e6011a022cce1004633540068ba302fe003c0168039186e2af402880dd27221ce43b6827700a6019201cc00f001a2e8c55e8ce126aa04a4016802319aa01440bf8806806f2af40068ba3001e00b459b8037011600e46d18cdf03c23f540bd87dd00a21cdc4c0403999c230dc01c802319a900e601b808b166e00345d1800f005a06041b7403799c22cdc0068ba3001e00b470a8c37004633540b48cde801f003c6708045006e003c0268cd5001e2af465780e317fa09d40298039166e060414a87390eda01964128cde8073003c55e80e317fa003418785fd04de027c57387390e761db43c680391926303c5e18cde80a7014c02cc5eb008d014e00e8abd195e038c006909d166e060414a87390e761db43c6804f192617ec7518565013e14cc4bc810a809f0d7c8d28d0c809b011401b800f17fa33540268cd5003a2a74399874704de17f4187856315ba30dca7381e11efe4d4a026c00f17fa09d40068b370302027c9d087390eda013402390c727da337a026c5eb104e337a022c00f008900de0068ba3001f003400a851901da011c29d8535001e298c5a88099170e2e4c4e28e1901ea00cc957400f802a14d429d80ed008e14640078beb155e329466082750066008c8cf835d1979003e00a80ed0a3200dc026899513b628d413a8023125628cc0c0800e809b00dc00a80ed008e14649a18bfb00462fdc0bf810e806f005429d80ed008e14640068aa317c228744e2803301ea216c39d8689254500369508abd006e3354000804d04c2013c59b826519c200342578c92801b3384252805112c600342f3862f1d16022a006c095001a32bc1af80df1bfa07f43e5400d812a05f44ae89630766431c1aa922119be37f42d88d4702be1f2c22e84050e2212440a8879501b60364006404f8c823382026c001009a4274670404d957a00dc66a8001166e05f46708cdf0b2a013464985fb10ee30dc9b788dc809b0254977835506be431c65740458046338201bc02325423382018c601002a23b40348096803b00749be95170d2a00c434c80370466197432d8661009d00de97e801d80a601340228037003a128c023865d0cbe0e1406280c080a7163401b404d803a129401b4045aa2e33ca01bc01d0062212200ec01d006200dc6eb80591c3d00de00e803703aa02fa01bc01d19fe0164691401d8062197432d801d299a37ec6918e1f00ca00c432e86990d2a19840b280d2803b039c055809d006e197433085d71a4639cc74380530066071c7168dd1068e013400e930901c2394c6a58e3f008a365a073c09d01ce348a022c42b02b20112073c0ab013a00dca95804707f2013403240ab813a00c470f409d806e00c434b865d0d2a19840558e1701ce013400e8e0f08b2027469a40e7806202ac0748d04809b013449140ab83aa00dc68c86970cba1a5433081c919f6248c00e804d08b233bc687809d885602aa01bc031006e02740738d05039233ea073c09d006e00c407380e9839e36ea073c1d5013b00dc0188d231c3e01960e38dd0806f019401b40598062070c0de8d04806f016401b858d07f5016602c803707ce545c6b94059806e016432d865f0cc214641fd809d1ec233ca04ec0e7023604546a8832b01d2027408440e99ace14243538d7481cf196c52140e18062197434c86950cc20594160816d01a73ed40c9409d8062357c16081bb1ab100de023809d008e00c432e866108e6034c6918e1f018a03046c483ab0752139c27c84ff1d02365c01b85d7017f06ec6f6403782b600c470f80bf00a61a5c34c86951d0e08f42378037025a49c4086943e81a7197432d90de80cb0134018865d0d32197c34a8661032636245ff838d088a019202cc0591a1238b401881d51c1103161ed83d11ca5030672683d31cf5027609c809d0d62344a04ec3b9078e343a018c65b00a2198405786970d32197c34a809d04de0cd45db80311975027632d8661015e0cd404e40ab8cb6328a04ec65d0cb619840c980e68063038401840598cb61984057404f82863552023c00100b200540788033009e011c29d819127221cec3c6853503c609dc399873f00de42f402c853503c603c429d8bc91c3229ba037c667062a2202023c059002a011c32d806f0b1225e2037c059002a14ec0c880f1006614d40f1804f00de304c53f8c0b1c321e8c93a804702f205fc8e4818a809f016425a8059009e44ac5b4404f813a2d24027855d16da296c2b58e2501e1013e255809d169219a40378b7101560164023939f009e2d7407888a9056e1d0401187ed1a2a062a05ec0e12719) (ReplayFast.packedGroup 6 0x1440af807f01121a9c7fe86e5176e29147528023021a52940828fb681d3034c028815f014a01fc0348b9d011216345db86a7293606c480340d382be072a034c15f00d201fc42881c880d302242b280510172034c2c7852d1ec22edc35385fb1aee41a4198806881a7128c5db408982be02245db848715c629b401184a3094a12740088b8300fe029409d82e70f1e1c4c0a8814d1ec204a445c885101062e74098856b16ca23847fc408982be04fc02880b915c603f40448bb70aca163c2fd935b0dca03a41968e0501a503a62b2858f26b61b942fd80230ada03640748331032644ca07ec15f027e159402880b9039a00ec99c81750ada2edc2fd80d9013a03a4316833101fa50dc8ce4175864e0cb45d38174839b014405c81cd064e0cac69c8174839b014405c8fe91a760cc40bac0d9176d04fe5c1807f0396158c88a910900a214b40528b9d176e008c0088039039a0cac7fc8ff50ad6529426c8083027e05d404b41cd81723fac56b81431f7d072e03f81c8825b04b400841c9814a0322023c3dd008d071e1dd8046838b0f0402341c1879a011a0dec3c7008d019e0338046837717a402341b78796011a0dac3b9008d06ce1e980468363147c02341af8726011a0d6c5431a7906ae2a1841e801b155400641a58aae00320d1c5590019066e2ba800c832315cc006413d827a00320c5c55f0019061e2ae800c830b12fc00641778d160032018d0bd0061010e141804282e700cc7ae4171806612ca0b2c47315890236540808c82c31694191415f80de2eda032c59b0cf201920adc1792926050a0accb830986215a0a9c31514f905165f48315185104ee1ad8046800f001c483800900223d7445c412f9d56070c81440f18396060c26940cb84ee09d45e240b3a6c651742d787a30c6a4daa037c5fd061e217c1378f49288e3dfc9a9849d04ae02da017d09d016600b47c8830f04de17f471d802f00de0952059c30f016638ea017c02f28524c3c1b694348167427400080af051209bc979806f9cb60cac35d401b97ba088460f400999da002484e8001048a01bc622801b001a2b34057817128d901be037824500121a3408f8ca10166054c102801081671a34004830f1c7633b2048c85b01ba4e8a037c00100124274676401b99da002418785fd01e10026004812f19d900260048c451686006c122820500220604048800d0196480c03793870e7210445668ca1014a02cc9b980511a92098406e8ad7027504be00d82451686081400881810012311403793870e721db4048800d0196480c023928b011612e44bf883f1bd6184c458812e819700246228b4300360914102801103020244006855d00de4e1c39d878d0e721db44bf8cb9041e33b40278ca11b9e22c47bf4091803609145a18205002206040048c4500de4e1c3999293159a150c09893170d4e032c2a48851054d01be048801b840a00cc0048c451686004400d808b1c161f0c39f84b326b2301a00dd35900123114603827900a22b3401980010036333c03787410e921e6c9c08e19026232e408ad2030019006e08a8c07159a31148fb85331f6632e40068ced1dda12942b481b88013081400d83070d1a25fc67680d9005632845a18acd012a01240048a4480570004183868d00561e9c863870503e223d476d86f2803708146768acd032600441228b4302f600cc183868d01b2328404a8145008e054c29c949b014a006c76d8fbe82a732e410781a0828b05841ad85eb180e4ebc980413989720032032c68d05060192096c023176d00a60148187201504662b2809c81d7346c0b28f2481c7294c0cb40bb9a920032056cfb30019025e2a9800c8107377c006403586b2011a008c097002230ec5618035196a038c041800d026212b401980ef0d4e37fa041cac3006a32d40088c3b012e0a340418cc9233202bc0948f74810700cc04b8035196a0044041403599ce02b40068f91006a2cfa056c097051a02bc0088c3b1586014406e93910e664a4c0988a2310a21a9c94b8cc8806b080c04b828d015e004461d8ac300a203749c88739082200d40c980ad1936025416a8210815b01441b9804700ce01cc7554097815a025c0068bab006600040088c3b158604c42999359180619a418a827905ea1d2c3a184b3056a214404580eb196a0e9428a85691dd902b65d580ad26b2300a056c011187609e418a809725b2332400688471585025e5d580330002004461d8ac3012e33249ac8c03062a014445487410f3638649018cb4812f2eac00089e119cd00161528033000a022a008c011012e01440568bab1586037459f868d060e339c06c8c9b012a046405d8c030e52216a05dc30701764d54141831b0cf6399474d411980a202b45d5801125b2025c67283070d1a339c06c88350f9e1ecc3da87370f0a4e4c0458ac31c2a216c60140ad812e0044382827d06123a247ac81670941004609c801119cd00ae25c802a802312e44b680110057000491987070a7200ac58180ad016d00462ae80c10972004459f8ac31936025402880b917561c6401a812d18360a5c08c855882732b0c65a8097167e339c0088c9b012a014409c8ac301be27846648e190f461c4c0a84139958632d402880df000209741c28035032640ca09bc0df1c3214749de4133804e3a5204bc30b0d1a339c06085fd0afe025c2c4837d10d9)))) (q (q (ReplayFast.packedGroup 6 0x154000827d208a127c183817708ea004406c8187000a163c19a832b1db6395428c812903c205b402880b902961c3438787a10df21e140939307168a018c3528a69104d01560c3809d00a202e402a808300fe030c00082a9005613f40448137028102260c38191030a14cc04b91d10019020e02a8005010602445ad408380aa001404180c505da014405c80890d4e41a2062c0050121020e00281910212020c048c049148900ae000808d00561812041c05101720bb45ce80f5014a3eb202ac0510172001414682ed00aa215c39d8711010606440848151051a02e400f8141004603d40c980e92149020e002805101720154146818701220a3402891a30105015602a8c088123030c00f8091085a04a40d24055804600445ee80d7142a0154548408381060722061caf3012a2f72051ccbb0e761e343c0407d80de302202ac03917d1011e0c08891021d00ee5678c471cee3342014ca57160239dc598401f968a02546514007a0d6001c83093e720c606f403a8eb0800f06dc0da9065235e418a002c007014603b4062893d00663d84028935917d2015403e8533195603d400281090b1a007c19a80291852051491190d521a243043a0856f01861d249b882f529ce1e4411b87de8053001c05180ed018a3d849ac8be900a201f42998cab01ea001408480470b1234ac2c6830d12863a248dc8167043a00ec65d802301b200a40ca890919164b3c6c5401fa08a05148624005814603b400380c51ec24d645f4830d26b203b4195832d053e0014822801f02de20aa03ec0a301da001c7b0830d00a201f4067832b05464df477940cf80fa028c07680071ec24d6418693ad05020cac14f407d80aa028c0768007018a3d849ac8be9061a014406e833501be01f40a280e1019e4eb413382a101a2143404590ed033e252408d8f1281c314442ce937d054101f600380a301da03147b080dd066a4d6403e805081bf001c05180ed018a3d8406e833500aa4d645f480511956042407a80df028a3a2471e81d681bf43541fa859d0ad60fa40c3858e81bb4d645f4830d00a200cc14f8005208a0a8c14081a9028a4df408291c5022e431202ac0c5000e028c0768f611286015406e88b30eaa32ea06ed35927960ca4822405581ba028c07680071ec24d64028858300aa01f67448fd71c7a4df45fc851680ab028c07680071ec20c342c1833726b201440628aad028a01542ce92fd26fa0a841cd8e0302223ebc0a3909880ab028c0768007018a3d849ac85850b060c340238109019e015413385090a160a8465d807d0046427408540dd808e028c07680071ec203149ac8be9061a014401980dd028a160c19a829f000a0a8c8e2864b0caa06a49be80e10a81037605180ed000e3d840ab8e88818b028c07680071ec2037405180ed008e4d64186805101be29f452b80c5150e2b3c01180d900222a7c0be835f001203ce6138e1c818b028c076805101be031454f8877159d0316744817904fa028c07680dd00a2037c52b935914fa0aa4186800708460314011802900220024351835f02aa374c04587cb27ba1e3482f8ab6818b028c07680c481bb028c076806f018b014406f8ace8147000402380071ec2005403985890b1a03740f780231c56293c0c98059014617ec98880c5019a115460782b11ce9037600080071ec200542c480f303dd03361978f7e814738ac1c29141001e058c0b0813b01ba2a5a029c0010c02028a023c00700a601040768047000e3d8449886510c8a193c32694dd26b24b94346937d0656182c306856d028e054c5434053808e194432686450d1e193c0038053094a03b47b094dd12624df419583351fbe4c3c1b840538046001c0398068808f001c023802300a6396c034c0011c56016429b4053800e03b484e8f61007624c2023c04725fa03b497286510c9a1914346864f000e182c7b0805126b25374498832b007615b410d81450d6e037c1788a86808f001c020c00103dd001e895885100a2001c02090c70a7212dc25e81051a3e3bca020d12b00a2033400380b900de04fc0118011000204840a18193007244d403a80671e01001e8958051019a008c09f801110a2001c24384a50002014c09081b10072010404588ef035e435c3bc8046808301a40664007819a04b48958051019a01bc01188510ac6000402981430326001c477808b059e06bc8a34007819a001c895885100a20004020413fa2560334037802310a2158c1b985fb09461154378813f06e6000406684a30bf644ac03780230ac601cc0a181930d0602ae06c80ab235504fe00080af00de01cc0a18193226e3c040e2913882432e0c06e8a9e819b04fc000830d019a158c09f800102420dcc37384b7031e193c420413fa2563c32034d12b00a22144035813f000e0106020805301ba06c4034400785b601ac895806f0046184c308832b0662091c05b8e83000d01a6895800900de158c19a8c0f170601fc05280690b06306c7779003080e04e209fc4a5025b07fc797404180d644ac0208a6c80d7000418684a503fe3cbc0664041a25601bc52b8865004600440048051017221440c08041150e0c1c3c58a9f00724cdc139827514fa19e449f831b00d503f60c5809681d300440bf815f0285034e5c18023002200e446f406980d2057c5c180d3014a03a488a80fd027604b207ed1152212) (q (ReplayFast.packedGroup 6 0x1546518cd100fa008602d8b450056311c4088008803f019402a805b0066000404b8799003e1cfc0568cd100a200ac62392230041025e65d800100c2166c002898509aa13441aa88ed1ad21a3c9fc890301d5007e02a80651976016c1468ca30f321e8c9498713003e202c004405ba9ee016a02ac065000a32ec5db805500b618046fa807b095a4724476817906aa49fa040c4ab0cce1ad202ac0a500a901960028cbb19460044089806501022edc9e4818c810301940318011000a328c65d800100c200cc68687990e7e02040568cd100a200ac623922301233c7c6044081802201946518cbb000a018c00080611a1a1e8c38987990f4a0204668805127f22ecc042d359181102065a28005004e311c3fa8ace803f2d14002856b19a22b3c00f87f5188d01960318011000a328c65d81a1176e00040308d0d0f3e1e643c2929300ca00242ca84072752202a03ecadf00110196008800500c600040308d0d0f3226140568cd10cce002445a859502f21ad4a498003181209e46234061895612b40568cd080430084604403f9c4e014200ec185001a025c5f2850e8033127c09a401380c2007485e93550616006400194b7217a4d6400980611ec2057c9aa806f0d1a0354032811f007d004e030830b26aa42f403e80190006020434690f3296e004c2b1811f096e04ca03ecda30d1a08740df4061a17a012e037805a803b368c10e81f526b2012c0cb801d00c9012e6d1821d26aa004ca5b807a80070c2c0018269063a07cc6d191b917b208aa001c68d030e00f47448003001200442ca806f000a047c0af804b1b460c6c0f08085033600fc09c80fd09be14e420090df18de1f743d0817f0b5500fe008803f1945012e744800300c2061c03d8bd90122012c0d1809705f6066c45e822880971a34002811f080201f411484030656012a03ec68d030e00f40578009002200140af81e118de1f7403e873710ad0246744800300de1a340c3803d00c60c2c08f86490ca6024499a80a91a0253fc93c40919d1201ec001806117b2061c00280911166069417d832b04524bf4025409180f62f64037868d030e00f4031811f016e194c32481870336069417d8229072e0282030c07b04320cb45e0400380de1a340c3803d00c6047c32b864b0caa0a0c001891b00c2066c04b93351a02178a001c2830c96195c037868d030e00f4031807b023e000c5ec82f9009e068c99a80e4809f068c6da800c8087009c060868d007a018c33b80431a9a000429983a526b208fc0538d2e80871a34013803d000a047c060830f10a2010c00c8da303e634bc1c2825d21be41ea021c68d004e00f405788510182018c33b8005023e0c3c176804f0a660e94021823f014e3f94697404f870a097483040278122009c2fd8118804f02440118011004e007c1468851000a00ac0278bdd1916056413a84ad0cd21ccc04e86b4809f0014011801110a2013c0d08b26809f001400888510302013c13a8be906be02ca027c01103020014428804f052a2ab44338728809f0d7c14a93630e761e34027409d8b2a0022048c027181219a44288cbb005612b4183801f04ea2b3c97c828d0d1a00246fa8857112a1ccc1aa86b50b2e1654045801108ea328c01a80eb1ad1009e141867b26aa368c18d86ad05b200ac08094b6803f007c06f830904fa0274346802b1d121f040138103002652da00fc0df06121a340708acf00c6001423a801f0121038606f802300560c2413e829f1db63224a5b40df8d1a21445718a6d17220c1c5db800501b200ac5c180d328ba1e7c3bb9383080e0022013c027296e4a0206ec01116b62b8c0aa800881af00cc14b40d19706048408740b5aa0e002204fc0b900a102766a688b881074b04375405580aa032202dc05b00c6180403d800b000a18546518009035a4124203908680f705dc0c3809e80e337d401d405b800a01c49be80b51be6412430a904f1d86070c02d4071816a018c30090490c2a53d4329864d0c8e03dc2e08d1f0bc1018ea66805b800a412430a9094807f068465d401b855200040768011074a022c2c9839d032211fc02880b9000a016c01f92fd07ca12a431784190c0e3f3c038937d237203c40c1801a807f0aa402d8001073a0e94280850708fe05ac0f6862f1c1a0ffc3478607121200fa02ac01f159d00ae0158055060e014405c800526b224fc6d1807b0012078452b8a6d02f60a5c0318739159e2a7c2088785004608440088e8f152100ae02880b9000a00ac176808900aa0272015c055000200ac2528ace805700ac041409d80462b3a015c00106e600aa041c00101a2061c041402b8552061c015809c81a301540288a7d156e2ab407a80b9000a030e713851d02450156004830700a202e402a9359127e01ec03180c2819f016441240c39b4607849aa812926b20c6c02880b9000a030c011801102b6064c0628dd301a60a5c39c90310f0a1da2062c7cb0f9a1c4439e814f052e01fa061c0510172030c5db817b1689030e5db82970e76007c0a44063a6aa04f41838177000a036423a801102b6018c86f94cd176e127c33c8a9123f62cea031c595168a011c5db4055860e05dc02880b9000a015423a806305da02260c98143205d018e02a81870002127c031808383224f62031c05500020dcc183817701b201440318569197633447128c0880c7) (ReplayFast.packedGroup 6 0x1cc008c00d002218f4011804080230034034863c801b44ac0004009a5420002001cdcb00030024183800d002605dc2b1800100221fbc01e80170176003409c906f0ff2038c00140178026045400640118012004c0154009801a004c09c8177000a005c000801b001200cc00e82a50cf202fc0738011130a2edc00c8fcb017500460068139096e008c0a1819300220144006801f00ea02ea00fc00900b2019c4128efd0f9a50dc39e811c803b000401980510012006c00282ed003a008c044401d801a21445a28cd1188e04ac604401b801a004c09c81770ac60014000806f02be00f4004809f003300440068c4702e605fc86f84c91521004e0028001001a214400d801d00de057c009856b00e1004e006801d001200040af806f0036158c3468037002600f40088595194600643d9807c803b006c00e856b168a0004571800d000a214400f80330051007e011801100022b8c00680050f162c7c0048143013e008200ec00d000a000400e8023002200943c580090b2a050c04f801f01a601fc3578b82804b007400080230022006c2588005001a00240a1802516ca29b42b58131252e388c3d98b830f420dcc0674025804600442ca800d10a2007c01693bf01961f9a00fc023002216540068a91008e0d548638058803b003400b801d10a219e403c802d003612c4002801f159e311c2b58dfe803b027c00e801f80022eda00ec01d001a0dcc00d800510a230242b5803b0d1a0c1c23a80090022437ca80401d994600045db8acf012a00140bd872901ad006e006885100362cc400e800d10a200045ce8005004600440c0801f185e1e2c64880930012008601c8a90803f00344288001173a008c0088181000a411c39d871125522ada00ec00d10a2334200dc00d10a201bc6684019801a21446688c0909624d9a00bc04b0032008c00b4019802e003437380170116000400688510376006430a904922a2006c31f93e70b79006e04581bb001a214490881af173a05ec5984019811606ec000800d10a24b041d68019035e334200cc0052105005e03180110116179c00b8001001a00bc0a1808b0022164c2d587cd0e7a037400280d6802f003401780010326050c0288019002e006c477924b00ce3c2200dc00d00320da48634019801a00bc00081930286022c00880190bce0144016800d005e022c2c980010b561f3439e801d0f9a1cf4006837300a20024017800110a2006c784801f031604e40278129294242a40868297018a29b200fc1ab080e452200ec00d06e6034458f401b801a347c863401980a223bc03380731e1100060068001003201bc4c2818e803300042b1808d06e60064695806b0c09006629c864f1ddd003600d8019001a01bc01180050286064c00e868d060e009c06c832b014a0144064808f206240e435385832075007600680050032008c008801b00de050c0c9801d003e0b6c05280c909fa01fc0d08009163e05a460f401f894a00142fd801e803b0034011801900de006c0c98143000a00742fd84a3003f15946ab80aa803b0034011801900de064c0a1800504ba0e14819401b80320034037801b0326008c006401b806600640068023000a03a4817401980320034037801d000214cc2528023061a0a7c140827b12f6006c9d68510803b003400c904500460044186806f003a0084028829f0ca209cc06c801f06be002415293bf0b2a009428e8638803f02e46488b1f003e307a010c00d003200740118011000a0c349ac8bf500a20a7c71382730f320274040401d995600749ac8be8803b00cc0378b2700124114614812b00a10066000800d00de0b6c1728051003a2c9c5f48005003232ac00f8c2910ee012427e8a44803f04ac0044019804600445f4806f164e009c00c8c290116382c0ae8170803b003400e805105b601bc00280090042139400f802b007e324458f812b183d00fe011801106be009407a80c2804b2cc4617817d01e5007e028800100120084272802300221294002801f004a181c797401f86be007a012c0110b2a51743cf87850be2101c00fc01f19210086004802300220014172830d00de2bcc0be819910b22f7406c84e30c79007e28e87fd17650076037800105ca14cc25280230372006ca8640198a66129401193dd185a00943128da8801b007c00e8019176e32ec567809f0bfe0464623800b168a159400293910e661d1c07c8cd1004206140c8800922420032010c747026202d200ec01f00322edc2b280051976004400e8acf0042311c06d8b4500a202bc9fc802b0146043a010ccd1176e37d407c401d80322edc65d85650086311c13b806300222b3c0108177015a064408f800f003a4f2428c907680432b3c65d85650086311c00c8bb7095a04c401080af0d4e03ba010cacf176e00146fa8dfe803315940028cbb0002127c00c80630042018402180ad0a66311c2c78acf255215a40988f92804300640288009000a32ec66884ab0042180c01b8acf00f6311c71381310ad64a9a010ccd101222d140288033197604ac623802b264a2b3a00cc0010162006457792fd0aed007e65d8005010a007c01f8cd0803f019402a805b004e311c00f808b168a00146519359181205c43a0870b0fb62b3c3fa8020810b007c045806500aa016c3cc873f012e009c62381710109025e3cc92930f3e1e1400f808b00ca))) (q (ReplayFast.packedGroup 5 0x5e0008007002a0ba40018519133a29ec00b8ac102fe003c05e40178002001c4ce806710c6002400681ef000a0c3c00a80130cfe000c3008eeb203a3b040dd8ac7003a00c40228e7d15090016000800705d2000c00a8519000a008c00b8019003e295453d817b017a267200fc001000e0ba416d8003002a14648cf8f9f04ea05ec5784019804a000200bc00100120014011800d000e07bc174801505b6000c28c8017052e1cec3448019144a2f9c033812501ea372c654401986aa00240068005004607bc01a801900ce07040e381b3142e420c84585ff11da021a00cc001001200340038005004607bc00b82e91b9601cc0148ec1258206740da83ad1d6d005e1aa80050046000c006817902f653845928035163900160018019000a05fc00f817b006a2cf40108242800b000400c80090326003400a8005002e06dc0d98eab07e640da002c0090326001481e4019800200240038193001a0ba400a82db0006009c01586e50fa2006481e80c71c5601744a64019800200a40038009001a0ba400b801903aa1c94816402b801200348198017228100a6004800d1d56005c78440278002001c17482db0006005428c800915da007c8fa885c804b001400a80071b960ba416d80030a3200345128be71952019c42b80f500be1cea010c4e5000d007e0018009001a013200ec001000e0ba400680770002001c174806d0029001e00080ed0002251c00086fb0ce60014019800680232f6c0d08c008007000407680010022000c004800d0132001400f82e9003a01d41c292830046041c0338ea9173603d45ac401d8012001404c8067003a01cc75a401d8002002404c8067002a007c00982e90cfe000c00280731d8206d40db8eb71d76059407f80fb03a6007200fc009000a0264019806700e63ac200ec01100060024006805900ce2df45ca8b8916a600d40f24011800203b40088003001200740128ba9003e0082012c0010bf6251c00980cd1965008600080090bfe42f48e480831095007e00090bd00a50076000801100060024006801d170a2e245c585ff035e00142b281a70132113c0338eb6803b00440018009003e00142b2801c803f00240018b9b006602640338baf0002000c2b280050012026400881af003e386453281a70bfe113c75b401f8002001400a85192749007604c80230bf62e545d28073089e019c0d78eb680230004010801f0bf6000c019800509461594039801101b203344a39065089e0072010c0ed0001007e00080ed00b2000c006800500122e6c5c784ab001e24a4122401d9d620714831401b8136006602b812e802f01640f780231c55004e00080150a7e) (q (ReplayFast.packedGroup 2 0x14001806f0031000e002806f000a003c0058001000e003c00a80050c02407400b8009001a07bc18782e905b6000c28c801d0312006c0bc8f9f006a2f6c64e81bb19e9003e0008017000e0b6c00180150a32004c0088275233e00d40078c9880230004004800d000e07bc17480110005004e0028013023d) (ReplayFast.packedGroup 0 0x101da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41276 : (runProg 6 (evenMask 217) (s41276,get4 s41276 0) p41276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h74 h76 h80 h84 h96 h112 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u79 := (R u112 (R u96 (R u80 Z794 80) 96) 112)
  have u78 := (R u112 (R u96 (R u80 Z800 80) 96) 112)
  have u72 := (R u112 (R u96 (R u80 Z804 80) 96) 112)
  have u32 := (R u96 Z1606 96)
  have u48 := (R u112 Z2454 112)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have good : Claims4 f s41276 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3883,(R Z7020 u116 116),(R u1 Z5 1)⟩,⟨(R Z1075 u117 117),(R Z4843 u76 76),(R Z7813 u116 116),(R Z1075 u117 117)⟩,⟨Z1871,(R Z5496 u56 56),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z6480,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4232,(R Z7155 u74 74),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1271 121),(R Z4968 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),(R (R Z5702 u56 56) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6702 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z535,(R Z4412 u56 56),Z7357,Z535⟩,⟨Z1497,(R Z5233 u60 60),Z1497,Z1497⟩,⟨Z2226,Z5980,Z2226,Z2226⟩,⟨Z3443,Z6796,Z3443,Z3443⟩⟩,⟨⟨Z882,(R (R Z4722 u56 56) u60 60),Z7612,Z882⟩,⟨Z1757,(R Z5369 u117 117),Z1757,Z1757⟩,⟨(R u112 Z2485 112),Z6172,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3666,(R Z6872 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4012 u76 76),(R Z7049 u74 74),(R u65 Z28 65)⟩,⟨Z1115,(R Z4863 u76 76),Z1115,Z1115⟩,⟨(R Z1923 u117 117),Z5542,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2907,(R Z6528 u116 116),Z2907,Z2907⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4280,Z7203,(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1339 u74 74),(R Z5012 u78 78),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2068,(R (R Z5748 u60 60) u117 117),Z2068,Z2068⟩,⟨(R (R u126 Z3210 126) u128 128),Z6725,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z567 u16 16),(R Z4508 u60 60),(R Z7510 u116 116),(R Z567 u16 16)⟩,⟨Z1590,Z5271,Z1590,Z1590⟩,⟨Z2257,Z6020,Z2257,Z2257⟩,⟨Z3519,(R Z6816 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z943,(R Z4768 u76 76),(R Z7650 u116 116),Z943⟩,⟨Z1796,(R Z5394 u56 56),Z1796,Z1796⟩,⟨(R u121 Z2547 121),Z6248,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,(R Z6898 u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4062 u78 78),(R Z7096 u74 74),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z4899 u60 60) u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1960,(R Z5579 u60 60),Z1960,Z1960⟩,⟨(R u121 Z2952 121),(R Z6596 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4322,Z7239,(R u7 Z341 7)⟩,⟨Z1375,(R (R Z5044 u56 56) u78 78),Z1375,Z1375⟩,⟨(R u121 Z2123 121),(R Z5793 u56 56),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3339,(R (R Z6746 u74 74) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4583 u60 60),(R Z7544 u116 116),(R (R Z647 u78 78) u79 79)⟩,⟨(R u65 Z1689 65),(R Z5305 u60 60),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2292 u76 76),Z6080,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3574,Z6838,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z979 20),(R Z4789 u76 76),(R Z7732 u116 116),(R u20 Z979 20)⟩,⟨Z1825,Z5426,Z1825,Z1825⟩,⟨(R Z2612 u116 116),Z6364,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3763,Z6953,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4108 u78 78) u117 117),(R Z7129 u74 74),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1182,(R Z4943 u78 78),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z5672,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6648 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z456,(R Z4362 u60 60),(R Z7285 u116 116),Z456⟩,⟨(R u20 Z1402 20),(R Z5204 u117 117),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R Z2186 u74 74),(R (R Z5835 u56 56) u60 60),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3386,Z6763,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z817 1),(R Z4643 u60 60),(R Z7586 u116 116),(R u1 Z817 1)⟩,⟨Z1734,(R Z5336 u117 117),Z1734,Z1734⟩,⟨(R u126 Z2382 126),(R Z6128 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3633,Z6855,Z3633,Z3633⟩⟩,⟨⟨Z1023,(R (R Z4809 u76 76) u117 117),(R Z7761 u116 116),Z1023⟩,⟨Z1845,Z5465,Z1845,Z1845⟩,⟨(R Z2664 u116 116),Z6420,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3808,(R Z6980 u116 116),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3975 u76 76) u78 78),(R Z7032 u116 116),(R u1 Z16 1)⟩,⟨Z1082,(R (R Z4847 u60 60) u76 76),Z7824,Z1082⟩,⟨Z1885,(R (R Z5506 u56 56) u60 60),Z1885,Z1885⟩,⟨(R u63 Z2836 63),Z6494,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z247,(R Z4247 u60 60),(R Z7163 u74 74),Z247⟩,⟨(R u121 Z1279 121),(R Z4991 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2031,(R Z5713 u117 117),Z2031,Z2031⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6712 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4472,Z7367,(R (R Z544 u76 76) u79 79)⟩,⟨(R u126 Z1533 126),Z5252,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2233,Z5990,Z2233,Z2233⟩,⟨Z3451,(R Z6804 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z907,(R (R Z4735 u76 76) u78 78),(R Z7621 u116 116),Z907⟩,⟨Z1761,Z5376,Z1761,Z1761⟩,⟨(R u112 (R u80 Z2493 80) 112),Z6192,(R u112 (R u80 Z2493 80) 112),(R u112 (R u80 Z2493 80) 112)⟩,⟨Z3674,(R Z6879 u116 116),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4026 u76 76),(R Z7082 u74 74),(R u65 Z32 65)⟩,⟨Z1123,(R Z4870 u76 76),Z1123,Z1123⟩,⟨Z1931,(R Z5549 u60 60),Z1931,Z1931⟩,⟨(R (R Z2925 u116 116) u128 128),Z6548,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4297 u117 117),(R Z7213 u116 116),(R u7 Z315 7)⟩,⟨Z1347,(R (R Z5017 u78 78) u117 117),Z1347,Z1347⟩,⟨Z2083,(R Z5758 u56 56),Z2083,Z2083⟩,⟨(R u63 Z3231 63),(R Z6731 u74 74),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z599,(R Z4544 u56 56),Z7516,Z599⟩,⟨(R u96 Z1637 96),Z5279,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2267 u48 48) u60 60),(R Z6030 u74 74),(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3527,Z6820,Z3527,Z3527⟩⟩,⟨⟨(R Z966 u84 84),(R Z4774 u76 76),(R Z7685 u116 116),(R Z966 u84 84)⟩,⟨Z1813,(R Z5405 u56 56),Z1813,Z1813⟩,⟨(R (R Z2581 u54 54) u58 58),Z6264,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3721,Z6905,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4074 u78 78),(R Z7101 u74 74),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z4926 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1966,Z5653,Z1966,Z1966⟩,⟨(R u121 Z2956 121),Z6608,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4330,Z7253,(R u1 Z392 1)⟩,⟨Z1381,(R (R Z5049 u60 60) u78 78),Z1381,Z1381⟩,⟨Z2131,(R Z5805 u60 60),Z2131,Z2131⟩,⟨Z3353,Z6751,Z3353,Z3353⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4598,(R Z7555 u116 116),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),Z5315,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6092,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3591,Z6842,Z3591,Z3591⟩⟩,⟨⟨(R u20 Z983 20),(R Z4794 u76 76),Z7740,(R u20 Z983 20)⟩,⟨Z1829,Z5444,Z1829,Z1829⟩,⟨Z2623,Z6380,Z2623,Z2623⟩,⟨Z3780,Z6959,Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4115 u60 60) u78 78),(R Z7134 u74 74),Z163⟩,⟨(R u96 Z1210 96),(R (R Z4948 u78 78) u117 117),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u7 Z1993 7),(R Z5677 u56 56),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6664,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z464,Z4380,Z7321,Z464⟩,⟨(R u96 Z1427 96),Z5212,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2194,(R (R Z5864 u60 60) u117 117),Z2194,Z2194⟩,⟨Z3413,Z6769,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z845 65),(R Z4686 u60 60),Z7591,(R u65 Z845 65)⟩,⟨Z1740,Z5353,Z1740,Z1740⟩,⟨Z2401,(R Z6136 u74 74),Z2401,Z2401⟩,⟨Z3642,Z6859,Z3642,Z3642⟩⟩,⟨⟨Z1041,(R Z4816 u76 76),(R Z7768 u116 116),Z1041⟩,⟨Z1851,(R Z5471 u60 60),Z1851,Z1851⟩,⟨(R u20 Z2676 20),Z6436,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3830,Z6992,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3988 u76 76),(R Z7041 u74 74),(R u65 Z20 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4853 u76 76),(R Z7832 u116 116),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1895,Z5526,Z1895,Z1895⟩,⟨Z2857,Z6504,Z2857,Z2857⟩⟩,⟨⟨Z264,Z4260,(R Z7169 u74 74),Z264⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z4998 u78 78) u117 117),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z5723 u60 60),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u126 Z3198 126),Z6717,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z550,Z4479,Z7494,Z550⟩,⟨(R u126 Z1544 126),Z5258,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2238,Z6000,Z2238,Z2238⟩,⟨Z3456,Z6808,Z3456,Z3456⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z4741 u76 76) u78 78),(R Z7632 u116 116),(R Z911 u84 84)⟩,⟨Z1765,(R Z5380 u60 60),Z1765,Z1765⟩,⟨Z2507,Z6212,Z2507,Z2507⟩,⟨Z3689,(R Z6887 u74 74),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4038 u56 56) u76 76),(R Z7086 u74 74),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z4874 u60 60) u76 76),Z1127,Z1127⟩,⟨(R (R Z1949 u46 46) u54 54),Z5561,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6568,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4302 u56 56),Z7220,(R u71 Z328 71)⟩,⟨Z1359,(R Z5023 u78 78),Z1359,Z1359⟩,⟨(R u57 Z2095 57),(R Z5775 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z6738 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z609,Z4558,Z7521,Z609⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5283 u60 60),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2271,Z6052,Z2271,Z2271⟩,⟨Z3550,Z6825,Z3550,Z3550⟩⟩,⟨⟨(R u20 Z971 20),(R Z4779 u76 76),Z7696,(R u20 Z971 20)⟩,⟨Z1817,(R Z5410 u60 60),Z1817,Z1817⟩,⟨(R (R Z2586 u54 54) u58 58),Z6284,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3733,Z6909,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R Z4084 u78 78),(R Z7107 u74 74),Z88⟩,⟨(R u71 Z1165 71),(R Z4932 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1972,(R Z5659 u117 117),Z1972,Z1972⟩,⟨(R u121 Z2960 121),Z6620,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4336,Z7260,(R u65 Z428 65)⟩,⟨Z1389,Z5193,Z1389,Z1389⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5814 u56 56) u60 60),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3373,Z6755,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4610 u56 56),(R Z7566 u116 116),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5319,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2339,(R Z6102 u74 74),Z2339,Z2339⟩,⟨Z3596,(R Z6846 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u20 Z987 20),(R Z4799 u76 76),Z7749,(R u20 Z987 20)⟩,⟨Z1833,(R Z5451 u56 56),Z1833,Z1833⟩,⟨Z2637,(R Z6394 u116 116),Z2637,Z2637⟩,⟨Z3787,Z6963,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4196,(R Z7142 u74 74),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z4955 u78 78),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u71 Z2007 71),(R Z5684 u56 56),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z6680,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z499,Z4388,Z7326,Z499⟩,⟨Z1461,(R Z5219 u56 56),Z1461,Z1461⟩,⟨Z2210,Z5956,Z2210,Z2210⟩,⟨Z3425,Z6773,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z853 65),(R Z4698 u56 56),(R Z7595 u116 116),(R u65 Z853 65)⟩,⟨Z1746,Z5358,Z1746,Z1746⟩,⟨(R Z2423 u48 48),(R Z6152 u74 74),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3649,Z6863,Z3649,Z3649⟩⟩,⟨⟨Z1049,(R Z4821 u76 76),Z7791,Z1049⟩,⟨Z1859,(R Z5477 u117 117),Z1859,Z1859⟩,⟨(R (R Z2740 u54 54) u61 61),Z6448,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3840,Z6996,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4002 u76 76),(R Z7045 u74 74),(R u65 Z24 65)⟩,⟨Z1106,(R (R Z4857 u60 60) u76 76),(R Z7846 u116 116),Z1106⟩,⟨Z1919,Z5534,Z1919,Z1919⟩,⟨(R Z2874 u117 117),Z6516,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z269,Z4275,Z7179,Z269⟩,⟨Z1316,(R Z5003 u78 78),Z1316,Z1316⟩,⟨(R u112 Z2061 112),(R Z5740 u56 56),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u126 Z3206 126),Z6721,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z560,Z4496,Z7504,Z560⟩,⟨(R Z1574 u32 32),Z5263,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨Z3503,Z6812,Z3503,Z3503⟩⟩,⟨⟨Z915,(R (R Z4746 u76 76) u78 78),Z7639,Z915⟩,⟨Z1790,(R Z5386 u117 117),Z1790,Z1790⟩,⟨(R u57 Z2525 57),(R Z6228 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3707,(R Z6893 u74 74),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4056 u78 78),(R Z7091 u74 74),(R u1 Z40 1)⟩,⟨(R u7 Z1135 7),(R (R Z4891 u56 56) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,(R Z5574 u56 56),Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6584,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4308 u60 60),Z7226,(R u7 Z335 7)⟩,⟨Z1369,(R (R Z5032 u78 78) u117 117),Z1369,Z1369⟩,⟨(R u121 Z2115 121),(R (R Z5784 u60 60) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,(R Z6742 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z623,(R Z4578 u56 56),Z7526,Z623⟩,⟨Z1659,Z5298,Z1659,Z1659⟩,⟨(R u112 Z2279 112),Z6064,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3568,Z6830,Z3568,Z3568⟩⟩,⟨⟨(R u20 Z975 20),(R Z4784 u76 76),Z7714,(R u20 Z975 20)⟩,⟨Z1821,Z5419,Z1821,Z1821⟩,⟨(R Z2607 u116 116),Z6356,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3741,Z6919,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4098 u78 78),(R Z7119 u74 74),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z4937 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1976,Z5667,Z1976,Z1976⟩,⟨(R u121 Z2964 121),Z6636,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z441,(R Z4354 u117 117),Z7266,Z441⟩,⟨Z1393,Z5198,Z1393,Z1393⟩,⟨Z2164,(R Z5829 u56 56),Z2164,Z2164⟩,⟨Z3380,Z6759,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4632,Z7578,(R u7 Z722 7)⟩,⟨Z1723,(R Z5324 u56 56),Z1723,Z1723⟩,⟨Z2346,(R Z6118 u74 74),Z2346,Z2346⟩,⟨Z3611,Z6850,Z3611,Z3611⟩⟩,⟨⟨(R u20 Z991 20),(R Z4804 u76 76),Z7753,(R u20 Z991 20)⟩,⟨Z1837,(R Z5460 u117 117),Z1837,Z1837⟩,⟨(R Z2660 u116 116),Z6408,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3801,Z6973,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4216,(R Z7149 u74 74),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z4962 u78 78) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),(R Z5695 u56 56),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3059 121),Z6692,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z515,Z4402,Z7331,Z515⟩,⟨Z1485,Z5227,Z1485,Z1485⟩,⟨Z2220,Z5968,Z2220,Z2220⟩,⟨Z3434,(R Z6777 u116 116),Z3434,Z3434⟩⟩,⟨⟨Z864,(R (R Z4712 u56 56) u117 117),Z7605,Z864⟩,⟨Z1753,Z5363,Z1753,Z1753⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z6162 u74 74) u116 116),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3658,(R Z6867 u116 116),Z3658,Z3658⟩⟩,⟨⟨Z1070,(R Z4838 u76 76),(R Z7801 u116 116),Z1070⟩,⟨(R Z1867 u116 116),(R Z5484 u117 117),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z2809 126),Z6464,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3868,Z7006,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3915,Z7023,(R u1 Z6 1)⟩,⟨Z1076,(R Z4844 u76 76),(R Z7817 u116 116),Z1076⟩,⟨Z1876,(R Z5497 u60 60),Z1876,Z1876⟩,⟨(R u126 Z2818 126),Z6484,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4236,(R (R Z7156 u74 74) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),(R (R Z4975 u78 78) u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),(R (R Z5703 u60 60) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6704 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4414 u60 60),Z7359,(R (R Z540 u76 76) u79 79)⟩,⟨Z1498,Z5247,Z1498,Z1498⟩,⟨Z2228,Z5984,Z2228,Z2228⟩,⟨Z3446,Z6799,Z3446,Z3446⟩⟩,⟨⟨Z895,(R (R Z4723 u56 56) u60 60),Z7613,Z895⟩,⟨Z1758,(R Z5371 u60 60),Z1758,Z1758⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6180,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3668,Z6874,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4014 u76 76),(R Z7050 u74 74),(R u65 Z29 65)⟩,⟨Z1118,(R (R Z4864 u76 76) u117 117),Z1118,Z1118⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,⟨Z2908,Z6532,Z2908,Z2908⟩⟩,⟨⟨(R Z296 u72 72),Z4284,Z7204,(R Z296 u72 72)⟩,⟨(R Z1340 u74 74),(R Z5013 u78 78),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨(R u112 Z2070 112),(R (R Z5750 u56 56) u60 60),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u64 (R u63 Z3219 63) 64),Z6726,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R Z569 u16 16),Z4518,Z7512,(R Z569 u16 16)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5273 u117 117),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R (R Z2263 u48 48) u60 60),(R Z6022 u116 116),(R (R Z2263 u48 48) u60 60),(R (R Z2263 u48 48) u60 60)⟩,⟨Z3521,Z6817,Z3521,Z3521⟩⟩,⟨⟨Z958,(R Z4770 u76 76),(R Z7665 u116 116),Z958⟩,⟨Z1797,(R Z5395 u60 60),Z1797,Z1797⟩,⟨(R u121 Z2548 121),Z6252,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,(R (R Z6899 u74 74) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4063 u78 78),(R Z7097 u74 74),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z4901 u56 56) u60 60) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1962,(R (R Z5581 u56 56) u117 117),Z1962,Z1962⟩,⟨(R u121 Z2953 121),Z6600,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4324,Z7244,(R u7 Z344 7)⟩,⟨Z1376,(R (R Z5045 u60 60) u78 78),Z1376,Z1376⟩,⟨(R u121 Z2125 121),(R Z5794 u60 60),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3341,(R Z6747 u74 74),Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4584 u60 60),Z7547,(R (R Z649 u78 78) u79 79)⟩,⟨(R u65 Z1692 65),(R (R Z5308 u60 60) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2295,Z6084,Z2295,Z2295⟩,⟨Z3575,Z6839,Z3575,Z3575⟩⟩,⟨⟨(R u20 Z980 20),(R Z4790 u76 76),Z7736,(R u20 Z980 20)⟩,⟨Z1826,(R Z5427 u117 117),Z1826,Z1826⟩,⟨Z2613,Z6368,Z2613,Z2613⟩,⟨Z3775,Z6955,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4112 u56 56) u78 78),(R Z7130 u74 74),Z141⟩,⟨(R u20 Z1183 20),(R Z4944 u78 78),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u7 Z1987 7),Z5674,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z6652,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4363 u60 60),(R Z7288 u116 116),Z459⟩,⟨(R u20 Z1408 20),(R Z5206 u60 60),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R Z2187 u74 74),(R Z5855 u60 60),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3388,Z6766,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z823 1),(R Z4644 u60 60),Z7588,(R u1 Z823 1)⟩,⟨Z1735,(R Z5337 u56 56),Z1735,Z1735⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z6130 u74 74),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3635,Z6856,Z3635,Z3635⟩⟩,⟨⟨Z1030,(R (R Z4810 u56 56) u76 76),Z7762,Z1030⟩,⟨Z1846,Z5467,Z1846,Z1846⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,⟨Z3809,Z6987,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3976 u76 76) u78 78),(R Z7037 u74 74),(R u1 Z17 1)⟩,⟨Z1088,(R Z4849 u76 76),(R Z7825 u116 116),Z1088⟩,⟨Z1888,Z5522,Z1888,Z1888⟩,⟨(R u63 Z2839 63),Z6496,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z259,(R Z4248 u60 60),(R (R Z7165 u74 74) u116 116),Z259⟩,⟨(R u121 Z1280 121),(R Z4992 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2052 u48 48),(R Z5715 u60 60),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6713 u74 74),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4474,(R Z7393 u116 116),(R Z545 u79 79)⟩,⟨(R u126 Z1535 126),Z5253,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2234,Z5992,Z2234,Z2234⟩,⟨Z3452,Z6805,Z3452,Z3452⟩⟩,⟨⟨Z908,(R (R Z4736 u76 76) u78 78),Z7622,Z908⟩,⟨Z1762,Z5377,Z1762,Z1762⟩,⟨(R u112 (R u80 Z2495 80) 112),Z6196,(R u112 (R u80 Z2495 80) 112),(R u112 (R u80 Z2495 80) 112)⟩,⟨Z3675,(R Z6881 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4030 u76 76),(R Z7083 u74 74),(R u65 Z33 65)⟩,⟨Z1124,(R Z4871 u76 76),Z1124,Z1124⟩,⟨Z1937,Z5551,Z1937,Z1937⟩,⟨(R (R Z2926 u116 116) u128 128),Z6560,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4298 u117 117),Z7216,(R u7 Z317 7)⟩,⟨Z1349,(R (R Z5018 u56 56) u78 78),Z1349,Z1349⟩,⟨(R u57 Z2086 57),(R Z5759 u60 60),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z6734 u74 74),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z602,(R Z4546 u60 60),Z7517,Z602⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5280,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R (R Z2268 u48 48) u60 60),Z6036,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3530,Z6821,Z3530,Z3530⟩⟩,⟨⟨(R Z967 u84 84),(R Z4775 u76 76),Z7688,(R Z967 u84 84)⟩,⟨Z1814,(R Z5406 u60 60),Z1814,Z1814⟩,⟨(R (R Z2582 u54 54) u58 58),Z6268,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3725,Z6906,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u78 78),(R Z7103 u74 74),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R Z4927 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1968,Z5654,Z1968,Z1968⟩,⟨(R u121 Z2957 121),Z6612,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4331,(R Z7255 u116 116),(R u1 Z398 1)⟩,⟨Z1384,(R (R (R Z5051 u56 56) u78 78) u117 117),Z1384,Z1384⟩,⟨Z2136,(R Z5808 u56 56),Z2136,Z2136⟩,⟨Z3355,Z6752,Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4602,Z7557,(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),Z5316,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6094 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3593,Z6843,Z3593,Z3593⟩⟩,⟨⟨(R u20 Z984 20),(R (R Z4795 u76 76) u117 117),Z7742,(R u20 Z984 20)⟩,⟨Z1830,Z5445,Z1830,Z1830⟩,⟨Z2632,Z6384,Z2632,Z2632⟩,⟨Z3782,Z6960,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R Z4116 u60 60) u78 78),(R (R Z7135 u74 74) u116 116),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1212,(R (R Z4949 u56 56) u78 78),Z1212,Z1212⟩,⟨(R u7 Z1995 7),(R Z5678 u60 60),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),(R Z6668 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z493,Z4382,Z7322,Z493⟩,⟨(R u96 Z1433 96),Z5213,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2196,(R (R Z5866 u56 56) u60 60),Z2196,Z2196⟩,⟨Z3415,Z6770,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z847 65),(R Z4687 u60 60),Z7592,(R u65 Z847 65)⟩,⟨Z1741,Z5354,Z1741,Z1741⟩,⟨(R u63 Z2413 63),(R Z6138 u74 74),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3644,Z6860,Z3644,Z3644⟩⟩,⟨⟨Z1044,(R Z4817 u76 76),Z7773,Z1044⟩,⟨Z1853,Z5473,Z1853,Z1853⟩,⟨(R u20 Z2682 20),Z6440,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3833,Z6993,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u76 76),(R Z7042 u74 74),(R u65 Z21 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4854 u76 76),(R Z7838 u116 116),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1897,Z5527,Z1897,Z1897⟩,⟨Z2858,Z6508,Z2858,Z2858⟩⟩,⟨⟨Z265,Z4266,(R (R Z7170 u74 74) u116 116),Z265⟩,⟨(R Z1312 u58 58),(R (R Z4999 u56 56) u78 78),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2057,(R Z5730 u60 60),Z2057,Z2057⟩,⟨(R u126 Z3199 126),Z6718,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z554,Z4480,Z7497,Z554⟩,⟨Z1553,Z5259,Z1553,Z1553⟩,⟨Z2239,Z6002,Z2239,Z2239⟩,⟨Z3458,Z6809,Z3458,Z3458⟩⟩,⟨⟨(R Z912 u84 84),(R (R Z4742 u76 76) u78 78),Z7633,(R Z912 u84 84)⟩,⟨Z1773,Z5382,Z1773,Z1773⟩,⟨(R u57 Z2509 57),Z6216,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3690,(R Z6888 u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4041 u60 60) u76 76),(R Z7087 u74 74),(R u1 Z37 1)⟩,⟨Z1128,(R Z4877 u76 76),Z1128,Z1128⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5562 u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),Z6572,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4304 u56 56),Z7222,(R u71 Z329 71)⟩,⟨Z1363,(R Z5024 u78 78),Z1363,Z1363⟩,⟨(R u57 Z2100 57),(R Z5776 u56 56),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3320,(R Z6739 u74 74),Z3320,Z3320⟩⟩,⟨⟨Z615,Z4566,Z7522,Z615⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5286,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R u112 Z2273 112),Z6056,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3563,Z6826,Z3563,Z3563⟩⟩,⟨⟨(R u20 Z972 20),(R (R Z4780 u76 76) u117 117),Z7698,(R u20 Z972 20)⟩,⟨Z1818,(R (R Z5412 u56 56) u117 117),Z1818,Z1818⟩,⟨Z2593,(R Z6288 u116 116),Z2593,Z2593⟩,⟨Z3737,Z6911,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4086 u78 78),(R Z7108 u74 74),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z4933 u78 78) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1973,(R Z5661 u60 60),Z1973,Z1973⟩,⟨(R u121 Z2961 121),(R Z6622 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,Z7261,(R u65 Z430 65)⟩,⟨Z1390,Z5194,Z1390,Z1390⟩,⟨(R Z2160 u58 58),(R Z5825 u56 56),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3375,Z6756,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),(R Z4614 u60 60),Z7568,(R u7 Z716 7)⟩,⟨Z1706,Z5321,Z1706,Z1706⟩,⟨Z2342,(R Z6108 u74 74),Z2342,Z2342⟩,⟨Z3608,Z6847,Z3608,Z3608⟩⟩,⟨⟨(R u20 Z988 20),(R Z4801 u76 76),Z7750,(R u20 Z988 20)⟩,⟨Z1834,(R Z5452 u60 60),Z1834,Z1834⟩,⟨Z2651,Z6400,Z2651,Z2651⟩,⟨Z3789,Z6964,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z4197,(R Z7145 u74 74),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1235,(R Z4956 u78 78),Z1235,Z1235⟩,⟨(R u71 Z2010 71),(R Z5685 u60 60),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3047 121),(R Z6682 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z500,Z4390,Z7327,Z500⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5220 u60 60),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2212,(R Z5958 u74 74),Z2212,Z2212⟩,⟨Z3427,Z6774,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),(R Z4700 u56 56),Z7596,(R u65 Z854 65)⟩,⟨Z1749,(R Z5359 u117 117),Z1749,Z1749⟩,⟨(R u112 Z2428 112),(R Z6154 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3651,Z6864,Z3651,Z3651⟩⟩,⟨⟨Z1051,(R (R Z4822 u76 76) u117 117),(R Z7792 u116 116),Z1051⟩,⟨Z1862,(R Z5478 u56 56),Z1862,Z1862⟩,⟨(R (R Z2741 u54 54) u61 61),Z6452,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3854,(R Z6999 u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4006 u76 76),(R Z7046 u74 74),(R u65 Z25 65)⟩,⟨Z1108,(R Z4859 u76 76),(R Z7849 u116 116),Z1108⟩,⟨(R Z1920 u117 117),Z5537,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6520,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z270,Z4276,Z7185,Z270⟩,⟨Z1325,(R Z5006 u78 78),Z1325,Z1325⟩,⟨Z2062,(R Z5741 u60 60),Z2062,Z2062⟩,⟨(R u126 Z3207 126),Z6722,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z561,(R Z4502 u56 56),Z7506,Z561⟩,⟨(R u96 Z1580 96),(R Z5264 u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2244,Z6012,Z2244,Z2244⟩,⟨Z3505,Z6813,Z3505,Z3505⟩⟩,⟨⟨(R Z916 u84 84),(R (R (R Z4747 u76 76) u78 78) u117 117),(R Z7641 u116 116),(R Z916 u84 84)⟩,⟨Z1791,(R Z5387 u56 56),Z1791,Z1791⟩,⟨(R u121 Z2535 121),Z6232,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,(R Z6894 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4058 u78 78),(R Z7092 u74 74),(R u1 Z41 1)⟩,⟨(R u7 Z1137 7),(R (R Z4892 u60 60) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,(R Z5575 u60 60),Z1956,Z1956⟩,⟨(R u121 Z2949 121),Z6588,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4313,Z7227,(R u7 Z337 7)⟩,⟨Z1370,(R (R Z5033 u56 56) u78 78),Z1370,Z1370⟩,⟨(R u121 Z2117 121),(R (R Z5786 u56 56) u60 60),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z6743 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z625,(R Z4580 u56 56),(R Z7529 u116 116),Z625⟩,⟨(R u1 Z1663 1),(R Z5299 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 Z2280 112),Z6068,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3569,Z6832,Z3569,Z3569⟩⟩,⟨⟨(R u20 Z976 20),(R Z4785 u76 76),(R Z7716 u116 116),(R u20 Z976 20)⟩,⟨Z1822,Z5420,Z1822,Z1822⟩,⟨(R Z2608 u116 116),Z6358,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3752,Z6920,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4100 u78 78),(R Z7124 u74 74),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R Z4940 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R Z5668 u117 117),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6640,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z451,(R Z4356 u117 117),Z7267,Z451⟩,⟨Z1394,Z5199,Z1394,Z1394⟩,⟨Z2173,(R Z5830 u60 60),Z2173,Z2173⟩,⟨Z3382,Z6760,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4636 u117 117),Z7579,(R u7 Z723 7)⟩,⟨Z1724,(R Z5325 u60 60),Z1724,Z1724⟩,⟨Z2347,(R Z6120 u74 74),Z2347,Z2347⟩,⟨Z3613,Z6852,Z3613,Z3613⟩⟩,⟨⟨(R u20 Z992 20),(R Z4805 u76 76),Z7754,(R u20 Z992 20)⟩,⟨Z1838,(R Z5461 u56 56),Z1838,Z1838⟩,⟨(R Z2661 u116 116),Z6410,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3803,Z6976,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4220,(R (R Z7150 u74 74) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),(R (R Z4963 u56 56) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),(R Z5696 u60 60),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3060 121),(R Z6694 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z517,Z4404,Z7333,Z517⟩,⟨Z1487,Z5229,Z1487,Z1487⟩,⟨Z2222,Z5974,Z2222,Z2222⟩,⟨Z3437,Z6793,Z3437,Z3437⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4714 u60 60) u117 117),Z7607,(R u20 Z875 20)⟩,⟨Z1754,Z5364,Z1754,Z1754⟩,⟨(R u112 Z2481 112),(R (R Z6164 u74 74) u116 116),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3661,Z6868,Z3661,Z3661⟩⟩,⟨⟨(R Z1072 u117 117),(R Z4839 u76 76),(R Z7806 u116 116),(R Z1072 u117 117)⟩,⟨(R Z1868 u116 116),(R Z5485 u56 56),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 Z2812 126),Z6468,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3875,Z7011,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3939,(R Z7029 u116 116),(R u1 Z7 1)⟩,⟨Z1077,(R (R Z4845 u76 76) u117 117),Z7822,Z1077⟩,⟨Z1877,(R Z5501 u60 60),Z1877,Z1877⟩,⟨(R Z2821 u117 117),(R Z6488 u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4240 u117 117),(R Z7158 u74 74),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R (R Z4976 u56 56) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2024,(R (R Z5705 u56 56) u60 60),Z2024,Z2024⟩,⟨(R Z3120 u128 128),Z6708,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4415 u60 60),(R Z7360 u116 116),(R (R Z541 u76 76) u79 79)⟩,⟨Z1499,Z5248,Z1499,Z1499⟩,⟨Z2230,Z5986,Z2230,Z2230⟩,⟨Z3447,Z6801,Z3447,Z3447⟩⟩,⟨⟨Z897,(R (R Z4724 u56 56) u60 60),Z7614,Z897⟩,⟨Z1759,Z5373,Z1759,Z1759⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6184,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3670,Z6875,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4016 u76 76),(R (R Z7051 u74 74) u116 116),(R u65 Z30 65)⟩,⟨Z1119,(R (R Z4865 u56 56) u76 76),Z1119,Z1119⟩,⟨Z1925,(R Z5547 u117 117),Z1925,Z1925⟩,⟨Z2914,Z6536,Z2914,Z2914⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4294,Z7205,(R (R Z297 u72 72) u78 78)⟩,⟨Z1341,(R Z5015 u78 78),Z1341,Z1341⟩,⟨(R u112 Z2073 112),Z5753,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u64 (R u63 Z3220 63) 64),Z6728,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨Z570,Z4524,Z7514,Z570⟩,⟨(R u96 Z1634 96),(R Z5274 u56 56),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2264 u48 48),(R Z6024 u116 116),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3522,Z6818,Z3522,Z3522⟩⟩,⟨⟨Z961,(R Z4772 u76 76),(R Z7680 u116 116),Z961⟩,⟨Z1799,Z5403,Z1799,Z1799⟩,⟨Z2560,Z6256,Z2560,Z2560⟩,⟨Z3716,Z6903,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4064 u78 78),(R Z7098 u74 74),(R u65 Z64 65)⟩,⟨(R u7 Z1146 7),(R Z4921 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1963,(R (R Z5582 u60 60) u117 117),Z1963,Z1963⟩,⟨(R u121 Z2954 121),Z6602,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z387,Z4326,Z7248,Z387⟩,⟨Z1378,(R (R Z5047 u78 78) u117 117),Z1378,Z1378⟩,⟨(R u121 Z2126 121),Z5802,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3351,Z6748,Z3351,Z3351⟩⟩,⟨⟨(R Z651 u79 79),Z4590,Z7548,(R Z651 u79 79)⟩,⟨(R u65 Z1694 65),(R (R Z5310 u56 56) u60 60),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,Z6088,Z2310,Z2310⟩,⟨Z3579,Z6840,Z3579,Z3579⟩⟩,⟨⟨(R u20 Z981 20),(R Z4791 u76 76),Z7737,(R u20 Z981 20)⟩,⟨Z1827,(R Z5429 u60 60),Z1827,Z1827⟩,⟨Z2619,Z6372,Z2619,Z2619⟩,⟨Z3776,(R Z6957 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4113 u60 60) u78 78),(R Z7132 u74 74),(R u20 Z158 20)⟩,⟨(R u20 Z1194 20),(R Z4946 u78 78),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u7 Z1990 7),Z5675,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6656,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z461,(R Z4364 u60 60),Z7307,Z461⟩,⟨(R u96 Z1421 96),Z5210,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2188 u74 74),(R (R Z5858 u60 60) u117 117),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3390,Z6767,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),Z4676,Z7589,(R u65 Z840 65)⟩,⟨Z1738,(R Z5338 u60 60),Z1738,Z1738⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z6132 u74 74),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3637,Z6857,Z3637,Z3637⟩⟩,⟨⟨Z1032,(R (R Z4811 u60 60) u76 76),(R Z7764 u116 116),Z1032⟩,⟨Z1848,(R Z5469 u117 117),Z1848,Z1848⟩,⟨Z2669,Z6428,Z2669,Z2669⟩,⟨Z3823,Z6988,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3984 u76 76),(R Z7039 u74 74),(R u1 Z18 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4850 u76 76),(R Z7828 u116 116),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1893,Z5523,Z1893,Z1893⟩,⟨(R u63 Z2842 63),Z6500,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z261,Z4254,(R Z7167 u74 74),Z261⟩,⟨Z1288,(R Z4993 u78 78),Z1288,Z1288⟩,⟨(R Z2053 u56 56),Z5719,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6714,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z548,Z4477,Z7490,Z548⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z5254 u117 117),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨Z2236,Z5996,Z2236,Z2236⟩,⟨Z3454,Z6806,Z3454,Z3454⟩⟩,⟨⟨Z909,(R (R Z4739 u76 76) u78 78),Z7623,Z909⟩,⟨Z1763,(R Z5378 u117 117),Z1763,Z1763⟩,⟨(R u112 (R u80 Z2498 80) 112),Z6200,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3677,(R Z6883 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4032 u76 76),(R Z7084 u74 74),(R u65 Z34 65)⟩,⟨Z1125,(R (R Z4872 u76 76) u117 117),Z1125,Z1125⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5555 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2928 u128 128),(R Z6562 u116 116),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4299 u117 117),Z7217,(R u71 Z325 71)⟩,⟨Z1352,(R (R Z5019 u60 60) u78 78),Z1352,Z1352⟩,⟨(R u57 Z2089 57),(R Z5765 u56 56),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z6735 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z605,(R Z4548 u60 60),Z7518,Z605⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5281 u117 117),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨(R u112 Z2269 112),Z6040,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3531,Z6822,Z3531,Z3531⟩⟩,⟨⟨(R Z968 u84 84),(R Z4776 u76 76),Z7692,(R Z968 u84 84)⟩,⟨Z1815,(R Z5408 u117 117),Z1815,Z1815⟩,⟨(R Z2584 u58 58),Z6272,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3729,Z6907,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4082 u78 78),(R (R Z7105 u74 74) u116 116),(R u65 Z71 65)⟩,⟨(R u71 Z1161 71),(R Z4928 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1969,Z5657,Z1969,Z1969⟩,⟨(R u121 Z2958 121),Z6614,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4332,Z7256,(R u65 Z424 65)⟩,⟨Z1386,(R (R (R Z5052 u60 60) u78 78) u117 117),Z1386,Z1386⟩,⟨Z2151,(R Z5809 u60 60),Z2151,Z2151⟩,⟨Z3359,Z6753,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4604,(R Z7559 u116 116),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5317,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2334,(R Z6096 u116 116),Z2334,Z2334⟩,⟨Z3594,Z6844,Z3594,Z3594⟩⟩,⟨⟨(R u20 Z985 20),(R (R Z4796 u56 56) u76 76),Z7743,(R u20 Z985 20)⟩,⟨Z1831,Z5448,Z1831,Z1831⟩,⟨Z2634,Z6390,Z2634,Z2634⟩,⟨Z3783,Z6961,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4190,(R Z7138 u74 74),(R (R Z189 u72 72) u76 76)⟩,⟨(R u96 Z1217 96),(R (R Z4950 u60 60) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u7 Z1996 7),Z5681,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z6672,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z494,Z4384,Z7324,Z494⟩,⟨(R (R Z1444 u76 76) u84 84),Z5216,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2198,(R (R (R Z5869 u56 56) u60 60) u117 117),Z2198,Z2198⟩,⟨Z3422,Z6771,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R Z4688 u60 60),Z7593,(R u65 Z849 65)⟩,⟨Z1743,Z5355,Z1743,Z1743⟩,⟨(R u63 Z2415 63),(R Z6144 u74 74),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3645,(R Z6861 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z1046,(R Z4818 u76 76),Z7778,Z1046⟩,⟨Z1855,Z5475,Z1855,Z1855⟩,⟨(R (R Z2687 u56 56) u60 60),(R Z6442 u116 116),(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩,⟨Z3835,Z6994,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3992 u76 76),(R Z7043 u74 74),(R u65 Z22 65)⟩,⟨Z1103,(R (R Z4855 u76 76) u117 117),(R Z7840 u116 116),Z1103⟩,⟨Z1899,(R Z5529 u56 56),Z1899,Z1899⟩,⟨(R (R Z2872 u117 117) u127 127),Z6512,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z267,Z4268,(R (R Z7172 u74 74) u116 116),Z267⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5000 u60 60) u78 78),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u112 Z2058 112),Z5738,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u126 Z3204 126),Z6719,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z555,Z4490,(R Z7499 u116 116),Z555⟩,⟨(R u63 Z1566 63),Z5260,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2240,Z6004,Z2240,Z2240⟩,⟨Z3500,Z6810,Z3500,Z3500⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4743 u76 76) u78 78),Z7635,(R Z913 u84 84)⟩,⟨Z1787,Z5384,Z1787,Z1787⟩,⟨(R u57 Z2512 57),Z6224,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3691,(R Z6890 u74 74),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4042 u60 60) u76 76),(R Z7088 u74 74),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z4880 u56 56) u76 76),Z1129,Z1129⟩,⟨Z1951,(R Z5563 u56 56),Z1951,Z1951⟩,⟨(R u57 Z2946 57),Z6576,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4306 u60 60),Z7223,(R u71 Z332 71)⟩,⟨Z1364,(R (R Z5026 u56 56) u78 78),Z1364,Z1364⟩,⟨(R u57 Z2102 57),(R Z5777 u60 60),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3321,(R Z6740 u74 74),Z3321,Z3321⟩⟩,⟨⟨Z620,Z4570,Z7523,Z620⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5287,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R u112 Z2274 112),Z6058,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3564,(R Z6827 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z4781 u56 56) u76 76),Z7701,(R u20 Z973 20)⟩,⟨Z1819,(R (R Z5413 u60 60) u117 117),Z1819,Z1819⟩,⟨Z2596,Z6292,Z2596,Z2596⟩,⟨Z3738,Z6912,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4087 u78 78),(R Z7111 u74 74),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z4934 u56 56) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1974,Z5663,Z1974,Z1974⟩,⟨(R u121 Z2962 121),Z6628,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4348,Z7262,(R u65 Z431 65)⟩,⟨Z1391,Z5196,Z1391,Z1391⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5826 u60 60),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3376,Z6757,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),(R Z4616 u60 60),Z7569,(R u7 Z719 7)⟩,⟨Z1712,Z5322,Z1712,Z1712⟩,⟨Z2344,(R Z6114 u74 74),Z2344,Z2344⟩,⟨Z3609,Z6848,Z3609,Z3609⟩⟩,⟨⟨(R u20 Z989 20),(R Z4802 u76 76),Z7751,(R u20 Z989 20)⟩,⟨Z1835,Z5454,Z1835,Z1835⟩,⟨Z2656,Z6404,Z2656,Z2656⟩,⟨Z3792,Z6965,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z4200,(R Z7146 u74 74),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u57 Z1239 57),(R Z4957 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2012 71),Z5693,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z6684 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z503,Z4392,Z7328,Z503⟩,⟨(R (R Z1470 u30 30) u61 61),Z5223,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2213,(R Z5960 u74 74),Z2213,Z2213⟩,⟨Z3428,Z6775,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z856 65),(R Z4702 u60 60),Z7601,(R u65 Z856 65)⟩,⟨Z1750,(R Z5360 u56 56),Z1750,Z1750⟩,⟨(R u112 Z2429 112),(R Z6158 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3653,Z6865,Z3653,Z3653⟩⟩,⟨⟨Z1054,(R (R Z4823 u56 56) u76 76),Z7798,Z1054⟩,⟨(R Z1865 u116 116),(R Z5479 u60 60),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6456,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3861,Z7001,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4010 u76 76),(R Z7047 u74 74),(R u65 Z26 65)⟩,⟨Z1109,(R Z4860 u76 76),(R Z7852 u116 116),Z1109⟩,⟨(R Z1921 u117 117),(R Z5538 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2876 u127 127),Z6524,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z292,Z4278,(R Z7186 u116 116),Z292⟩,⟨Z1336,(R (R Z5008 u78 78) u117 117),Z1336,Z1336⟩,⟨(R u112 Z2064 112),(R Z5744 u56 56),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u126 Z3208 126),Z6723,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z562,(R Z4504 u56 56),Z7507,Z562⟩,⟨(R u96 Z1581 96),(R Z5265 u56 56),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2246,Z6014,Z2246,Z2246⟩,⟨Z3509,Z6814,Z3509,Z3509⟩⟩,⟨⟨Z917,(R (R (R Z4748 u56 56) u76 76) u78 78),Z7643,Z917⟩,⟨Z1793,(R Z5388 u60 60),Z1793,Z1793⟩,⟨(R u121 Z2541 121),Z6240,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,(R Z6895 u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4059 u78 78),(R (R Z7093 u74 74) u116 116),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z4895 u56 56) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R Z5577 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2950 121),Z6592,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4314,Z7229,(R u7 Z338 7)⟩,⟨Z1372,(R (R Z5034 u60 60) u78 78),Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z5790,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,(R Z6744 u74 74),Z3328,Z3328⟩⟩,⟨⟨Z644,(R Z4581 u60 60),Z7530,Z644⟩,⟨(R u1 Z1666 1),(R Z5300 u56 56),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2282,Z6076,Z2282,Z2282⟩,⟨Z3570,Z6835,Z3570,Z3570⟩⟩,⟨⟨(R u20 Z977 20),(R Z4787 u76 76),(R Z7725 u116 116),(R u20 Z977 20)⟩,⟨Z1823,Z5422,Z1823,Z1823⟩,⟨(R Z2610 u116 116),Z6360,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3754,Z6946,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4102 u78 78),(R (R Z7126 u74 74) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R Z4941 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),(R Z5669 u56 56),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6644,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z452,(R Z4358 u56 56),(R Z7270 u116 116),Z452⟩,⟨(R u20 Z1396 20),Z5202,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2183,(R (R Z5832 u56 56) u117 117),Z2183,Z2183⟩,⟨Z3384,Z6761,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4641 u60 60),Z7581,(R u7 Z725 7)⟩,⟨Z1726,Z5328,Z1726,Z1726⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z6124 u74 74),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3620,Z6853,Z3620,Z3620⟩⟩,⟨⟨(R u20 Z994 20),(R Z4807 u76 76),(R Z7757 u116 116),(R u20 Z994 20)⟩,⟨Z1839,(R Z5462 u60 60),Z1839,Z1839⟩,⟨(R Z2662 u116 116),Z6412,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,Z6977,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4224,(R Z7153 u74 74),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),(R (R Z4964 u60 60) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),(R Z5699 u56 56),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3069 u127 127),(R Z6696 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z518,(R Z4406 u117 117),Z7334,Z518⟩,⟨Z1495,(R Z5231 u117 117),Z1495,Z1495⟩,⟨Z2223,Z5976,Z2223,Z2223⟩,⟨Z3439,Z6794,Z3439,Z3439⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4715 u60 60) u117 117),Z7608,(R u20 Z877 20)⟩,⟨Z1755,Z5367,Z1755,Z1755⟩,⟨(R u112 Z2482 112),(R Z6166 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3663,Z6869,Z3663,Z3663⟩⟩,⟨⟨(R Z1073 u117 117),(R Z4840 u76 76),Z7808,(R Z1073 u117 117)⟩,⟨(R Z1869 u116 116),(R Z5486 u60 60),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 Z2813 126),Z6472,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3880,Z7013,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3974 u76 76) u78 78),Z7031,(R u1 Z15 1)⟩,⟨Z1079,(R (R Z4846 u56 56) u76 76),Z7823,Z1079⟩,⟨Z1879,(R (R Z5504 u60 60) u117 117),Z1879,Z1879⟩,⟨Z2825,Z6492,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4246 u60 60),(R Z7162 u74 74),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z4977 u60 60) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,Z5711,Z2030,Z2030⟩,⟨(R Z3121 u116 116),(R Z6710 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4416 u60 60),Z7366,(R Z543 u76 76)⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5249,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2232,Z5988,Z2232,Z2232⟩,⟨Z3449,Z6802,Z3449,Z3449⟩⟩,⟨⟨Z899,(R (R Z4734 u76 76) u78 78),(R Z7616 u116 116),Z899⟩,⟨Z1760,Z5374,Z1760,Z1760⟩,⟨(R u112 Z2491 112),Z6188,(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3671,(R Z6876 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4020 u76 76),(R Z7055 u74 74),(R u65 Z31 65)⟩,⟨Z1121,(R (R Z4866 u60 60) u76 76),Z1121,Z1121⟩,⟨Z1928,(R Z5548 u56 56),Z1928,Z1928⟩,⟨Z2920,Z6544,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z304 7),Z4296,Z7211,(R u7 Z304 7)⟩,⟨Z1346,(R Z5016 u78 78),Z1346,Z1346⟩,⟨(R Z2079 u72 72),Z5756,(R Z2079 u72 72),(R Z2079 u72 72)⟩,⟨(R u64 (R u63 Z3221 63) 64),(R Z6729 u116 116),(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R Z572 u16 16),Z4536,Z7515,(R Z572 u16 16)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5275 u60 60),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R Z2266 u60 60),Z6028,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3524,Z6819,Z3524,Z3524⟩⟩,⟨⟨(R Z964 u84 84),(R Z4773 u76 76),(R Z7683 u116 116),(R Z964 u84 84)⟩,⟨Z1805,(R Z5404 u117 117),Z1805,Z1805⟩,⟨Z2576,Z6260,Z2576,Z2576⟩,⟨Z3718,Z6904,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4068 u78 78),(R Z7100 u74 74),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R Z4925 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1965,(R (R Z5584 u56 56) u60 60),Z1965,Z1965⟩,⟨(R u121 Z2955 121),Z6604,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4328,Z7252,(R u1 Z389 1)⟩,⟨Z1379,(R (R Z5048 u56 56) u78 78),Z1379,Z1379⟩,⟨(R u121 Z2128 121),(R Z5804 u56 56),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3352,Z6750,Z3352,Z3352⟩⟩,⟨⟨Z657,Z4592,(R Z7550 u116 116),Z657⟩,⟨(R u65 Z1695 65),Z5313,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6090,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3589,Z6841,Z3589,Z3589⟩⟩,⟨⟨(R u20 Z982 20),(R Z4793 u76 76),(R Z7739 u116 116),(R u20 Z982 20)⟩,⟨Z1828,Z5443,Z1828,Z1828⟩,⟨Z2620,Z6376,Z2620,Z2620⟩,⟨Z3778,Z6958,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4114 u60 60) u78 78),(R Z7133 u74 74),(R u20 Z161 20)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z4947 u78 78),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u7 Z1992 7),(R Z5676 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6660,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z462,Z4376,Z7320,Z462⟩,⟨Z1424,Z5211,Z1424,Z1424⟩,⟨Z2189,(R (R Z5860 u56 56) u60 60),Z2189,Z2189⟩,⟨Z3412,Z6768,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z843 65),(R Z4684 u56 56),Z7590,(R u65 Z843 65)⟩,⟨Z1739,Z5352,Z1739,Z1739⟩,⟨(R u126 Z2391 126),(R Z6134 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3641,Z6858,Z3641,Z3641⟩⟩,⟨⟨Z1038,(R Z4814 u76 76),(R Z7766 u116 116),Z1038⟩,⟨Z1849,(R Z5470 u56 56),Z1849,Z1849⟩,⟨(R u20 Z2670 20),Z6432,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3824,(R Z6990 u116 116),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3986 u76 76),(R Z7040 u74 74),(R u65 Z19 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4851 u76 76),(R Z7830 u116 116),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1894,Z5524,Z1894,Z1894⟩,⟨(R Z2848 u56 56),Z6502,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z262,Z4256,(R (R Z7168 u74 74) u116 116),Z262⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z4996 u78 78),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5720,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u126 Z3197 126),Z6715,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z549,Z4478,Z7491,Z549⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5256 u60 60),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2237,Z5998,Z2237,Z2237⟩,⟨Z3455,Z6807,Z3455,Z3455⟩⟩,⟨⟨Z910,(R (R Z4740 u76 76) u78 78),(R Z7628 u116 116),Z910⟩,⟨Z1764,(R Z5379 u56 56),Z1764,Z1764⟩,⟨(R (R u112 Z2501 112) u128 128),Z6208,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3679,(R Z6884 u74 74),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4036 u76 76) u117 117),(R Z7085 u74 74),Z35⟩,⟨Z1126,(R (R Z4873 u56 56) u76 76),Z1126,Z1126⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5557 u60 60),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z6564 u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4300 u117 117),Z7219,(R u71 Z326 71)⟩,⟨Z1358,(R Z5021 u78 78),Z1358,Z1358⟩,⟨(R u57 Z2093 57),(R Z5766 u60 60),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3318,(R Z6737 u74 74),Z3318,Z3318⟩⟩,⟨⟨Z606,Z4554,(R Z7520 u116 116),Z606⟩,⟨(R u96 Z1643 96),(R Z5282 u56 56),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2270,Z6048,Z2270,Z2270⟩,⟨Z3534,Z6823,Z3534,Z3534⟩⟩,⟨⟨Z969,(R Z4778 u76 76),(R Z7695 u116 116),Z969⟩,⟨Z1816,(R Z5409 u56 56),Z1816,Z1816⟩,⟨(R (R Z2585 u54 54) u58 58),Z6276,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3732,Z6908,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4083 u78 78),(R Z7106 u74 74),(R Z87 u74 74)⟩,⟨(R u71 Z1163 71),(R Z4931 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1971,Z5658,Z1971,Z1971⟩,⟨(R u121 Z2959 121),Z6616,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4334,Z7258,(R u65 Z427 65)⟩,⟨Z1388,(R (R (R Z5054 u56 56) u60 60) u78 78),Z1388,Z1388⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5812 u60 60) u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,Z6754,Z3372,Z3372⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4608 u117 117),(R Z7562 u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5318,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2336,Z6100,Z2336,Z2336⟩,⟨Z3595,Z6845,Z3595,Z3595⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z4797 u60 60) u76 76),(R Z7746 u116 116),(R u20 Z986 20)⟩,⟨Z1832,Z5449,Z1832,Z1832⟩,⟨Z2635,Z6392,Z2635,Z2635⟩,⟨Z3784,Z6962,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z4194,(R Z7141 u74 74),(R (R Z190 u72 72) u84 84)⟩,⟨(R u96 Z1223 96),(R Z4954 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u7 Z1997 7),Z5682,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z6676,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z496,Z4386,Z7325,Z496⟩,⟨Z1447,(R Z5218 u117 117),Z1447,Z1447⟩,⟨Z2207,Z5954,Z2207,Z2207⟩,⟨Z3424,Z6772,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z851 65),(R Z4696 u117 117),Z7594,(R u65 Z851 65)⟩,⟨Z1744,Z5357,Z1744,Z1744⟩,⟨(R u63 Z2418 63),(R Z6148 u74 74),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3647,Z6862,Z3647,Z3647⟩⟩,⟨⟨Z1047,(R Z4820 u76 76),Z7779,Z1047⟩,⟨Z1857,Z5476,Z1857,Z1857⟩,⟨Z2735,(R Z6444 u116 116),Z2735,Z2735⟩,⟨Z3837,Z6995,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3996 u76 76),(R Z7044 u74 74),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z4856 u56 56) u76 76),(R Z7844 u116 116),Z1105⟩,⟨Z1902,(R Z5530 u60 60),Z1902,Z1902⟩,⟨(R (R Z2873 u117 117) u127 127),Z6514,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z268,Z4274,Z7175,Z268⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5002 u78 78),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2059,(R Z5739 u117 117),Z2059,Z2059⟩,⟨(R u126 Z3205 126),Z6720,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z556,Z4494,Z7500,Z556⟩,⟨(R u63 Z1568 63),Z5262,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2241,Z6008,Z2241,Z2241⟩,⟨Z3501,Z6811,Z3501,Z3501⟩⟩,⟨⟨(R Z914 u84 84),(R (R Z4745 u76 76) u78 78),Z7638,(R Z914 u84 84)⟩,⟨Z1788,Z5385,Z1788,Z1788⟩,⟨(R u57 Z2518 57),(R Z6226 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3696,(R Z6891 u74 74),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4044 u60 60) u76 76),(R Z7090 u74 74),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R Z4881 u60 60) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,(R Z5564 u60 60),Z1953,Z1953⟩,⟨(R u57 Z2947 57),Z6580,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u79 79),(R Z4307 u60 60),(R Z7225 u116 116),(R (R (R u71 Z333 71) u72 72) u79 79)⟩,⟨Z1365,(R (R Z5027 u60 60) u78 78),Z1365,Z1365⟩,⟨(R u121 Z2112 121),(R Z5781 u60 60),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3322,(R Z6741 u74 74),Z3322,Z3322⟩⟩,⟨⟨Z621,(R Z4576 u117 117),Z7524,Z621⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5290 u60 60),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2276,Z6060,Z2276,Z2276⟩,⟨Z3566,Z6829,Z3566,Z3566⟩⟩,⟨⟨(R u20 Z974 20),(R (R Z4782 u60 60) u76 76),(R Z7710 u116 116),(R u20 Z974 20)⟩,⟨Z1820,(R (R Z5415 u56 56) u60 60),Z1820,Z1820⟩,⟨Z2605,Z6352,Z2605,Z2605⟩,⟨Z3739,Z6914,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4088 u78 78),(R Z7118 u74 74),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z4935 u60 60) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1975,Z5666,Z1975,Z1975⟩,⟨(R u121 Z2963 121),Z6632,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z436 u74 74),Z4352,Z7264,(R Z436 u74 74)⟩,⟨Z1392,Z5197,Z1392,Z1392⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5828 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3378,Z6758,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4630,(R Z7576 u116 116),(R u7 Z720 7)⟩,⟨Z1717,(R Z5323 u117 117),Z1717,Z1717⟩,⟨Z2345,(R Z6116 u74 74),Z2345,Z2345⟩,⟨Z3610,Z6849,Z3610,Z3610⟩⟩,⟨⟨(R u20 Z990 20),(R Z4803 u76 76),(R Z7752 u116 116),(R u20 Z990 20)⟩,⟨Z1836,Z5458,Z1836,Z1836⟩,⟨Z2658,Z6406,Z2658,Z2658⟩,⟨Z3799,Z6972,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z194,Z4214,(R Z7147 u74 74),Z194⟩,⟨(R u57 Z1242 57),(R Z4960 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2013 71),(R Z5694 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3058 121),Z6688,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z514,Z4397,Z7329,Z514⟩,⟨(R (R Z1472 u30 30) u61 61),Z5224,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2217,Z5964,Z2217,Z2217⟩,⟨Z3430,Z6776,Z3430,Z3430⟩⟩,⟨⟨Z859,(R Z4704 u60 60),Z7604,Z859⟩,⟨Z1752,(R Z5361 u60 60),Z1752,Z1752⟩,⟨(R u112 Z2432 112),(R Z6160 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3656,Z6866,Z3656,Z3656⟩⟩,⟨⟨Z1060,(R (R Z4824 u60 60) u76 76),Z7799,Z1060⟩,⟨Z1866,Z5482,Z1866,Z1866⟩,⟨(R (R Z2744 u54 54) u61 61),Z6460,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3866,Z7005,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4011 u76 76),(R Z7048 u74 74),(R u65 Z27 65)⟩,⟨Z1114,(R Z4862 u76 76),Z1114,Z1114⟩,⟨(R Z1922 u117 117),(R Z5540 u60 60),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6526 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4279,Z7202,(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1337 u74 74),(R (R Z5010 u60 60) u78 78),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨(R u112 Z2067 112),(R Z5745 u60 60),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u126 Z3209 126),Z6724,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z566,(R Z4506 u60 60),Z7508,Z566⟩,⟨(R u96 Z1584 96),(R Z5266 u60 60),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2251,Z6016,Z2251,Z2251⟩,⟨Z3512,Z6815,Z3512,Z3512⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z4749 u60 60) u76 76) u78 78),Z7647,(R u20 Z926 20)⟩,⟨Z1794,(R Z5393 u117 117),Z1794,Z1794⟩,⟨(R u121 Z2542 121),Z6244,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,(R Z6896 u74 74),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4060 u78 78),(R Z7095 u74 74),(R u1 Z43 1)⟩,⟨(R u7 Z1141 7),(R (R Z4896 u60 60) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1959,(R Z5578 u56 56),Z1959,Z1959⟩,⟨(R u121 Z2951 121),(R Z6594 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4316,Z7238,(R u7 Z340 7)⟩,⟨Z1373,(R (R Z5043 u78 78) u117 117),Z1373,Z1373⟩,⟨(R u121 Z2121 121),(R Z5792 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3337,(R Z6745 u74 74),Z3337,Z3337⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4582 u60 60),Z7540,(R (R Z646 u78 78) u79 79)⟩,⟨(R u1 Z1672 1),(R Z5301 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2285 112),Z6078,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3572,(R Z6837 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u20 Z978 20),(R Z4788 u76 76),(R Z7728 u116 116),(R u20 Z978 20)⟩,⟨Z1824,Z5423,Z1824,Z1824⟩,⟨Z2611,Z6362,Z2611,Z2611⟩,⟨Z3756,Z6949,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4104 u78 78),(R Z7128 u74 74),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1177,(R Z4942 u78 78),Z1177,Z1177⟩,⟨(R u7 Z1984 7),(R Z5670 u60 60),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6646 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z453,(R Z4360 u56 56),Z7278,Z453⟩,⟨Z1397,Z5203,Z1397,Z1397⟩,⟨(R Z2185 u74 74),(R (R Z5833 u60 60) u117 117),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3385,(R Z6762 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z811,(R Z4642 u60 60),Z7584,Z811⟩,⟨Z1729,Z5331,Z1729,Z1729⟩,⟨(R u126 Z2380 126),(R Z6126 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3632,(R Z6854 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u20 Z995 20),(R Z4808 u76 76),Z7760,(R u20 Z995 20)⟩,⟨Z1842,Z5464,Z1842,Z1842⟩,⟨(R Z2663 u116 116),Z6416,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,Z6978,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4230,(R Z7154 u74 74),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R Z4967 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),(R Z5700 u60 60),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,Z6700,Z3107,Z3107⟩⟩,⟨⟨Z519,(R Z4408 u117 117),Z7340,Z519⟩,⟨Z1496,(R Z5232 u56 56),Z1496,Z1496⟩,⟨Z2224,Z5978,Z2224,Z2224⟩,⟨Z3441,Z6795,Z3441,Z3441⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4716 u60 60) u117 117),(R Z7610 u116 116),(R u20 Z879 20)⟩,⟨Z1756,Z5368,Z1756,Z1756⟩,⟨(R u112 (R u80 Z2484 80) 112),(R Z6168 u74 74),(R u112 (R u80 Z2484 80) 112),(R u112 (R u80 Z2484 80) 112)⟩,⟨Z3665,Z6871,Z3665,Z3665⟩⟩,⟨⟨(R Z1074 u117 117),(R Z4841 u76 76),(R Z7810 u116 116),(R Z1074 u117 117)⟩,⟨(R Z1870 u116 116),(R Z5495 u117 117),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u126 Z2815 126),Z6476,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3881,(R Z7014 u116 116),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41276 ok41276)
