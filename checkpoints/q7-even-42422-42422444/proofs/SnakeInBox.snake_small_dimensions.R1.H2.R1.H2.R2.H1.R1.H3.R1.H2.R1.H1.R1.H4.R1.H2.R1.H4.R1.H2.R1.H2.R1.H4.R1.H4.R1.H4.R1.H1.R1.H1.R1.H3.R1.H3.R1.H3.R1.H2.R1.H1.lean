import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s17351 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1053941275965521972) (lf 286725) (lf 286725)) (node (lf 8707709976289488437388) (lf 8781650069469870669862) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 12618104422856248573974) (lf 3522861)) (node (node (lf 1187979) (lf 1035937872303718472) (lf 1187979) (lf 1187979)) (lf 11437512784544503480342) (lf 15772442819) (lf 3424633)) (node (node (lf 118209782210711) (lf 1035947767908483156) (lf 118209782210711) (lf 118209782210711)) (lf 140200551833759) (lf 140203907735787) (lf 125351037239303)) (node (node (lf 11476967587) (lf 828750301493461000) (lf 11476967587) (lf 11476967587)) (lf 13490512069) (lf 16712130791) (lf 8412679153700431380508))) (node (node (node (lf 1597587) (lf 1026920777310175286) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 122610245066955) (lf 3178821)) (node (node (lf 5435957257) (lf 1026930672914923592) (lf 5435957257) (lf 5435957257)) (lf 16711622839) (lf 61029808136231) (lf 900803497418096664)) (node (node (lf 6789122479188201341064) (lf 1144040757645852756) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4765294659) (lf 9372026984762365821102) (lf 981868287690899480)) (node (node (lf 15369347237) (lf 8191291192222633558024) (lf 15369347237) (lf 15369347237)) (lf 8634058124478159274122) (lf 2105581) (lf 8486403088396713525292))) (node (node (node (lf 73735) (lf 9371972910223507357750) (lf 73735) (lf 73735)) (lf 16174817457) (lf 69825498701915) (lf 3342687)) (node (node (lf 10134659219) (lf 1053959967663112268) (lf 10134659219) (lf 10134659219)) (lf 12013887643) (lf 66528037642341) (lf 864791193073483830)) (node (node (lf 846764701413228684) (lf 8855464095949909688410) (lf 846764701413228684) (lf 846764701413228684)) (lf 55531042054213) (lf 1153054011731607728) (lf 810733699934355484)) (node (node (lf 15503646887) (lf 8191075026037589147668) (lf 15503646887) (lf 15503646887)) (lf 14966972615) (lf 1153061708313116862) (lf 1144008871808598060))) (node (node (node (lf 106507) (lf 105559559405632) (lf 106507) (lf 106507)) (lf 169328347856932) (lf 1144036915261587614) (lf 3457387)) (node (node (lf 86321931657349) (lf 1080989262411497548) (lf 86321931657349) (lf 86321931657349)) (lf 69823350956087) (lf 15906726117) (lf 9328820300)) (node (node (lf 1318945) (lf 9150666053121420951658) (lf 1318945) (lf 1318945)) (lf 127008023060679) (lf 1728691) (lf 900805693824106524)) (node (node (lf 15772016811) (lf 891795196571336726) (lf 15772016811) (lf 15772016811)) (lf 6107603027) (lf 3383707) (lf 1035926877187440692)))) (node (node (node (node (lf 1106053) (lf 8855464075059188760628) (lf 1106053) (lf 1106053)) (node (lf 7449485359) (lf 122058139566174) (lf 7449485359) (lf 7449485359)) (lf 16711868617) (lf 3375413)) (node (node (lf 1695889) (lf 981894675970031688) (lf 1695889) (lf 1695889)) (lf 9076653869361651925142) (lf 1603338648727339076) (lf 3187075)) (node (node (lf 18143619768341) (lf 125351037239380) (lf 18143619768341) (lf 18143619768341)) (lf 175926223028256) (lf 132507192058063) (lf 8412417942723020161048)) (node (node (lf 8338730055520019054755) (lf 8191075019440519381000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14027399305) (lf 17114783959) (lf 1080949679992864796))) (node (node (node (lf 4630814725) (lf 963870382258569270) (lf 4630814725) (lf 4630814725)) (lf 11879702701) (lf 122060489179290) (lf 3293511)) (node (node (lf 10805715085) (lf 9150639012831959007304) (lf 10805715085) (lf 10805715085)) (lf 136902151184565) (lf 131407143297191) (lf 1080947482513244184)) (node (node (lf 120407060603027) (lf 1144046255204073556) (lf 120407060603027) (lf 120407060603027)) (lf 13356277955) (lf 62129856913489) (lf 981868287690965016)) (node (node (lf 99517413499013) (lf 7453178237092054122508) (lf 99517413499013) (lf 99517413499013)) (lf 5167947789) (lf 140753864851644) (lf 1144008871808434220))) (node (node (node (lf 1122439) (lf 900825484228100160) (lf 1122439) (lf 1122439)) (lf 1466419) (lf 105784551419033653416149022) (lf 3514795)) (node (node (lf 12013723795) (lf 1035947767908483148) (lf 12013723795) (lf 12013723795)) (lf 103366039781530) (lf 1630363545429098570) (lf 1035927978913873974)) (node (node (lf 6375596055) (lf 1053967664244621408) (lf 6375596055) (lf 6375596055)) (lf 125907571875973) (lf 811059) (lf 8412526031313100505116)) (node (node (lf 828759099600830600) (lf 6125039690877872898070) (lf 828759099600830600) (lf 828759099600830600)) (lf 53331750395977) (lf 17249018097) (lf 7379562419573154644020))) (node (node (node (lf 1155211) (lf 1080969471202066496) (lf 1155211) (lf 1155211)) (lf 99517816152213) (lf 1585320401457250336) (lf 3408241)) (node (node (lf 810733705035423890) (lf 1080990361923141708) (lf 810733705035423890) (lf 810733705035423890)) (lf 17114341567) (lf 15906676909) (lf 9328918604)) (node (node (lf 53330676293657) (lf 7010429355525432049672) (lf 53330676293657) (lf 53330676293657)) (lf 8486430125394151096454) (lf 2007221) (lf 1026906483658948636)) (node (node (lf 26941055131685) (lf 7305658338692754096160) (lf 26941055131685) (lf 26941055131685)) (lf 102157552558725185994768402) (lf 3293455) (lf 1144013269854945332)))) (node (node (node (node (lf 1597573) (lf 8486403093894271664182) (lf 1597573) (lf 1597573)) (node (lf 11879702695) (lf 999907975907491910) (lf 11879702695) (lf 11879702695)) (lf 16644751560) (lf 3522869)) (node (node (lf 1302663) (lf 1053952271081701448) (lf 1302663) (lf 1302663)) (lf 106115288719541) (lf 1099008066820260004) (lf 3383707)) (node (node (lf 88520954929301) (lf 136347495694420) (lf 88520954929301) (lf 88520954929301)) (lf 141300197744825) (lf 140203773485287) (lf 8412535036313332006936)) (node (node (lf 55528894341157) (lf 792708308187611144) (lf 55528894341157) (lf 55528894341157)) (lf 99739700883462732043010058) (lf 16577650871) (lf 8855464061865049227292))) (node (node (node (lf 13221568645) (lf 8486484158687564480566) (lf 13221568645) (lf 13221568645)) (lf 132504104607919) (lf 745549) (lf 3277139)) (node (node (lf 11879456905) (lf 6443139148) (lf 11879456905) (lf 11879456905)) (lf 12953526425) (lf 1108012517094375590) (lf 864790093561856052)) (node (node (lf 14698111123) (lf 1117010363385905238) (lf 14698111123) (lf 14698111123)) (lf 13624729795) (lf 1657386792662138928) (lf 1080947480969609240)) (node (node (lf 8412526040113556504708) (lf 7305586274501646270484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5302214727) (lf 1720444884563509310) (lf 1053936877918912556))) (node (node (node (lf 9740205138888510980100) (lf 105558754033728) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12148170915) (lf 140202699612367) (lf 3424613)) (node (node (lf 29139004497941) (lf 1144034160575987788) (lf 29139004497941) (lf 29139004497941)) (lf 1548445) (lf 130307900137643) (lf 1035933476472012864)) (node (node (lf 12819112095) (lf 1144040757645852768) (lf 12819112095) (lf 12819112095)) (lf 125357547602052) (lf 2007267) (lf 819740899725983772)) (node (node (lf 101166882275464) (lf 8191075027137100775446) (lf 101166882275464) (lf 101166882275464)) (lf 132505178546321) (lf 3162371) (lf 900818886621462580))) (node (node (node (lf 95118293082253) (lf 1144019866924875840) (lf 95118293082253) (lf 95118293082253)) (lf 9002857885867424645268) (lf 7181492323) (lf 3359091)) (node (node (lf 30238650343447) (lf 1144046255204073548) (lf 30238650343447) (lf 30238650343447)) (lf 140200686117039) (lf 62129856929871) (lf 9060483156)) (node (node (lf 88521223381137) (lf 5903633718300100444168) (lf 88521223381137) (lf 88521223381137)) (lf 1646665) (lf 8121147447) (lf 1116978477548535836)) (node (node (lf 130303739125925) (lf 7674728328156437577760) (lf 130303739125925) (lf 130303739125925)) (lf 14698569923) (lf 3277079) (lf 1035926877187506228)))) (node (node (node (node (lf 1204363) (lf 100062001201206) (lf 1204363) (lf 1204363)) (node (lf 12819226795) (lf 1071971067906293840) (lf 12819226795) (lf 12819226795)) (lf 16644636824) (lf 3408193)) (node (node (lf 1695903) (lf 963880277863219272) (lf 1695903) (lf 1695903)) (lf 12953526455) (lf 1892455) (lf 3539327)) (node (node (lf 10805780629) (lf 1080989262411497556) (lf 10805780629) (lf 10805780629)) (lf 9445602264933595545760) (lf 140203773452463) (lf 8412580072309605793816)) (node (node (lf 15369281699) (lf 8191210127429340741640) (lf 15369281699) (lf 15369281699)) (lf 981897982089117834) (lf 25233924214) (lf 9372026939125384740892))) (node (node (node (lf 11074183301) (lf 1080963973644025910) (lf 11074183301) (lf 11074183301)) (lf 106114751766673) (lf 696397) (lf 3359063)) (node (node (lf 14027202705) (lf 131948912214092) (lf 14027202705) (lf 14027202705)) (lf 9150449853405433594008) (lf 57731273498697) (lf 98965106982964)) (node (node (lf 88521223397525) (lf 1035947767908532314) (lf 88521223397525) (lf 88521223397525)) (lf 15235375299) (lf 1153054011731837136) (lf 774704902915325980)) (node (node (lf 10847144912193109417990) (lf 6125039689778361270292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 16040730831) (lf 140203773386943) (lf 981879283209945132))) (node (node (node (lf 110511187435657) (lf 1035933474257207360) (lf 110511187435657) (lf 110511187435657)) (lf 12282388627) (lf 1144036915530088654) (lf 3424615)) (node (node (lf 83418980732527781374738436) (lf 131948912312396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12685058221) (lf 1071986469458690218) (lf 1026930675263766600)) (node (node (lf 14966579355) (lf 1144046255204073568) (lf 14966579355) (lf 14966579355)) (lf 98530627489893313900199942) (lf 2023635) (lf 864776896805077020)) (node (node (lf 11745468587) (lf 936849887629803542) (lf 11745468587) (lf 11745468587)) (lf 1080978823360086160) (lf 3318163) (lf 98961684267060))) (node (node (node (lf 774704907479523466) (lf 9371972915721065496640) (lf 774704907479523466) (lf 774704907479523466)) (lf 11437260579116744491030) (lf 15369789603) (lf 3506547)) (node (node (lf 100615985504407) (lf 1035945568885194836) (lf 100615985504407) (lf 100615985504407)) (lf 17114325175) (lf 61030076833839) (lf 125351037141003)) (node (node (lf 864779649745617040) (lf 7305586267904576503816) (lf 864779649745617040) (lf 864779649745617040)) (lf 44535120453641) (lf 7986798679) (lf 1035913683047972892)) (node (node (lf 8707709976289488486564) (lf 999900283486847014) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5704818709) (lf 3260711) (lf 981883681256456244))))) (node (node (node (node (node (lf 548869) (lf 1080962874132398132) (lf 548869) (lf 548869)) (node (lf 3288719403) (lf 101166881767472) (lf 3288719403) (lf 3288719403)) (lf 14967038151) (lf 3178801)) (node (node (lf 1187975) (lf 1080973869248512072) (lf 1187975) (lf 1187975)) (lf 135802102669463) (lf 15772442787) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 1053962166686400596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9371810785588483047582) (lf 132507192090831) (lf 125351037239307)) (node (node (lf 11476983971) (lf 7010483398720960593928) (lf 11476983971) (lf 11476983971)) (lf 110514274869385) (lf 16712130775) (lf 8855401011470265925660))) (node (node (node (lf 1597603) (lf 1053942375477051446) (lf 1597603) (lf 1597603)) (lf 62126769446957) (lf 122610245001371) (lf 3227973)) (node (node (lf 3288604689) (lf 1053952271081799752) (lf 3288604689) (lf 3288604689)) (lf 136901614297241) (lf 108203214782563847118798918) (lf 83571944095768)) (node (node (lf 10671595675) (lf 1080992560946430036) (lf 10671595675) (lf 10671595675)) (lf 5033730115) (lf 9372026984762097385646) (lf 83569326784536)) (node (node (lf 12148056197) (lf 936823496263729160) (lf 12148056197) (lf 12148056197)) (lf 44535388921925) (lf 2105533) (lf 9371846803936382615596))) (node (node (node (lf 188423) (lf 9371981917422762115126) (lf 188423) (lf 188423)) (lf 16174686353) (lf 69825498701911) (lf 3375457)) (node (node (lf 10403094675) (lf 1080981565829988428) (lf 10403094675) (lf 10403094675)) (lf 104466222563498) (lf 62129454227529) (lf 900819990092513334)) (node (node (lf 846763051944411276) (lf 8634112174264247173210) (lf 846763051944411276) (lf 846763051944411276)) (lf 55531042086981) (lf 1153054011597390000) (lf 810733700471226396)) (node (node (lf 8486322024707295297670) (lf 720657311219318804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040714439) (lf 17249067257) (lf 819754093328646196))) (node (node (node (lf 221195) (lf 1026926274868314176) (lf 221195) (lf 221195)) (lf 169328347856916) (lf 6510338129) (lf 3539307)) (node (node (lf 99516339658901) (lf 1117018059967332428) (lf 99516339658901) (lf 99516339658901)) (lf 12953575607) (lf 15906726061) (lf 6443073543)) (node (node (lf 35736342749209) (lf 5534689829625983565832) (lf 35736342749209) (lf 35736342749209)) (lf 127008023044291) (lf 1108019663920054450) (lf 9371846795140289593372)) (node (node (lf 15771984035) (lf 8191291199919214952470) (lf 15771984035) (lf 15771984035)) (lf 6107619411) (lf 3178761) (lf 1053941275965358132)))) (node (node (node (node (lf 1138821) (lf 9371972909123995729972) (lf 1138821) (lf 1138821)) (node (lf 7449468971) (lf 130854232637544) (lf 7449468971) (lf 7449468971)) (lf 14430052505) (lf 3391797)) (node (node (lf 1302667) (lf 109957605916744) (lf 1302667) (lf 1302667)) (lf 9076626847213796245654) (lf 1603338648727339044) (lf 3219847)) (node (node (lf 13745439023113) (lf 126450683084884) (lf 13745439023113) (lf 13745439023113)) (lf 175926222913568) (lf 132507192058031) (lf 8486204919017992585240)) (node (node (lf 1351717) (lf 720650714149552136) (lf 1351717) (lf 1351717)) (lf 936859236700815496) (lf 17114783927) (lf 1116978477548699676))) (node (node (node (lf 9463472261) (lf 9371909859828724056118) (lf 9463472261) (lf 9463472261)) (lf 106114751783085) (lf 120410617757850) (lf 3195211)) (node (node (lf 11879456909) (lf 9371999941716876279880) (lf 11879456909) (lf 11879456909)) (lf 12416622745) (lf 1108016365720846534) (lf 1143997877296545816)) (node (node (lf 14698127515) (lf 981902372954128470) (lf 14698127515) (lf 14698127515)) (lf 13624713411) (lf 62129856913457) (lf 1026904284635758616)) (node (node (lf 125906229502117) (lf 5903633724897170210836) (lf 125906229502117) (lf 125906229502117)) (lf 5436465227) (lf 2089087) (lf 963864884029325356))) (node (node (node (lf 1237127) (lf 7896107289032050409536) (lf 1237127) (lf 1237127)) (lf 3691421747) (lf 122610245099727) (lf 3539297)) (node (node (lf 14161207443) (lf 1053962166686400588) (lf 14161207443) (lf 14161207443)) (lf 1581245) (lf 1630363545429098538) (lf 900825487650652224)) (node (node (lf 6375858207) (lf 1080989262411497568) (lf 6375858207) (lf 6375858207)) (lf 125357748953282) (lf 679987) (lf 8486313007608072929308)) (node (node (lf 101166882275492) (lf 828750302432985110) (lf 101166882275492) (lf 101166882275492)) (lf 62127843418185) (lf 17249018049) (lf 864790089602433076))) (node (node (node (lf 1269899) (lf 8412679173491640680512) (lf 1269899) (lf 1269899)) (lf 9002857885867424759972) (lf 1859683) (lf 3441009)) (node (node (lf 810731505810817156) (lf 1117019159478976588) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115691372719) (lf 1957999) (lf 125351037075463)) (node (node (lf 88521357631641) (lf 7305577260705321746440) (lf 88521357631641) (lf 88521357631641)) (lf 8486466154191170060422) (lf 8523817079) (lf 1035913683047907356)) (node (node (lf 1351104630041640972) (lf 7674593220167616217120) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14698602707) (lf 3326223) (lf 963869282075836468)))) (node (node (node (node (lf 1138823) (lf 9371846809433940754486) (lf 1138823) (lf 1138823)) (node (lf 12819243183) (lf 8781650087062056714310) (lf 12819243183) (lf 12819243183)) (lf 14362935448) (lf 3359031)) (node (node (lf 1433735) (lf 1080973869248577608) (lf 1433735) (lf 1433735)) (lf 12416639157) (lf 1099004218327990436) (lf 3408255)) (node (node (lf 10268893321) (lf 139646433230932) (lf 10268893321) (lf 10268893321)) (lf 141300197744801) (lf 131407411994831) (lf 864774696439644184)) (node (node (lf 10773132750418740527108) (lf 891813890416492552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 120410416439491) (lf 2039929) (lf 9371972895929856196636))) (node (node (node (lf 10000375941) (lf 1026920777310273590) (lf 10000375941) (lf 10000375941)) (lf 12953460909) (lf 794709) (lf 3342675)) (node (node (lf 14026940553) (lf 125351037141068) (lf 14026940553) (lf 14026940553)) (lf 16711688377) (lf 1108016365720617126) (lf 900818890580885556)) (node (node (lf 8043492070650799079562) (lf 1144031961552781398) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 14161600707) (lf 1657386792259289136) (lf 8634103130781108699160)) (node (node (lf 1368103) (lf 7674521155976508391444) (lf 1368103) (lf 1368103)) (lf 7449862223) (lf 1720444884026638398) (lf 1144008871808499756))) (node (node (node (lf 10268778629) (lf 981890277923455040) (lf 10268778629) (lf 10268778629)) (lf 12148170899) (lf 140202699612319) (lf 3457381)) (node (node (lf 46731190542357) (lf 125351037239372) (lf 46731190542357) (lf 46731190542357)) (lf 12953559221) (lf 131407411962059) (lf 109960223096904)) (node (node (lf 14966595743) (lf 1080992560946430048) (lf 14966595743) (lf 14966595743)) (lf 125357748953220) (lf 2007251) (lf 8412535038512355262492)) (node (node (lf 101166882259080) (lf 720658410730946582) (lf 101166882259080) (lf 101166882259080)) (lf 131955422773448) (lf 3187075) (lf 900818887158333492))) (node (node (node (lf 95118293049477) (lf 8486529200181396406336) (lf 95118293049477) (lf 95118293049477)) (lf 1499191) (lf 15504023779) (lf 3391859)) (node (node (lf 47832447000599) (lf 981902372551442516) (lf 47832447000599) (lf 47832447000599)) (lf 140200686117023) (lf 62129856929839) (lf 6443139083)) (node (node (lf 106113677893785) (lf 6124994647185017716744) (lf 106113677893785) (lf 106113677893785)) (lf 44535120453701) (lf 8523800679) (lf 1144000075715411996)) (node (node (lf 130303739125901) (lf 7674737335355692335136) (lf 130303739125901) (lf 130303739125901)) (lf 14698569875) (lf 3326231) (lf 1053941275965423668)))) (node (node (node (node (lf 1335435) (lf 1080963973643862070) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 1071978764487688286) (lf 16040452267) (lf 16040452267)) (lf 1794139) (lf 3440961)) (node (node (lf 1695919) (lf 9371909869724328706120) (lf 1695919) (lf 1695919)) (lf 106115288719513) (lf 61029942616135) (lf 810731504870522904)) (node (node (lf 12416393365) (lf 1144039658134208596) (lf 12416393365) (lf 12416393365)) (lf 9445602264933595480224) (lf 9372026984762366017742) (lf 900803493458673688)) (node (node (lf 125905692565667) (lf 7674728314962298044424) (lf 125905692565667) (lf 125905692565667)) (lf 1053955576127045770) (lf 25233924200) (lf 819749695819005996))) (node (node (node (lf 13221666949) (lf 1116992771199860790) (lf 13221666949) (lf 13221666949)) (lf 132504104607917) (lf 696349) (lf 3490135)) (node (node (lf 7674638256168252833928) (lf 136347495596108) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684976283) (lf 66528037642343) (lf 1026919677798285319)) (node (node (lf 88521223397517) (lf 1053962166686449754) (lf 88521223397517) (lf 88521223397517)) (lf 1613893) (lf 1153054011731837104) (lf 774704903452196892)) (node (node (lf 15503515811) (lf 828750302298767380) (lf 15503515811) (lf 15503515811)) (lf 13893198023) (lf 1153061708850118878) (lf 1053936877919010860))) (node (node (node (lf 13490069641) (lf 1080969471202000960) (lf 13490069641) (lf 13490069641)) (lf 1466531) (lf 1004422578034032798) (lf 3457383)) (node (node (lf 86321931657363) (lf 136347495694412) (lf 86321931657363) (lf 86321931657363)) (lf 12685058205) (lf 1071986469458493610) (lf 1035937874518523976)) (node (node (lf 12819095703) (lf 8855491123045232099428) (lf 12819095703) (lf 12819095703)) (lf 98531217785703672605851654) (lf 2023603) (lf 8412580074508629049372)) (node (node (lf 11611234467) (lf 999900282413105174) (lf 11611234467) (lf 11611234467)) (lf 131955422724240) (lf 3326211) (lf 981883680853688372))) (node (node (node (lf 774704907278172292) (lf 109956800544840) (lf 774704907278172292) (lf 774704907278172292)) (lf 11437512784544503578662) (lf 15772475619) (lf 3252619)) (node (node (lf 118209782161559) (lf 1080981565829988436) (lf 118209782161559) (lf 118209782161559)) (lf 17114325167) (lf 69826438324303) (lf 126452897726548)) (node (node (lf 2617548835) (lf 8191029983444245594120) (lf 2617548835) (lf 2617548835)) (lf 57729259986953) (lf 7986798647) (lf 1053928081825890332)) (node (node (lf 8707655931444491223180) (lf 8191246172719034187814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1531270608053633044) (lf 3309863) (lf 8412697181293080428596))))) (node (node (node (node (node (lf 548899) (lf 1116991671688233012) (lf 548899) (lf 548899)) (node (lf 3288719399) (lf 999903583229689918) (lf 3288719399) (lf 3288719399)) (lf 16577716439) (lf 3211569)) (node (node (lf 1302673) (lf 1144024264971223112) (lf 1302673) (lf 1302673)) (lf 7010591510958326464662) (lf 1876069) (lf 3473785)) (node (node (lf 7895918115861830975622) (lf 1080983764853276756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1581121) (lf 132507192090799) (lf 126452897726560)) (node (node (lf 12013887651) (lf 7305631303900850290696) (lf 12013887651) (lf 12013887651)) (lf 114912455598217) (lf 16712130743) (lf 1026906483659112476))) (node (node (node (lf 7158066364012550996100) (lf 1080963973643927606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11215908654132681342992) (lf 122060489244874) (lf 3162439)) (node (node (lf 5436219409) (lf 8634103157169387765832) (lf 5436219409) (lf 5436219409)) (lf 12953526453) (lf 108203214782563847118798886) (lf 83571944194072)) (node (node (lf 120407194837147) (lf 1117021358502264916) (lf 120407194837147) (lf 120407194837147)) (lf 5570601027) (lf 9372022478413690945710) (lf 1035911484024651800)) (node (node (lf 15369412773) (lf 999873891047030792) (lf 15369412773) (lf 15369412773)) (lf 5436448843) (lf 2007277) (lf 94563637755948))) (node (node (node (lf 319495) (lf 9371999931821271629878) (lf 319495) (lf 319495)) (lf 132504104607889) (lf 69825364451415) (lf 3408225)) (node (node (lf 14161191059) (lf 119853210615884) (lf 14161191059) (lf 14161191059)) (lf 104466222563482) (lf 66527500738633) (lf 100064618512438)) (node (node (lf 846764701413179532) (lf 9371981937213971415130) (lf 846764701413179532) (lf 846764701413179532)) (lf 97926090784102505085681668) (lf 974947) (lf 7896017197248293535772)) (node (node (lf 11879637157) (lf 8191102047635353419796) (lf 11879637157) (lf 11879637157)) (lf 16040845519) (lf 17249067249) (lf 819754094670823476))) (node (node (node (lf 352267) (lf 1035933474257272896) (lf 352267) (lf 352267)) (lf 1387137825643986964) (lf 6510338081) (lf 3285391)) (node (node (lf 99516339626117) (lf 1144039658134208588) (lf 99516339626117) (lf 99516339626117)) (lf 12953575599) (lf 16175177957) (lf 9060483148)) (node (node (lf 35736342732825) (lf 6124985639985762959368) (lf 35736342732825) (lf 35736342732825)) (lf 127008023109831) (lf 2040053) (lf 85767544733724)) (node (node (lf 8633859947400709554314) (lf 936831192845123606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 5839151171) (lf 3162383) (lf 1080962874132234292)))) (node (node (node (node (lf 1204357) (lf 900819986133090358) (lf 1204357) (lf 1204357)) (node (lf 4228243495) (lf 8781587035567761784900) (lf 4228243495) (lf 4228243495)) (lf 16711868569) (lf 3424565)) (node (node (lf 1433739) (lf 1026930672914825288) (lf 1433739) (lf 1433739)) (lf 9076653869361651826838) (lf 1603336999258325028) (lf 3416479)) (node (node (lf 18143619768329) (lf 128649974775892) (lf 18143619768329) (lf 18143619768329)) (lf 106115691389105) (lf 140203907735759) (lf 8412526029114077249560)) (node (node (lf 29140078338083) (lf 8191102041038283653128) (lf 29140078338083) (lf 29140078338083)) (lf 1663051) (lf 16577781975) (lf 8486529180390187106332))) (node (node (node (lf 10000343173) (lf 981884780768084022) (lf 10000343173) (lf 10000343173)) (lf 132503030849709) (lf 794715) (lf 3244363)) (node (node (lf 14026940557) (lf 117653516222540) (lf 14026940557) (lf 14026940557)) (lf 16711622837) (lf 1108016365720846502) (lf 1026906483658555403)) (node (node (lf 10671579283) (lf 8855419057754612645974) (lf 10671579283) (lf 10671579283)) (lf 14161584323) (lf 62129856716849) (lf 1035911484024717336)) (node (node (lf 125905692565637) (lf 6124994653782087483412) (lf 125905692565637) (lf 125905692565637)) (lf 5436465223) (lf 1720444884563640414) (lf 981879282807242796))) (node (node (node (lf 1368199) (lf 900825485033406528) (lf 1368199) (lf 1368199)) (lf 12282405043) (lf 140202699612375) (lf 3375461)) (node (node (lf 7748434236364146507923) (lf 1080983764853276748) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548469) (lf 1630361895557480490) (lf 105562176651328)) (node (node (lf 10805829787) (lf 1053968763756265568) (lf 10805829787) (lf 10805829787)) (lf 109964384813188) (lf 1666396739890462770) (lf 9371756723147742019612)) (node (node (lf 96768164659336) (lf 7010483406417541988374) (lf 96768164659336) (lf 96768164659336)) (lf 62128917192777) (lf 17248952513) (lf 8412580087702768582708))) (node (node (node (lf 1400971) (lf 8412697187890150195264) (lf 1400971) (lf 1400971)) (lf 9002857885867424759956) (lf 6913040483) (lf 3457393)) (node (node (lf 810733705035423876) (lf 1144040757645852748) (lf 810733705035423876) (lf 810733705035423876)) (lf 106115691372703) (lf 62129856929895) (lf 125353386082380)) (node (node (lf 106113677910173) (lf 8191020976244990836744) (lf 106113677910173) (lf 106113677910173)) (lf 8486466157489772093574) (lf 8121147495) (lf 1053928081825824796)) (node (node (lf 130304007577771) (lf 8191102054232423186464) (lf 130304007577771) (lf 130304007577771)) (lf 14430134467) (lf 3277077) (lf 98962489638964)))) (node (node (node (node (lf 1204359) (lf 100061195894838) (lf 1204359) (lf 1204359)) (node (lf 16040468655) (lf 1071965570348154950) (lf 16040468655) (lf 16040468655)) (lf 16644751512) (lf 3522871)) (node (node (lf 1695879) (lf 1144024264971288648) (lf 1695879) (lf 1695879)) (lf 101717107974297) (lf 9003074083391570215076) (lf 3441023)) (node (node (lf 88520954912905) (lf 1035953265466703956) (lf 88520954912905) (lf 88520954912905)) (lf 7121298999747529801888) (lf 131407411994799) (lf 864774696976515096)) (node (node (lf 11611185315) (lf 936849886690279432) (lf 11611185315) (lf 11611185315)) (lf 129207314800843) (lf 206716307161192) (lf 8634112140179386712092))) (node (node (node (lf 11074117765) (lf 1035927976699232310) (lf 11074117765) (lf 11074117765)) (lf 11879686289) (lf 794701) (lf 3375445)) (node (node (lf 11879587985) (lf 126450682986572) (lf 11879587985) (lf 11879587985)) (lf 136902151184537) (lf 62129454243941) (lf 98965106884660)) (node (node (lf 1286173) (lf 9371972927815693402198) (lf 1286173) (lf 1286173)) (lf 15235342531) (lf 141303419363537) (lf 8855464059666025971736)) (node (node (lf 56628540203047) (lf 8191029990041315360788) (lf 56628540203047) (lf 56628540203047)) (lf 14027448523) (lf 141304358887615) (lf 963864884700430380))) (node (node (node (lf 13490004101) (lf 105559559340096) (lf 13490004101) (lf 13490004101)) (lf 1499315) (lf 140202699579599) (lf 3539301)) (node (node (lf 46732801155093) (lf 126450683084876) (lf 46732801155093) (lf 46732801155093)) (lf 12953559213) (lf 131407411962027) (lf 109960223162440)) (node (node (lf 10671579287) (lf 1117021358502264928) (lf 10671579287) (lf 10671579287)) (lf 1630279) (lf 2007219) (lf 8486322014807327686684)) (node (node (lf 1400875) (lf 8781370837496880168982) (lf 1400875) (lf 1400875)) (lf 114912791167120) (lf 3260675) (lf 8486403092794760036404))) (node (node (node (lf 702640716170477700) (lf 8634103152771341254720) (lf 702640716170477700) (lf 702640716170477700)) (lf 34638307680295) (lf 15772459235) (lf 3424627)) (node (node (lf 84023517438318590189256710) (lf 117654187327572) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12819292335) (lf 69826572574823) (lf 9328918612)) (node (node (lf 106113677893777) (lf 828744803935240200) (lf 106113677893777) (lf 106113677893777)) (lf 57729259987013) (lf 8523800663) (lf 85768350105628)) (node (node (lf 130304007577741) (lf 891800694129475616) (lf 130304007577741) (lf 130304007577741)) (lf 5704933445) (lf 3309861) (lf 1080962874132299828)))) (node (node (node (node (lf 1597579) (lf 1144014369366573110) (lf 1597579) (lf 1597579)) (lf 16040452263) (lf 6376087627) (lf 3522881)) (node (node (lf 7600842271574581133446) (lf 981894676372734024) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 136902151184567) (lf 61029942616103) (lf 819738704125280280)) (node (node (lf 12416458905) (lf 1053968763756265556) (lf 12416458905) (lf 12416458905)) (lf 9445602264933327044768) (lf 9372026984762366017710) (lf 900803493995544600)) (node (node (lf 12148121765) (lf 7674737322161552801800) (lf 12148121765) (lf 12148121765)) (lf 1053962173398212746) (lf 1153058410315284664) (lf 819749696624312364))) (node (node (node (lf 13221798021) (lf 1144014369366736950) (lf 13221798021) (lf 13221798021)) (lf 132503030833297) (lf 630813) (lf 3277151)) (node (node (lf 1543675923) (lf 139646433132620) (lf 1543675923) (lf 1543675923)) (lf 12819259547) (lf 62129454243913) (lf 1026919677798285323)) (node (node (lf 86322065875085) (lf 1117012562409160794) (lf 86322065875085) (lf 86322065875085)) (lf 46734412161093) (lf 1085498367919390896) (lf 8412490002516081475612)) (node (node (lf 12282355879) (lf 7010483405318030360596) (lf 12282355879) (lf 12282355879)) (lf 14966972619) (lf 1153061708850118846) (lf 1080958476085887020))) (node (node (node (lf 13490135177) (lf 1144019866924712000) (lf 13490135177) (lf 13490135177)) (lf 1466515) (lf 1144036915530088606) (lf 3391851)) (node (node (lf 99516071190675) (lf 139646433230924) (lf 99516071190675) (lf 99516071190675)) (lf 12684992669) (lf 1062978719843958954) (lf 1144024265575612488)) (node (node (lf 14966579351) (lf 9150639028225121796196) (lf 14966579351) (lf 14966579351)) (lf 127007083520195) (lf 1859795) (lf 9371810766343270563868)) (node (node (lf 129204227498147) (lf 7674737329858134196246) (lf 129204227498147) (lf 129204227498147)) (lf 1728595) (lf 3482023) (lf 98962489573428))) (node (node (node (lf 139271) (lf 981894675969966152) (lf 139271) (lf 139271)) (lf 11437512784544503578646) (lf 15504007363) (lf 3375481)) (node (node (lf 100615985488019) (lf 119853210615892) (lf 100615985488019) (lf 100615985488019)) (lf 17114325151) (lf 69826438324271) (lf 117656804655190)) (node (node (lf 2885984291) (lf 675614717875765256) (lf 2885984291) (lf 2885984291)) (lf 57729259970569) (lf 7986667575) (lf 1080949679992766492)) (node (node (lf 8707709976289488486540) (lf 8191291208715307974694) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1761367) (lf 3195179) (lf 9371927873127721943092))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144013269855109172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 999907981276201030) (lf 4228259887) (lf 4228259887)) (lf 9076798001593970114710) (lf 3244337)) (node (node (lf 1433745) (lf 963880277192114248) (lf 1433745) (lf 1433745)) (lf 9076653869361651925158) (lf 57731139018789) (lf 3539321)) (node (node (lf 1253401) (lf 1117012562409111636) (lf 1253401) (lf 1253401)) (lf 175926223028272) (lf 140203907735783) (lf 1144040758250029158)) (node (node (lf 15235113123) (lf 7674566185375712411656) (lf 15235113123) (lf 15235113123)) (lf 13490495625) (lf 17114783975) (lf 1035913683048071196))) (node (node (node (lf 1089541) (lf 1144014369366638646) (lf 1089541) (lf 1089541)) (lf 11216124826914795126800) (lf 122060489244826) (lf 3211591)) (node (node (lf 9731940489) (lf 8855491107652069310536) (lf 9731940489) (lf 9731940489)) (lf 106115288703129) (lf 135805726941351) (lf 1035911486239457304)) (node (node (lf 10537361555) (lf 1144042956669141076) (lf 10537361555) (lf 10537361555)) (lf 5033746499) (lf 1974385) (lf 1080947480969445400)) (node (node (lf 15369281669) (lf 1071931485487693832) (lf 15369281669) (lf 15369281669)) (lf 5436448837) (lf 1941693) (lf 94564443062316))) (node (node (node (lf 581639) (lf 900825483691229248) (lf 581639) (lf 581639)) (lf 8855301943827497320592) (lf 69825364418591) (lf 3440993)) (node (node (lf 10403111059) (lf 1026940568519524428) (lf 10403111059) (lf 10403111059)) (lf 104466222497946) (lf 66528037642313) (lf 100064618610742)) (node (node (lf 6375612447) (lf 1035953265466703968) (lf 6375612447) (lf 6375612447)) (lf 125907571876035) (lf 974899) (lf 810733701276532764)) (node (node (lf 12416508069) (lf 101165002719252) (lf 12416508069) (lf 12416508069)) (lf 1712209) (lf 17249067201) (lf 8412535051706494795828))) (node (node (node (lf 614411) (lf 1053947873035190336) (lf 614411) (lf 614411)) (lf 169328347742228) (lf 6510223393) (lf 3375473)) (node (node (lf 702645114753925252) (lf 1053968763756265548) (lf 702645114753925252) (lf 702645114753925252)) (lf 12953575583) (lf 16175177901) (lf 6443073547)) (node (node (lf 35736342700049) (lf 828743704423596040) (lf 35736342700049) (lf 35736342700049)) (lf 7896134315035445444742) (lf 2007269) (lf 85768350040092)) (node (node (lf 1417261) (lf 999881587628425238) (lf 1417261) (lf 1417261)) (lf 5839151123) (lf 3260687) (lf 1116991671688069172)))) (node (node (node (node (lf 1335429) (lf 900819986669961270) (lf 1335429) (lf 1335429)) (node (lf 7449468967) (lf 8191291226307494019142) (lf 7449468967) (lf 7449468967)) (lf 16711753881) (lf 3473717)) (node (node (lf 1695883) (lf 1035937872303784008) (lf 1695883) (lf 1695883)) (lf 9076653868811560468630) (lf 1099008066820260036) (lf 3359103)) (node (node (lf 18143619751945) (lf 131948912312404) (lf 18143619751945) (lf 18143619751945)) (lf 106115691389089) (lf 140203907735727) (lf 8486313005409049673752)) (node (node (lf 55528894275619) (lf 7674638242969750470664) (lf 55528894275619) (lf 55528894275619)) (lf 58829979623499) (lf 16577781943) (lf 8634103132980131954716))) (node (node (node (lf 11074084997) (lf 8412697182392592056374) (lf 11074084997) (lf 11074084997)) (lf 16174686383) (lf 745557) (lf 3342667)) (node (node (lf 10805715081) (lf 119852807913548) (lf 10805715081) (lf 10805715081)) (lf 136901614280857) (lf 1071983720075411622) (lf 819754097288069172)) (node (node (lf 14698143899) (lf 1080981565830070358) (lf 14698143899) (lf 14698143899)) (lf 15235326147) (lf 1657386792662138960) (lf 1053925882802634776)) (node (node (lf 125906229436549) (lf 828744804740546580) (lf 125906229436549) (lf 125906229436549)) (lf 6376005711) (lf 1720444884563640382) (lf 94564443127852))) (node (node (node (lf 1630343) (lf 8633977051981774651456) (lf 1630343) (lf 1630343)) (lf 1482931) (lf 122610245099679) (lf 3391845)) (node (node (lf 1220629) (lf 1117012562409111628) (lf 1220629) (lf 1220629)) (lf 1548461) (lf 131407546245291) (lf 963875882433953856)) (node (node (lf 10805829783) (lf 1080990361923141728) (lf 10805829783) (lf 10805829783)) (lf 1026930679425286276) (lf 2023669) (lf 819740899189112860)) (node (node (lf 101166211170440) (lf 7305631311597431685142) (lf 101166211170440) (lf 101166211170440)) (lf 132505178595529) (lf 1157564758855909568) (lf 8486367063997741006900))) (node (node (node (lf 1663115) (lf 1026926274868412480) (lf 1663115) (lf 1663115)) (lf 9002857884217955877012) (lf 7181475939) (lf 3482023)) (node (node (lf 1237015) (lf 1117024657037197388) (lf 1237015) (lf 1237015)) (lf 140200686117047) (lf 69826572574827) (lf 117656804573268)) (node (node (lf 106113677910169) (lf 666607518621007880) (lf 106113677910169) (lf 106113677910169)) (lf 8486466157489704943750) (lf 8121147479) (lf 1080949679992700956)) (node (node (lf 95119232770189) (lf 936849888300892192) (lf 95119232770189) (lf 95119232770189)) (lf 14430134419) (lf 3227927) (lf 1026919677798547508)))) (node (node (node (node (lf 1597575) (lf 981884780365316150) (lf 1597575) (lf 1597575)) (node (lf 11745452199) (lf 999913473465630800) (lf 11745452199) (lf 11745452199)) (lf 136353804779672) (lf 3350935)) (node (node (lf 1433759) (lf 8043744296414825070664) (lf 1433759) (lf 1433759)) (lf 136901614297269) (lf 1099008066820014244) (lf 3473791)) (node (node (lf 101715631349909) (lf 1053967664244621396) (lf 101715631349909) (lf 101715631349909)) (lf 9445602264933595545776) (lf 140203773452495) (lf 864774697781821464)) (node (node (lf 12148056227) (lf 101164197412872) (lf 12148056227) (lf 12148056227)) (lf 129207314768067) (lf 206716307161192) (lf 9150638988642703196188))) (node (node (node (lf 13221601413) (lf 1053942375477149750) (lf 13221601413) (lf 13221601413)) (lf 16174686381) (lf 794653) (lf 3391829)) (node (node (lf 14027071633) (lf 128649974677580) (lf 14027071633) (lf 14027071633)) (lf 16711622809) (lf 66527500755045) (lf 963869285364187188)) (node (node (lf 2214830101) (lf 9371981935014948159574) (lf 2214830101) (lf 2214830101)) (lf 14161633475) (lf 132507191877809) (lf 9371972893730832941080)) (node (node (lf 10847144907794593103878) (lf 675621314945531924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 14966989007) (lf 140204310257855) (lf 8634040091381441675308))) (node (node (node (lf 10268844169) (lf 1026926274868248640) (lf 10268844169) (lf 10268844169)) (lf 12282388643) (lf 140202699579551) (lf 3359079)) (node (node (lf 46732801187861) (lf 128649974775884) (lf 46732801187861) (lf 46732801187861)) (lf 12953559197) (lf 1071986469458690250) (lf 109960223260744)) (node (node (lf 12819095707) (lf 1144042956669141088) (lf 12819095707) (lf 12819095707)) (lf 56630687899719) (lf 2023651) (lf 7896071240443822080028)) (node (node (lf 10994466657705893576714) (lf 8191102048734865047574) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 131955422773392) (lf 3293443) (lf 9371846808334429126708))) (node (node (node (lf 774698310208405636) (lf 8855464081656258527296) (lf 774698310208405636) (lf 774698310208405636)) (lf 34638307581975) (lf 15369789635) (lf 3473779)) (node (node (lf 100615582834835) (lf 1026938369496236116) (lf 100615582834835) (lf 100615582834835)) (lf 12819292319) (lf 69826438324327) (lf 125351037140999)) (node (node (lf 106113677861009) (lf 7010438362724686807048) (lf 106113677861009) (lf 106113677861009)) (lf 57729796874311) (lf 8523800631) (lf 1026906483659014172)) (node (node (lf 6936768500368374268044) (lf 936836690403262496) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 5704933397) (lf 3162407) (lf 1144013269855010868)))) (node (node (node (node (lf 1335443) (lf 100062001266742) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 6107586635) (lf 3547567)) (node (node (lf 1187857) (lf 9371927884122838220872) (lf 1187857) (lf 1187857)) (lf 12416639129) (lf 57731273252903) (lf 864774700399067160)) (node (node (lf 12416393353) (lf 1080990361923141716) (lf 12416393353) (lf 12416393353)) (lf 9445602263833815416992) (lf 8855513644349823500462) (lf 9371846792941266337816)) (node (node (lf 11611185285) (lf 8191246156226359771144) (lf 11611185285) (lf 11611185285)) (lf 1053962173196812426) (lf 2105589) (lf 8855256905078282829868))) (node (node (node (lf 7231862348606289805445) (lf 8855464076158700388406) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12953460881) (lf 1826911) (lf 3318163)) (node (node (lf 5570207763) (lf 117654187327564) (lf 5570207763) (lf 5570207763)) (lf 12819194011) (lf 66527500755017) (lf 1035926879402246196)) (node (node (lf 846764701413228692) (lf 1144034160576036954) (lf 846764701413228692) (lf 846764701413228692)) (lf 55530505183301) (lf 9445818464107209818288) (lf 7084360458003596869660)) (node (node (lf 15503581351) (lf 7305631310497920057364) (lf 15503581351) (lf 15503581351)) (lf 16040714443) (lf 1153061708849987774) (lf 1116987273641721900))) (node (node (node (lf 7379382255801213173892) (lf 981890277923520576) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1482805) (lf 1144036915530023070) (lf 3441003)) (node (node (lf 99516339626131) (lf 1035953265466703948) (lf 99516339626131) (lf 99516339626131)) (lf 1564735) (lf 16175177963) (lf 9060384844)) (node (node (lf 14966841503) (lf 9372063008604333998182) (lf 14966841503) (lf 14966841503)) (lf 127007486189767) (lf 1859763) (lf 900805692481929244)) (node (node (lf 15772000427) (lf 8191246163922941165590) (lf 15772000427) (lf 15772000427)) (lf 5839167571) (lf 3547567) (lf 1026919677798481972))) (node (node (node (lf 81605370723245044590002182) (lf 109957605851208) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 11437512780695877238806) (lf 15504007331) (lf 3408249)) (node (node (lf 118209782145171) (lf 1026940568519524436) (lf 118209782145171) (lf 118209782145171)) (lf 140200551833775) (lf 132507192090855) (lf 1035945571099918422)) (node (node (lf 11208532131) (lf 6125039683181291503624) (lf 11208532131) (lf 11208532131)) (lf 57729796874249) (lf 17114800375) (lf 1116978477548601372)) (node (node (lf 8707709974640019669132) (lf 999890383721447462) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12618104422856248672278) (lf 3309867) (lf 1035926877187604532))))))
set_option maxRecDepth 524288 in
private def p17351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17a4a2c921085e2512347c68f0cf92b1e2378a2e8ddb28b42cb46d987d62a7a246c46f09191b4e563809d00d60b2219ec33d0da60d04376433d86860cf436c4acd8a62151e2ee8684850329ac510427984f2151c1404acb807203aa564c0b502f12b1e0368219013917f601e8024844b11f42c785628407080c11285fd03ad0db61e0836c86d30eec1b44403936a100c4d84ac5849a0b6c13641f589960b7c0ea82c2815707d4055807695870b8c12a82c2958311b42454617894a185c32646778cee14c255fc0e304d92af60ce826a9577172c2d440ed87d6109a074c0ed001a03a255cc4ef0b5d2ade10c830286d30cc41b44ab58912187c32f4ab38b9216a21a9c4e50a850d2e1a5801106a52ac6195834c8c2318441304aaf849e0b22556c12b02852aae2c8840695531734120853a954f092c170827c954b1574248848f007a0cb41a64aa383be28ea550c2df05892a7e0958426953b1734120831e953719fc2cc4a998b9a16a211ec47908ee0092116c22d04792a5e16785a8952b143c04e4a6b94d60c22549c1a504d52a4616f8308951f077c26c4a8d83be0b0a032c06700ca2a12545c6810cbd2a2611983168b6f16dc1624a878d021662542c46f0999178e03480a901390d6e194838106cd02b6056803700e901461ad85e300a119ee0a980b70cf52a0e23d84d69503112c53fc3eb084929be23d85208907120c5374335866a0ccc2b14a7d85b609aa53dc037065e0d3253cc50d0b7529de126826a94eb012c0ad809c94e700cc03b4a7188ea123a26dc50109b51a2618182d10d111a462e385bc8d130954164468385ba139c0ff421385ce027205cc21302be02e222ec15f08b90c8619083588cf3140c04e46778bba18ca338c3c50ce1117610f845c8ce316e4338467584c2182c30c83068ce3087c29145ed81be065c01240d981b217b42ea466f8c621822332c5890b7507ee27181f883ef07ec2d381f68cc316e410f83028cb702a403b4659803e032413681b08bd3138c0fe432f865e0cb42b145b5843e16d4181428d816e0f52142c2850ab60a32023c0450bd1000e023800280a30104028435b808e0d6a1acc04706b106e602281b881eb010c07a439180ce0e42328c6830ce9192634186588c3f1a0c32845d18d12174230ec61f0c39184630f86108c03187c300463b8c9218ea32bc66f0cc1194e337865a8c8319bc32946318d2218c230bc6910cad0fa630b83e88c7f185c32045f58c7e17d22edc6650bb518f6332863c8a9b19e42a646338cee1532318c6710a990fa631983e88bb718c41f440078bb6001a2ebc5d7000d17562ea80068ba317440034a4580da291210bc06d042d290e2b28a42873301bc1cc407b80d201ea248c567092109be2b4826e873701bc1cd439f80de0e7a0e1c04d0385079603681e486d3013c1b441038096040a02fc04900bd01e60348078820b012c082448f8ace123a24bc567092d124e2b38492892b159c24a426d8ad209b2138c56904e109ae2b4826a8b3b15942ce413380d604ca1b5c04f06d50db6027836c86cf013c1b34a378ad228da50ec04d143929be24080248c0b0b540fc45fd8c0a17f21b7c04f06dd29b622f84610d1b0fac215431d8a0217142e04315863a168c18a462f8c2e18ba1a8c02106a11a2e03581590171179e10d8524836f01140db407f8bce01fa05cc0b90cf70edc04e45f9845e02722f6c6650bd9178e2fc85e28c570a7c14346278c4e1a2c315423d847a02721d0c06f074117ae2f5807e8bcb01fc2f286890bc601422f4c5e9036d19ce34686730a99046e08d813e8bff18fc2ff46238cf6188a0ebc06503ad29ae340861a94d315ac2cb46818d061a0231bc68d0c6d295e52b82608b6315d422185b094cf0984308861f0d0e1662532c46d14c712dc517468f8d221a3c52d4a6187720272301ca570b2d045601681148bf7180c11345f7944a19322ecc54d14c219321cec06f0739174e015802d0285000e2fb85fb0ba617642f1862900060142302c68b0c09189603783b5013917be33d85ee8007000c1ad407780d201da03ac06900e917e634486248be317c433285f894c31a443384a5f8d261976346865c8bd317ec03f85d90bd119b6112860380fe180c34485e48bbb17743364a2b8ad628aa30ac5c50a0e16f22efc5df0c2917862f0868e94bb03ec1454a5b8ad616c252cc59904c6295e33f860b8d1a182a52ac56914a917862f0867d0b312956126826c94a715ac2cc4a518aee16c2157c2d101c60aba309c6910c250abe2b2824f055e09b2527c68f0d221822526c24b04c519d633a854c949715fc2de46398d2218e2524c2c5058e096c0f2460d8d061832523c24504620272522c18704360792333c57d01e60ffa10bc21703c90f6e2d6852f0d1e1a4433343d387a602241ed4a438b861672520c57705c209ea51fc2c5059201b40c0821903c928f617482c491df15a415282d304d5238e47188eb91de12d426088ea91df23bc25b88e891c7238c47084bb11bd28ee16782c89473171c16a85a8822b0124057811500bd28de166824f04d528d60478095004911761e2809c88b3117404c845894670b742d44a3185ae16a2517c597091628b633f864f8d1a193a515c597145316bc513c67d144b1a443474a238ade1662510c5710b31287e2cc854704c128760c182170385) (ReplayFast.packedGroup 6 0x12721bdc04f0096279c4ef89d106f6100a24ec10b021a270224dc1070122020c29b429d86ae041c10280950122020c2048461053a127424d8537856605e224ec091012a11840838015001214dc07582a9052e127229bc04b009214dc4bd810912d914de02586c1021e26d224ec091012a118425081070126012c00a8009060611a424e86c1021e1afc4da449d809601244bd82771331126e025804913121b044e8429d853a0d5c0488205012a102423084a1009e013402486670d72126c359849d0a6e074224dc091012a118402586b6853b0d5c0488205012a1024230804b09360a7433386b90d6f1b244ed86fe853b0814048809508121184041804b053a0f5c4f1429d840a024404a840908c20d5c0838049002a002436086cd053a0aa458b80eb01e625b437780d50d6d1b36048809508c2041c0418049002a00240bc898902121afc4b646c1820e024404180150012042c08682b302f2270435fc2ad01d512860838091010601340258049002a00244c689d7021604344fc89c513da03ac154817889370254049804f009a1264291849d13fe27ec24d8a00893b1284508849d1425128624f84a114351ace027804d142e283c24f89fc86af2c6c15b8667162e081435c8667012202542068461081e024c34d86b30606281435f86c106ae1ac2360c6dd05c21b2a35fc6d105c21c1a35cc0950126013c02685810b3a12c425985c914dd1ace0488205012a1034230869b15d6160435886b306ae1ad638284330df51ace20789d88d631bf421986ee8d37013c5034667809a012c2c282550515191e1708a510c8b0c1c30e8698840b2c641028b1a869f0b44095813e840b08141a7862d054215fc57e82ad1632013c0268049002a0024234864702d21ae434d80eb0d46199c32280d50d7e25b42dc84b28d3701340258049002a00244b9810901d62592323c57f0c5a2bf4102834f055a2c640268049002a002435886470da203ac3518b1d0ccf013c0248015001203ac35180d512d6127c4b746478c5a0ab42bf8afd0d620a841028469069e2c64027804d0092005400484b301d61a8c06a896d12ca16e4322c04b0092005400480eb0d4603544b1827712d111a636381690d8108161a780911632020c2bf862d15fa05e415082ad012a013c026804912fe262c4c389851312127c23486470d9227941ec8409040a1912323c57f163218b4150809101062bf40bc834f009226240278985131601344bf849f009625c41568277130616e425986be88d301240278985131601344bf849f009625c434e86a704ee12cc2dc8982869f18b4150857f15fa0ab458c804d009226b41a786a50d3e1a74234869a869f18b4156857f15fa0a844d68645069e2c6410284090dae1b0c32386b28c97182c1314645809a012435a86f10d8a1b34234c46904961914325860b0c3a0984185818b04420732102c015001203ac048808302f2013c026820501aa26fc4e189b9093e1afc4d584b2840b1adc35c86af07be11a410286669357013402589c1135626e42dc89bd04ee10cc36349ad802a2c64004862d055a03ac041857f15fa0a8404a804b0d4626b435f89e516420f5c4d949ad9642013c026804b021a043c4d689b1093e26da201c6d70d4205a4365434f802a2c64004862d055a03ac04880830afe2bf40bc82a100960dc4209834f0d7e27a43518403164310cc3524403821a043c4db837b080527a61b8809501060f54027804d13d227cc24f89f6869f0dc404a80830096005c0048b1513ca0d3c1ec8b1b06fa26ce086810f13650df64f8837d13ed1afe38286a70da21afc36486fb02d2191e12580d508d2098c3068646963f1bf40b486ce93cb013c0268507096527764ee837b13c92c7606a89648d471a8c37881690d9927be026804b049a0a2a4ecc6d508661b5a4cac04b009227644ca810d13dd2c6e35284330d452c6615b862c962f1b1c21986c4962b013c026864388e612c2316c57f1485081631c8642808f081402341898aba15840c4417b859e0b12053c17b041e06da015c02b014e017a311c3ab07460e441a286230c5927a64f4837913d529e62e28a789627144c23d84aa9623162c2de454185a216a2088c111020914f629e85a10a8129ae0b48a6b0b35134e1df84d306720e6a561c2cb15851c265888b130e1203543bb4b1381a2035c3954b118e1a1d2406987ee961f19fc3278488961b0b2c2d44b0b8a0e2c262c385ba960f15b42ca42658a920992582c341160711bc244436981f616442058368852b0a54562436987d610941b4840696030cfc262848895ff132452f85ac95fb0acc5754a738b4e0504539813e95f711cc2474ab18922123c01e8ab0956b11bc55a84c895f313b423884c895ef0d1c1a4802486a300341a84af585c20c22335c61f0cd52bce2c08aea95e311bc24586558c2219520d5c06900da13a40d581fe95df067413846358c6a18e41ff46158b0e1852576c06f00d610a24edc0f313b52bae2e5859c89b7137c26d45df8872177a574c4eb0b5d2b9e06a8a5895cb06840fb4ae380d201ac0a14ae188de122a2efc6e908661b8226dc06f00da136a13ec57104fa16642ef868695bf01bc035868c95bb01a4035814095b7158c0c382c895b315cc2d74ad782a2027256ac0b515a7054c04e4ad18612186e30c861b0c161a0450f4acf805e)) (q (ReplayFast.packedGroup 6 0x295a027c04f0b311c1604c83028dff130426188a88dfb15ac54346fb85aa1aa2377c65f0c3e2c0a140c2e105011b7601086db802203aa1f6c3ed00491b5e11b82008dab15dc17085ae8da305ac04e46cf8382012a048c4710ada0242366c3390656123a0c3c18703021242365c56d08462be2364c4bb160d1b1e0aa80c702651b1652b859a8d871974334852e8d8315cc27a85ac8d7f1afc49142f785ee0a2235fc4f512391ae627784f7129d1ade27784f7123d013e027867e8d6b15fc53c46b194f2171435840ff87de03fc55546b38aca2aca358c54f0b511abe2608a2e8d5708e410046a98aca2aea353c303022e0a2a351c4ed12411a3e34785988d430b5454c469f8302125234ec4ef145517862f085b08127024c510469b944e2882348c4f515b10dde11d83768ceb12fc4a3466783421252330ca8b160d19660d084968cab068424846238afe16fa1bec4b506f917b60d185ec8757030432c429d896a0a7213bc4b704ed03ce2b980f286470c8c31142b789c60ada1bac3ab06e90cf60ac833c8c7f0b6c55f414f8b9a19d2088c14f022118ee25a8ac08c6b0b84528461782be198226ac2cb1479127e2e3849e893b093c24e41ab85b206aa14ac0e305290e7e2e28b0a873b1354522407b8b86292a03cc4e709be17cc03d808900f201dc2998011073d01ee27384df0be60e741cd8533002201ea2f9c4b30a9a01da2bcc39d07360cdc54f454d801e00442a3c1e501360e6a15fc5a10b7617042ac82bf084d14de09584288a67169c28ec12b0a37109c2b082c88967021c04481e500460e6a257c255050d1286159862c893f0bbc588449d859a0b0a234c5890d21108e5458598880b157c258440388ea138424843ff8a66151c2cd43db849e0b3416243c7878a057c2dc845e87231134076437f8af215bc2ba895e86f711fc01243778b9a14fa1bac32307460e4210bc30305960b220c1c183042d0cf61de842308bd0cee28d809b0a390ade0ef81f8853b11b456084f50c2d09de2b6846d161e165a139c5e10b59083e2e285a8841b164414742058d0a166a0dcc4490c7e17ca0dbc63707f501d609d807481e713d425140a18d1e29a204ac12b04aa0b12049c67f0c162932048c5950c6219f2041c473092101462e68b0c809f182c133404b8966155c25740498ad616b2004c58713c900161938390800711b42444001894208140498001081227640488083020e05e400a800906fe0adc2028109000603ac156804f0092264c1bb89968007013c024896f06ee25aa000c00101261ac407980910942020c0838179002a00240018433053a1b12001c107002a002414e86c6800309cc24e80910942020c049810702f208141e3804f009206e40008403021e0e2c351833b163e15f41ef863507f5000605080950122013c026804b13a2274c4e789c908c20eb424f8003000208340db4001800a000402841b9840a09cc050849d012212840418093020e05e404a804f009a012c13b89d113a6273c4e48461075a127c00181b9041b083c10689d50b72273213bc09101060f6a139c0910942020c049810702f20254025804904e625ec4b8833d08c22c7c52186a307be14dc025804912fa013c4bc804d12e6127c048809512f611842be86b507fe12c4259863b08d616e42a6827512ed09ce04884a10106024c0838179009e0134024846904e603cc36786fd163e0dd44c5897f130a0cf424f82770d6a0dec4c14469812212840418093020e05e404a804f009a012400a800908d226244c5897f130a0cf4230849f14860ab415086af0d9212cc36280eb01aa26aa234c0910942020c04983db820e05e400a800908d20a761ed80eb05420a7224ec0910942020c049810702f2081404a849d067a1184521837f056e2c7c20280f30a6f0a842344405809e012c024897d06ee25e21bfc04f00960dfc1bc89e1021a27d215bc04f0092262c1bb898481270adc1028093093a025404885370c5a1724230840d0809024e25080950126024415b862d0cce0c0c32a86dd0d521b2c35082e1081a11845024655812212840498303012a1024207869f08c21aac34e82e114090ade15b8b1a89430acc25085cb040a16742c0833d093a1a9c32a869a8d531a7420786c28cab013432a89f88d4f1b6c20786a68d4b1394247467585aa08ec18f429d8096012414e44a18b960acc2ce8581067a1a6c25086b50cab127c504449d809e012424e8a1106fe267a29bc2050092167419e869b093b0de41bb89a4893713a42d444058d4a0f3435443db8b0a0a5c4f743d9849619d21eac66f04c10df632a8ac086f71984259433d812a02442c1833c86eb02440418049020e05a40bc898886af15cc27a83da867b15fc230429d853a0cf44b3804b009204244ba433d80960a740248980853b0a74086810f135d0a764dd810b139508161028357053a0dec04a809108c2101424d83d907aa0acc083804f009a005c004834d06ea12744fb89f313e227ac1be849f0daa1b6c58a833c893b041c027804b021a27742014375809e01244c389a3133a266c1ba8402893702540488461080a041c041817905660f621eac09501060f521bdc29d06ae041c209858306f60f6608380950122020c2ce8aeb0b9205e41ec899486f70a741ab8049012a020c24d837b07aa26821bdc2b3020e0054004837b0d7e) (ReplayFast.packedGroup 6 0xb444bb89b9024604124e5c25b04ba00924e4c1790281271616382c500da156c4dd49c185d20c624dfc13f028602a40bc4817886a10b440b49bd834e124a4ddc5c705d22924163821b0b7920a62b78571105126e612a82f90b162344147439d85860e742b149b58b8e0ba42df420f8ace139410749b389de0122366c42b077a1b341cd49b18ace096c23c856283eb11c427b81f515b126be0ba831a935b163c0e084730959191632285ae92ff123c4bf84969357215443f8223098e26824d2c445009126865668a68933f12c425683c306cd267604b815f14911f7e0ea87de932f20b421888188c3f0b8c56185910c3d260e0678161027d25de12a82f9058925ce12a82f905850ffe11183cd098e0ffa4adc90d0872235a481c1850575229e21689028d63170c35848a5914e130426388a4914f256c26288a6908b15ac2b8884492d7088c0c883d8927b040c203493b886a10b4465492589d614ea47fc4e7152d1d3621b874c919f233c218842d11b5233e49e8435119d23460c182c28d3f1a7c463c2c9058a08640f248c5885a10d446847f9849629623f3c8dd086224fa3efc2df058d1e5e2af82c28f2b1314517478b88f20664248477f8b1a158a3b8c29f0a651da63b48771086a1e2a3b4c43d086e236a232c2e114420a0433e8465144a29423a3c747086a10dc3b4475990aa10f43ac474791a610f43c247418e821f7421e87468e8310d421b87408d9b139436647758aca09542c285628c47188c0f247738f5a10b43d7437789ce0dda3b6c30305851d9e480843111691d9647f84d3886222ca03cc4d300f219823a8c2e107b11d3e3768b028cc31984218842d11611d0e45a843512151986457843511f907ae0f584b70cc11cee21d875a8d6b10bc21c88c68d3f156c255466381aa013a311c4790d3d183621784331275151e1258673153514ce0e0897689a701e413b42bf886610bc49e42bd885e10cc3fc4277885e10e421988c4830f10e446e4079830e16842d284e709ca01e413b839f12be0af415f853309a61cec3a187770ef21d443bf819108de1d92299c7b10fe6245c48e8823124a06442bd8a6489a7198c3b9897284ef061c273899700f21dd403c896a81271f6421e874280f3061c27285a50b421d9c1cf82bd057e01e421d878f0eda1e5c13b879480f3061c3b382bf0b42169415e843b09a6151c03c84390ee101e62d0895f073e01e4049846f032210e430642bf8a6615e41df82be8c1b1dac3b2874e812716844af84e50b4e024c30645478872139c21987a6812704ac0a180cf0125134e2d085a5057a0e7c272838d09a610e43f344d38fbe10e43a085470a6619fc0ea8982857b15fc31186b50b760e6c2698337084e0af42b14767830e139c4cb8766933710e421d87409333110c2d64997830a14ca3efc4390fbd1f8621c87e0932b10e43f44993825e0bf421385590b7d26360b08a90931311b42b68a62930f092c2bd8630930b090c2a149838cba2a124c0c241062d25fe2af8a3e92f709542c7828a92eb06444b8c70714411ffe0c8877b8496299a39cc4330eb112362cc867f0c9e182c24683f904cd024e219809310651a9e168812b0d4d1a862e4851c8c3f060c14c84ae8617058418545f9848617e2300c4c5160914762c2851c8a9b201c27b87fe8a3b0a842ce41878d420e340c385c5073e257c300851d0c3e153439d877b0ef21d443bb8743032211c41c9860f0c82195c24584c9096e13ac3bf86b18afe16ea2a6c6a1030e18042e2851d0c3e1ac44b885c512be0e343b98739087a11bc3d288150a9a22ea3b9c39f0e7211bc21e87a5116a20540c887658af6298a39cc43d11651ac630f8663887a1f6230fc1870c021d9a2a6c191049615fc2a682608c1b10e43b4460185a21ac42bc454d8c1e195c2dd84eb0991151e3f089670fbd061e0c382bb0a8e1dd40c3896b0a8f0aec3b3451d8d9a25d41cd43a983220e4e125826085770b4428e41eb88e213dc26441878d420e340ea8547030e0aec4b5897f030a07ac3bd41858a8e15342f9818300de15e4168812b0db2050404d8099072628d42138143149206142ac80eb0222045c0b9873883d71cec3b2877703222a1432f86630c3e180424683a903d50aee15d84390866236c30688d68d4f109c2a985a88c1b0e340ea86a10a8e061c21c84330876234c542865f0b2618342e6897b0ee518362f9854d0a8e10e421987dd030601bc306857905a204ac36c8141013602641c98a35084e050c52481850ab203ac08886a68e730a2c181460d8d02183421d84390e72064450f497f8d42151c2a685f30e860b44095814102860464075497b82562c342a9842692f30b2c12a82e3058925de2c784ae857725dc1cd83370d660aec21349778b9225d61da83bf0a71151e00f80210a8d061e2a686cd0736061c51a46a18d4225b63b3896c92e710f445d4971916e10f43bd496d92d61dd63b284350ee925ae21b843d11611d9e21c843308761d9a211c423150925a611081f892cf12dc5834965838212c2491c237124514fe1da83bf0a7d1dce340877114a61dca4b1c55b09a90d0e1da839a84ef0d0c13b495f85f2162c2df494786620eec1cd46a1859e04ac213851b0aa60fcc19b81db0d420e6c0448099146a01cc0a1814101c205e2491c1a103f1199e195866691530f8443647078496))) (q (q (ReplayFast.packedGroup 6 0x50c35cc1190281160e0bc839085531ae446e8958801f003c13b411b84960354131400f801e0aa413b800f02361594168812b096615642b082c505920c3c575457f8866249a154c2a9081a160c2b282d102561b641f5844b0856268412e857e8553160c1548aea8b670acc57942af8222297c2d9400f801e09da151c441088624b214bc4330f59044623784ca801f046c2b282d10256003c2c186d907d6112c21589a10736093c12e80110cb61034075400f82560b4425985590ac20fcc46382c9052e003c0c182af0cb606144ce8461140a02241518077051604440a049a195b6231a0c2c12b030a10a2259c12b05a22a7c215899d13d10a5e09582d1059228fc45984b3146e267414b8a0491b710cc4f3488988662222459c2d1138a231a08dc2d102361ba409582768eeb10cc0408387886a22ca08dc49304ee04ac168811b070d1b6e09589d68be7092c1be438785a204ac3ba8387153e10ac463845108a609741cd86db137d124e156862c870f003c00f8386872304fc10cc141006603aa08dc11b0c59020604082770be60e4410c87ec8723020424987dc8433086416882770256093c1c845f38866124c040868089270b4413b812b049e08641c8ca3f04de038c1c8849308290866168824f0256268451f826f01c628dc16488c707b6159c18782190b9e16a4259899d11b628140bc89bb01121182259c4290af217cc2598099139108661ed82d1049e0b2410c8a3f146e0a5c181808502a229cc4f9431194521662187c12b05ce0c441878b0d14e602242598a6d0a6d25fe174849d12fe07924d0c4e513e525fe04d821b08d1244e1e2845a88d3171c234845b0b81240e127863f855618fa366c2a70c7d124e1568a92856b0694249420f89de26820d7c0e5035e09ba040c2d104be083c040827702561ba448182b5118e284c4ec800f003e103c07542b582560b442b0855b04ba10ac57583bd056a15fe1cd8011070f03ac32d4117870e073a040c6cd05a2045c2bf827702560e44316811b08261dd454f8081000310fc000477582560b444d5411d8cb600de01b8142822f1b3416882770256240c4f6843f133a000408b8a050ac2156c12e842b00de0ef44bf839b0b42236c008832b0b3a0474489865a822f04ac16886cd120627b412a85850eea231c4f983f3001e168446d89eb0cb6045c2ce4a1393da231c51f800f00460d342494a1195ee123a502c2c9156e0b124e2c00f003e27aa4d8c349092526ae2b083f3118e003c4f5408185a2020409589ed0ace158c4d88a9f04ba267457b89bf12272b2c249411b823a046a0c3c187122525fe4f6897f1409258e48789518872236246ec4ed12a11b36366820f0fbb10cc3ee48db85a226740a08a7300d2021c0448a490d1217cc53647dd886a1f62366c20f0d371fb4340c4390fb9083e10785ad94221b321ffc4ef0aee16b2107c27705a204ac1ff86e9120610fc107868105a204ac3748979086610d445b88bd1172205434d89b28dd30ba44e246818d0209dc09583ff12f2083c168843911ae1ba446c881912c615c448188dd087e26aa340c27702560ffc4bc820f05a227b437a890d121e207c4b1824b1206244c21f84ef00921a4c34a860b0d02098c1308a69019e062c263865b09260d2443d43ff87fe236c508c433117528261818a4893770fac2c889b0917710d445d48db87fe1b3648886238872236a107c12b05a213941078a091206188c2b086cc8c8f0ef41cd462385920b1410c862287ff09dc09582d107fe083c4bb864708660c2e09582d1086a1e9442888b9102a088c12585710615191e168827707fe083c0958977072226ec21c88290f4e215446c8647103126ee168827702560ffc4bb83911052083c3d78861121e207c323c22304960c2e2cc8a590d0e033c30e830b027d0ffe16882770256240c21f83ff1412191c2198435116e22f445c856b135713bc139464785a204ac50489bb0872235c3d388dd10aa236427782230092191c34c89ab103128264f684e50d4a27cc1a483470ac2096c12e8a35140f0e6c21549bb85a2244c37886f50f5e243443089bb121e13bc11180490c8e1a6440f89ab8c3a0954550830687ff09dc1ff84331355240e0958903085126ae1ff8a070872235c3d388dd11b213bc4d54a0785a204ac4f68a0687ff0b4409589ed1412281c43d84350f4a21441ff88b8941f10d445b4a0985a204ac4f6888b12261ebc4868861140e243c26384ef04462682503c4e5140b2ac4552842a937713944bfc9f312fe096c12e8af692c7258c4dd4a01837612c24ffc29f14b927f6239849293ef163c4fb49fb89ca020a4fcc4e5092d27de1b084b08cb704fc32d81428c47188c0f289f5801e008c1a646618062073213bc2770cc127ce4f68a3f092121ee43d8435111527c60d3849693df113436c4889885a222213dc6130366092c2b8827a93db157c23c88c693d703ac4eb499d811626724f4c3bd08c1004e035801313a1279e216890493cb272c1614907885a241a4f1c56b0ae215b442149e192f20b8c09181050509277e23884ed0995277625884ab037e14824edc4350fc9276616888c7027e050c007817500ed275e16889bf058a27560a8813e8fb710d421687da93a30b14163806d1395273e035806d058d0206040808b02f22b724e6c127118d26e61688977024e) (ReplayFast.packedGroup 6 0x2bfc275857d0a9900460118255089600442a38845096610cc41187ff0f610046011825508960044257837b0023008c00886d9087e27bc22584b302561584215838d04aa154a2d7c433086a20522a9c2d10aa610cc3d9879b073b0e745104553832210cc4b888270ad60e742cc44b38046093c3ee439d8cfe19f432e8a25150a1f7c52d430f898a1f22008c44b004609542b08011061e0e74257c42d0d3d0e76011824f0ac2004418787da86f7008c12787da80230044225802304aa151c25788c48023008c1278010861f0b4409586e909650a5e4ba8996830316342b1813988fa0dea011c13912b6008c225818102720a5c187856b0c3d0c3e47e843111610a5e14b80238a8e16bc01184b30aa60f742258139025625e416882c903aa0b1416f8a3f08de060422d883d073a29a4260830f1071187e217861e88ff11fc50045af8b5e09da30fc8fd0f72064424645af8a8e112c0c0813905a204ac01182c505920b7c0ea861f0ad616ba30fc7c110e224cc0c8856f0ddd060609c818112b5178609582c48303060422582770ad60b4409582c505920b7c0ea85ae8303060420d82978272151c3f34181852e04e40c08023127d0a5e09c800f05a2151c403863d127d04e62168138840b15ac3474185840a122a09cc1850bc2187c22586810ad604e42f086fd00461ca414b4207840e0294336472983221dec40b46fd80461f6a34fc8db052d17860c285e104ed19be2e689808bc3112c340813905a204ac51f82c505921f742a384b30aa60b7c1ee85e10cde1edc34ac5b10dfa1a52337c1d505be04ac4bc846f073a116c53484c1061e1e7a2f0c5470966154c1ee856b032210cc21a88b7025625e42a3846f158e116c260830f104916be2cc839d8cfe19f432e8a25150a296c1c6843f085106162f08185089604e4168868100461f6c14b81910ad6164449d843308de2b1c3ca84b7111224042cc8361038219f402584b1144a13ac2ae85510b5e0b7c1ce45e18d0219bc0c28277089604e4168812b147e0b1416488b305be060c34f84330ad617843d5469f825615ac168819108661bbc433846f0f2a1a7a377cad11306013a34fc84900ba0a7c0e7466f82721f720c2c6810b56112c09c8185095f10cc337442385a204ac21186d8830b0b4409582c9140a26740c2402385a204ac01188c68847113c5024139886604e215fc197034600920fac58f038211f41ae84b08273108c49d81f50846112c34081390ad61a7a09cc4af05a2130447782a5031628fc1368139153a209451088a70cfd07d6211893b0846112c340856b05a219bc14a842d10be1ca40b485990cfe19f4343865d144a18740fa830912020b7c2c782be8cdf10b440b846510bd108e22586810a8e19bc168812b147e09bc0718a370846219c397816905020a4c411442385a204ac51f8a37059207542b58423133a0a4c5024423825610a41c68422861f060c120830f03951a7e563818b11dd1a062a38623886610d445e457d928e1a7a225c681001e188c2be40238256008c36c83eb0896281a35cc2b115390046095854705a2158412a825d09662a7c2158adf0896113c50480870b060e6c008865b00ee1ae2366c59113fd19be127856905a204ac1ed82c9147e0c3c51b44af849e1b3433782d1095d1a06219857c89970a4c51b44af95860b8c1488183095e16444f043ff89de0ffc52f84ca8afb003c45d89108a8f06042a3808108931124484454783021dd21f1c433070d0f861f0845a87ab1714283839f0a7602e429c42058c820812185c6ef022106060c082fd93de09da15fc293095d06061ea82d105fa1ba4095830b030210bc495418185fa15f418582d10dd204ac1ea82bf07be06041f1842f10590f8e22d846f0c1906061ea82fd05a21ba4095818105790f5616882fd0dd204ac185857d001e243448887af11ea23f440f846f10520f8c0c083d50fd90c2e219830a88b715c42a3430b85fa0b44374812b05d20604185845b0fb515f617482d10b1626e414d84ae88b715f422d893a8afb10b4479445b8ade116c0c88ac7085a12dc26089010c2a241222dc42d0f59060617e82d10dd2048c09582e9049e12744bf818111dd0c2e16886e9001e241a17ec8d10616003c16882fd08b615f43b986810d5f1eec4ba88368d0320a4237848d03221ed43ce83df0a8d15f600788d106161a0417e445b801e0b444aa87bf126220140c8857d0ee620ea17ec90d1222218437886f50f5e1fb447a846f032215bc51786af096e1314487890b11161854283839f05be0bf417d82f9103e24b41ec84510442116c04e477385f2162c4dc829f095d1846121845b87a214f2185c43311a2003c45d830b0c22116c3ed877311b725d440b445b8b8a0b4417c858b12ee257c2de81230a1a116a308c2d1025625dc21a87dd102a092c2b885990d0e1e940c886108617003c46888bb061610b43ed893b11b61dcc479819108de13042b78a2e8617003c46888bb05a204ac4bb830b0fb9241e0958906857f003c15f48d191a209da453c64f13ce130457088a691a3093c168800f0c7b04ac51f826f01c610522bec24b08de0f7c2be44498872234a03fc07f0c7a1122257c25511a212ba1eac19104960f52337c2d1003e27322bec57d0cde0e4a496c8fd0fda23d440f892d07c615f4125866e925b1ebc1d4881e91bb)) (q (ReplayFast.packedGroup 6 0x1de406a874a8f3b1f143ce8191106520a621c880c8d6310e4442400189b6140441480010d611bd621d843d11691b860e081d08bbf177c37a84350dc11a0e2b0842a811f01a403686828037002c00d808e916701a403685e8811f08dc0d8408b811e022a035c06d00d6095451d48a780d201b457244058ab6101228ec5c30a39223616a8a8891130704258855f050d21ee036806b059e0b1a433c06d00d61bb616582c68ccb01b403582cd155d15360ce854c8c43139c3594603898a1bb2098c2cf0262076c4f24131804a04c44e845d185b206740fc45038986140a2a7c44d0cc902be0578ace8a9315442a7836112c90fa62b88603072509862a4826086ef04ac4bc434586ee003a003c3250ba2001c31083e908620d122ecc5d90911115622a8a788b4b223426088928b3f10d445a4387870e2422117c59f0b4a0f444c241bd845e06f40e8485f8a161dea422c50b0a7520f62c7828e9053137c28085c30a7220a429d442185662a221d0c1d512d10cde19b8421074120ee3428596906f164c20c479f834213a4248472f8b8a141c272879f0a7116fe1e2872e88af162422b85be8d1f072c0e6805d057105660ac868e905b161c28884ac90531ac405c807a8093110402446ed8dda1802411c29314ed0d5e25a8356843701b410d877a903f163423f853f0049147e19d851f078a16fa1b7c2990382072a198c21f0a4109fe16b814083d30e34212415582fa07a410140c7818e0552016c02d01d501161dd833106dd010e021804504fd0dd629783750739072601581c88c0b139c3024819856219ba325c0d50c95205e165842708560ef4195821313a10e061c084b08d7305cc16b86b88af314fc1f78578902b062c4b848058a1212b2400c7a70f4b10cc3d247ff85c20c42335c24f11dd09be166826e8a7f11f41b184b081eb03d420343398aba109c21583390c8d140e1e5833f0a5e19ac24443af89d60c42103c53f0a06135a0a5c3af0296081a3fec16f05da0c523f9c2df03660a1a34bc6530d2d1f8e16987e28fcf0e5c212414d85960b1c18d814d0ef517de34885f70c750a461488a548fc70a4453b47b788de190432b87b709151b0e16a823b0b9a0c6a2f2c6c309910d662268a7e83c310cc431413d83c207640074133827a04ca020c0410bc90c9e1d8832706b11f7e280853a8fb711ec3d645b78256158416245598ab615640958a9f05a216da0dac1b509491f2609587c185a20b123dfc59308291dd606b8a4c8dcb092c3ba46df8dca10cc21a86de8217042c084898a8f772b045168b068f73171458847b78222062c0ea81f88de3139c2e6823b0a751b9637284390de11ed61678a8c8f631eb40ef87968f5b138c547429d8ae60a72394c5c70e51153616d854c857b0b4c15e41af85b606ba336c4e90cb10ade16782b6833713a40cd4239859a19b2115c239045602723d5c2d915791e7e1cf85070c2a02e429d479b891e1e2c57b479585b216a23bdc0b714c11dd60688a588ee7143454a472f842a2b52178c2f305e20272394c2cb13811bf612c82570b1e2c5423981f515ee26f41f746ab80e21aaa377c0870112148204bc09701321482374c06b00de10aa368c5a30a85022e035806f011629b4576468981ee0a2a046c22f0a1614f2009c2d100d601b4045808d0d12004a23cc4e50ace11e416e81a1046e125c24882010abe155c53d4477892e124423b834c8d8b21ec219843910fd1abe2c784b088f31394007847515622a942258276833711e40cd84908d3f00ec075437f804a049c4e8405186fe0142311c151140903862728490807f038401f41878c46061a347c15f05891a062d1853a8ce310cc21a8850873304a41cc415582aa0412336c24f04d903d60aa80c7020502f605e80f48ccf0a2c143815b82b6041232ac9e9085518f62bb8aa68c3f0fcc094861f0c8e10aa30fc425084e0e6c0948a348b730494213457d8b1e0fbc2b145258516032e065856288bf12442af847708f209bc129c0df00490946128825300490fbe12b83ee88b3021c044852487df096401243118ad60c42139c56b04e50f1e2c883ef04b2158a106c3c708be11640ae820c8af3164452e455381f60a122a6c0e304e104060808aaa82f3022404c81788a8f05c4368451b8286237456544b388ea138c32a445d80e205021ccc3f3084d01462b68936802f0b7423a84e303be136400b83990256146c163821f0b72057c344401788ea138c0ef84d909ba0efc03782dd0ace008c00b855b073204ac28d82c700a2117458a86708733077c23a84e309ba13641df86670731084e1728212802f01bc16e8a3b0586048c09582e5013a005c1cc402385ba01c411c81fc8033006401144af88de2c02246c4f51415112e095842a87c31ff421887e8873b11bc26442bd854a2a720c2c1910d8a15240c242978ade1232135c2bf04d5096e170830681031f8c21c87f28047002c0758ae2802315e429b400f801e02042248775001f003c011824f04aa004412d88010d5e255212dc44b0022008c12a825b057a11bc14b87af0f3a0f843dc42bd84b6112c2a38011004609542b0812b153e10ac21f838d05a20af40c8897106f7207c21c8818857b1e741ce87c084b70044011824f0fda0af422580110046093c12a87c50ae2151c403846f04b6157c2b082d102562a7c215843f071a) (ReplayFast.packedGroup 6 0xd1236fc2e90b8e26d448985bc80771b7c01d47bb8dbe1eea1f9c6df07e508fe36f823e92b31b7c4ac41ad8dbe06b2416c6df1059087e36f821e81771b7c05d45f98dbe17e218cc6df063101be36f806e87db1b7c1f641398dbe04e20c0c6df0301034e36f80d28af31b7c2bc46798dbe19e2178c6df05e1189636f8624865f1b7c19741318dbe04c22bec6df0af908f636f823c8e5f1b7c397481f8dbe207a42fc6df10bd086e36f821a92ab1b7c4f2422b8dbe08aa3bdc6df0ef5205e36f88168ee71b7c3b9479b8dbe1e6a0a6c6df02990dfe36f837e8a8f1b7c2a3445f8dbe117a109c6df0425094636f825087df1b7c1f742bf8dbe0afa46dc6df13951e8e36f89d08f2b1b7c57b46d38dbe1b4a116c6df0459178e36f85e28cf71b7c33d45ed8dbe17b2345c6df0d15187e36f8a46813b1b7c04e40258dbe0092004c4e70011136e12782ab0f550ef621783bc89af10ec3d1432188662132169c5c50f2904fe36f82ef027d045615282d30466067408a40b98dbe137c28085c50a721f7c26d832109ae02e42ab861e8b771b7c2c58b11017216ea08ac95503a6045418f47a388721d7a1d1c2cf07451e5e0ef879711b5196e40989750f4516de16885b70895133e36f82cd0256196c54f80e5007501ee03d84cf058d258621c88828fcf1b7c1f987e70049196e137824f059a04ac01a8aa30cb5257629b86a709a20aea452c2d115591dc617c877089071b7c24141a9835215b2135c6df04d517a603885e88fbf137c3ef472989c616a22b6c6df05762a7c0ed83f284a71b7c07282528193032408242a78b9a0d4a08cc2a704720464394409585a2025224dc4bb0ada13b424d482b849e17823cac4e70f291226276852e88bb11b425a848882eb05d422e403b8ac20fcc0f182c8806f00ec01b43a389c6077c55182c70aaa157c12a815f0b5216d43d6423f85960ba44e7823e82ef0ac40bb431789da0e8c29742f1862e0bc44b24015804200544b485ed10451bfe452895d0dfe2582030c06100ce26a22b7c56f10551eee2b183f387e60fc4012452d887a22e20aac56d09da259c24987bb09361a140aa85dd014a14ba295c8db077e1eb20f7c1ef0d1d14a629489910a5a268a294c5290a56263a2f4c2cf03be17a24aac2d915dd236615489528d9325543b7843711b103361f980cc8c4f220445a834111bd0e8e1d184c889271b2454589de864f124c20a4005800a189c19347df8b8a1f7a0d6c4e9035a066c57b496985262b12387c55b0abe12b22d1c23705ba168c2d381a10e1d1d8e21a876a8e1f27e41a980ad0e1d125e21d8762835b123c11e81ad092d25660ca819f004921c63b184c50f251d763ae843710e1255621a843d0f11248e5128ad8913f270c08589d28e7310ec39c489d88662562416c55f04b22842415c5710ad620aa10fc0b7043d1ff62b989688aeb15d44cc46ab85ae26ba210c2d50841081e26f820687ab007c1ea43b185ae1aaa004c0090c2900161d8800481970eb4065461f8b8a25521b1c58d06c51536155854c8c0b11ec416453f8476181214dc58d0a7d007614d87fc8017007400540518b260142292c4e114e111562c4845488bf0b6c22f437f85a20dfa211c2590a4908361e2820c87ab003430f43ab93de108a004c00907a9004e00683aa8017002c00940518ad6014244bc453132519be27489228373225c44f8443113902a60dc80bc80eb02a403a462182de0c5209fc299027d02ee378866f1275016602c8071017512e616e862089372b342cb437386e612e21dcc5670935087e1dc821e897311b425c84a282ff0b542e6817e92d311c427b84a491a3113c2dc472d8256196a359c2d10d651c3e16782008cdf0ee416a866f153a02dc10f469789ea1a4434b84a48a23144403d470b8316262211fc2e9027f04fc4da417782ee08fa1b4c44d06d109860c8864f0c160984245454588d6151457484d88d4b234425645bf91c210e448c423f847e0c7a22bc959086624a218cc55f04b2095c57b86a4862f0bc422b8772827f171c18c83170b7e16f2069c0e501be04e2068c70b01a2034c06b870e81a31cb406887f0807313bc0884033828200cc09f4035807200d40a143ed818a0fb237dc4e30df525962c485c50b79257e27181df059e07fa132c64f0c16099424541a981ca06a236bc4e7033e1b5a4adc0e504dd255628085bc8f371e6c3c5823d15ee27c21c9c393149e1b5217bc0f904aa0bda49fc4ff0fb524ee2e684e70476150a33cc5050cf124de23989b0926708d40e6493185ba04fa496c3610d9d0d8e23e8363095524ae24885a714ed21f616c819d104506a60d4826e877b10e443e406f80de0ef4569417f84760c5a026c04d02fd1e562b48794922313b425e852e920f095447a449589d2125247ac2d111e923fe05185fa91eb2a7c47a844a91fb11bc22d464b8496192c33f8a2291eb05644f448f382be118246dc4e303be1372468c55f0aae0a1a463c4e90342020a10fc21f15ad04ce0618132918b0b5c18d429185a60a422fec33b0a460efc26e426f849e09ba0bfc17f065d0c862dd855709ad032e1b9832081930324065432f865e17f219bc5c511fd01e60ef8079077a0cda45dc0f9051102ce12185430166074a2e8c4e7046e17423e2c2cf0f89115e2e284568037006c0ff47c59476055c161470b8e16)))) (q (q (q (ReplayFast.packedGroup 6 0x123a00fc01308f20edc00f801308f212fc106821882ff173416f830d124a0c420a7c14f0bbe1bc449d821f02fd007e2c9801f0821093613380cf04990bde21c876a85db1bd43bc42eb88761d2a15ec9150872237a143c4391101004e1438449050e004c25b82428517131433a428787c6004c25b827f8866167a126c24d0129095e36c87fa8487235421c890a84331e1c21d890a841b10dc3b141b18bbe139c1168542824b05b416b8125006601dc13f415b87d62342082c6dd01d20f540928218820314241b284aa81ff173427585090a160c4430f809d05be1aaa07dc5cd0bbe187c422809c81f30c0417f80c081df169c36840c1879e0f4404e40598a8e02741168058815f169c340405590921314431401f815e20da009c013015e007c41b403d807a198200fc15b0026163c0e083610a9224b400f847f080a141c28580550182113c10640c182b6177c04e85f900b60f440e6838b06a20cba02ac92d0a1620a42ae81c1003e0d842ef80ff0202207c04e85f900aa0f440e6803d071502be0e080fb053e25ea02bc30f0f9900be2c98416803b26543fb401382b603bc00e8012803f14241af804a803b07042c785df0532090405d836f0dc200bc060801d003e02bc15e81b0803b0a6412086e106de00bc0e0858f0bbe096407c801d00ae04e417588050139030601782990382163c0fa805d0182007c0d840ef8382163c2ef8507073e185418082ff095a012c23e83c106ce184404e40538fa613143f740158fae13144054013820a03bc00a80130e81005602980150fd903be029810501de090c00984370e89090e00a87ea81df03bc08282430026201a121c10500a6090c009874c848700543fb41e190d6131442540ef8382294c33e8639144a15ac34a857508860b7c275870f01de012a0dec895098a246a0ddc737098a1c7a082c1050f7d03be1aa883d01de1002082c105037a073c26281ba839f078443741bd82b603e416f829f00ba06f4370823704860bdc3ae87590d2a10dc3ab410582b60cd407c82df053e01740e7401f803e095c14381050515014e3df81c10b1e056c2ef829f04b203e417e82ed05d60904370805700a6027409c880485fb0bf419ac593082103e614f81c10b1e177c3158889050a1c3c1e180f90a1602742fc80570dc10bf617e815a839f070437081cf0442062c19a42fd83ea07042c785df053e017412c81bd0dc2073c11b824303160afc17e82df05ee08844cd83350e710bde2c7825505a20bdc00786d309be0eea17ec29f0382163c2ef8889050a0d7c3f1415b851e056c25b84c1129e164c21a88ea852f10cc4a7415b82b61154147415b851e130426285a5002a0a3c26083af051e13040e0815b06c2101436682970547243c21a88b8852f0a3c260815b052e15ac17e889c852f130414b84330e610a5e06a81b78b32013c52c867f090e152c0db427388721f92126c98d069d056e14784b70982056c30d894e82b70a3c26286c502b60a3c26084370876243a0adc24d051e1304139815b0f1210cc3be415b802a070414784c1075e0a3c2608a530cfe18dc2c7845709d612b42ae847b02b624bc487873107be035414b848707f5056e2d5815b120e0b7c151820488af0c4416f815a849b09cc147824d08a90ebe4ed8802852307042ef8291039d093614784c10382163c1d7824d12510ebe0e0858f049a227214bc433125e0a5c4a9427383820a3c260829f075e1e243c1877104e61e621d7c457053e01740e081cf0b1e09642ef81f512b207042c7800f0a6611ec16f83af0959115e14784c10ee2115a009c293002517b621d874884b30964344415b84aa056c3e0429588722392147c3e30891093612a82d112ee0be40adc0c7051d04a617c8094819b04a406640158b1e0a5416d824d0bbe25a400a8293104607042f6828705160a6c0ad46af886a2382352c2df01290416176810484e7163c2218273040a13ac16f86a48c37164c21a88e2866b186c183426b80b624ca009ca37034621f4166856904aa177c2c781c10516004c1358139066a1aba148c29103ea07042c7805500b60fbc143828b05fe29d2148c35f0a2e1b3a060c24d05221dfc060828a8ccf108c3334829838227da3f1c0f901391ec645084c712951e3622182728eff0afc3f1475f8ebe24523b0c43b0f091d7e21d878c8bc30b3c3d840c3854a08e412788ef032e068c1a2856907da039c0c080d308f6037406145a5910610e42d240e787da1dfa061c24f059623bc15281a3147e08e406180e6868b093c15287aa801719f4512867f0cba182c095800b05a218d421f8a9f057614dc2b081d5071a17845028a8502a20d1401980cf00762934040471b82560b44127882b0352057c502428d84820a3429e44ff89fe2aa2222c4390fa106e60dc8441088a226236fc4390e351b260a383b309fa059c217807e8b8320a440745138a26145404e43bb8a262c4c1dd8a828aaf0ac405d4469856222321dbc3b7087a10dc43f445589821b221dbc761086a1d7a10ec229046a027202fc087043a017c0e6422b824608aa0ddc847086a21320c4c1bb031102c60e781cb006202c402f434582ae2752178c241040f0ba443385c70d56081c22a82f0840f0ba443385c7118a1aac103816d0ab21dcc2de420785d2219c2e388c50d5605b43b986df08d217042ab83b7040e) (ReplayFast.packedGroup 6 0x19c16f8013014e0ff405586f90dee1cac48b80550ffe0a0410284fd09f6051c0b3816909a601fa055c0ab0876119400787848157003c39d40a790420206219883280cf004c05485df0186020424e8183053607541ed858d07fa029c03386f90dee1cac02a8a2105c21ffc140867f040a13ac27e84fb02c6059c0b4865d095a01fc235841d0999029e2ef88750e661ffc140816509d61e3c256812701a60afc13740678026020424e818303aa16341fe80a705c21ffc5108281040a13ac27e84fb0cfe1a1c2328439085e051c256865d0c3a11ac18384cd0146019c375807e814f0b3421d875b085e20ac4364081859a208421d842f0ea620ac4174051809e177c1558569049e28dc11c81970346037409c80e6809f013c0de8015052a004c262865a809f20dc083804f093202a404080510d89020616f80130102014c102843b085e10fc12b87488103029c0554051898e02a4028880900a61ae42f64051898e02a408382df0ad60ff4009859301021bfc41f891904960142040c6b9010102ce158801304821ae4057897114a6062c33e827b039502be410843b0ea502a626280b2810316342ef82b105ca09042e682cb063e05dc109850902020d941b1853d0aba157c2a883430cf6101c4d08a810d8d013e36280a907fa126400984c514a602d433e8a25009e014c38680810f8e1af435d87cd0ffe0a0431a84650d91013e009856b009e092c52c80af014e0a04170810904f902d600984c5098e15ac05a8809107e246402f8734816b02d4029800f0bd902d6009804f04961734120856b0bbe296438488c502da03fc29e828d076a2a0413b404f8ad61c4441080d508661e7402740a981521b12059c00f076d02a608383fd0932004c26284c714a619fc33e86870c16289430e80a90156029c02980810d7a1aec3e682810daa18d412d814708ca10bc27d84fd014601fa053ca530cfa184c512867f0c160ff4125897104c602bc36a86350c7a29040a480bd0be2029a057ca530cfe182c4318775001e1d6a055c8210876003c3a940a9812e202441f89190eea003c3c840978562177c40c824101de02bc18a862110bd017e1258ae680a3296413e8311040a0524219842f09f602a200fc2dd0771004e0288593082a004c00f80ab053e02cc02f81a70332025c2c585df09ca171418c820d01ee096414481c501f20d4a02fc0ab003e004c02f80968167164c028841080bf1394064850d00be171414f858b0bbe0384059855f013a0c0445d40ab802611cc0558293034a24aa055c01f002602ac0cc81a70bbe11cc2c58567016a1bf410c40b58bbe007c009872f0d8a131c15140ab803e004c4d685190b16070432188c70bbe1cbc23980510ace020c4fe85a7019a0ca41c1813f052224dc2be81cd053e02ac12380b5018a05144b640cd88e6190c194899e819317142ef85390b7614ea028c21f00a2025e19782a280bf0bfc28787b880a3004c00f858b02420704321894706b209da00fc01f0026017c0288097020e033420181a501a21fd43fb84bb01921fc2068c013019a100c0d2805101a212ec3f080970026033420181a5020e014402f89950193004c20181a70a4a138423a85670bbe163c0e089ad01b6190c275832906220bf41f782df019220f2068c013066a034206dc52509c211d42b3858f0382190c211832905f90346028801f04e5014602f801304be0c3c25d8097020e033423a84030f3e062c0d380db00a21664331867f0c16099c06780d105a21cb43b340db80260d3c066c30f0976017c11e80510b3219f451280cd123a248447c84ef1572269416f8901012a0bb2066c051085e166433e8a25087610e447388ed0ed623243528ab8812f033418784bb00be004c04b874309c20a142924097819a0c3c25d809712422474277805f097623e43c6890a812f131c02f801f0026177c2c781c1135a03f432186ef012e1c741e1809d0662085408940cd861e0d541a8801309c21e2c25d85df01b61e6c416842f087210ec39288c9019a1daa1aac30f06aa0cba06dc4bb098e0a1a066c0f701b603321aac05f003e004c1aa80fd935a163c0e0864307860cc42ef86fd0c5603f21aac013135a163c0e086430786007c37785df012e027410a8331098e044c36f435180260d3e29284e100be0a162c781c107760d6c321423d80be007c00985670bbe163c23981c1135a190c37780970786027419882150226095411e411383820a7c14281130dc10cd614981a5146d017e00f801300be0c3c197c4bb04ff09fc121430f803e0a8e151830d88662542090c5910ace177c27084030a4a04843c58255065d0a0e007896c80bf16442b385df08e607044d688290c860a6c1b283c705060bf401284e100be1482012c1a70332009202fc21513fa00f402f42fd8bbe020c3c581a700490a0e2c881c10c860d944d685df053e154c2bc8331034e100a0f4c43f03d103f6239858f0ace190c256835f04790316062869e81930a0c07e80c8852f0a5c48f423d8b1e025c19880c9107901de1db84bf0de9007e00f801309ca177c3cd802112da01dc259817080ef164c03b8415043f004c00f84e50bbe1e6c010896d024205c61ea82768243159c23a83c680ef25b4009801f09ca177c3cd800d00ba0a7c07b80db024205c403b82d1024e237210cc7bb04ed08362ef8795047a)) (q (ReplayFast.packedGroup 6 0x15b40258153128e0e6c195893107160174082400d850625b4059800b046e177c1e7800d0de2005416e84e7040e084c2f386c3058e01d40fe4015801a002c1e7828312da139c0048237029e00540c3400d81560a0c009800b12da0b7405a83cf001a09dc1d5812b04ba102c2c1400d8506164c009800b09ce25b416e8237015a048c0068151028202bc3e2825d08160e42055c283001625b405a83cf04ee164c00984e705ba08dc05680b30bbe15b405d80ab08c102ee0af800d82460b7400985930bbe003416380af028605040b58aca815b1a3c50e81f880970b74056804a816b002c1e7828312da02d4025c2370026164c2ef809d0a1606fc0ec804b0e1e1a3c1ae8a3b024e256205ac0b502be25b414180b30bbe15b413b40b592da048c005828301660b7427387c10f4615542ad855f06ba12ac29a8a3281670b7403986d6815f28740f740ad825e02b4214856102b102b6097842a801b0b3c010800d12aa1e8c0ec812d013902ae2e284e70bbe08b43b9853a8153056450240a782da0302051c6b50ec9025e010817081030e2429e4077802601da03fc013108212dc4214077906a12dc41940678fba1a6a02bc81d0872209a029c5af06f5013e02981a3032e013a02ac15b07d60e6449e405385b629f413880e504a1013e16d825304a209b2025c5df009614f40df80c0802b0b5c2e680fb02fe05b418d400b8016005402a8053009e0a1a02ac00b002a131c25f8296805713dc3ff401580aa002c00a802b001d01561db80150bbe015402b84e5034a117c070855f035d015e00584bf098a0af2015c01305b2139c2e8819d046e287410081cd03960aac0154055897e002c03b82f70ef1014621884351271013e25d8960808f0b742748050802b1b1400584c7097e0a5c027800b002a011c16e84e7097e131448a823703420146100807308ed011e23c800b00a1005602784e70016004c2c980470b4608dc32c81a10cde080450e80ad039607341538014809f003c1db84bf0016013c3f8800f05d5013e25f800b0026003c176800f009e15c43fc80d705ed013e007804e80a7223c25d889280a310cc145404f88761d52023c4bf098a1d7a017c4351035005608f82b88017002c46386c5001600bc00a847300a20ad40d285670b26177c027804680a300bc00a84c7002620943fa88150016005401784c7002620943fa89fd0106169c45c843d0efa22e4125857114b210c4067890502560472023c4c70a5a1df2017c00b008e06940178593008e002c23985670bbe27f4027c9f504de093c4ad80e301ce105a017c02f076d011e0178445001600bc1db8439008e15c44b887f90316033c4fe80830b4e047409583bc808f004c406402f802a131c007843b08721dba00ac00b08f225b2005c6c5098a131c2df800b0d8a1314004800f0e8d002e00586c5098a01fa005c00b002a013c009802f008e20840de88f700aa0b8434a8908808f002c14a804f002a002c017808103ce149c009856f0b3219f451284330872215c3ff863512921c0c3808066805f011c01782d500a217340098821022a02ea023c5cd01560454057402f92761bc4285814f09ce177c0bf86c30ef610cc0b68760801713140278013005e170400581bd110e212417086951115002e26286b10bbe004c0278015098a00bc2e0856f0016166433e8a25008e1c6c0dc86350641011e26284d68017004c26285c10ade166433e8a250186011c31a800b0371011e26281e100ae213c1ef88fc805f004c262801509ce013c2b785df04761bc449d814f0b9a13ac28585990cfe19740178047037a02d44484047898a02f444d88ab068a0f7c237845b0fad00be2628013102602f44074015809e00bc054801512061d1a00ac0a9012e013c24c80130ade029c2cc867f0c16011c0de80150eea003c3c94047801e014c2cc86870c3a19f43098a250cfe182c4b887f9008e1dd402a81370501011e12587810e7a1ab43ad818d0ffe0a0431a825b14820ecc0518447008d025e0278593012e105a057c013126a06f400a81bb0c96210204bc0a90026013c2b7809705be1ae405780538bda014a057c013015e092c0598a59037a035c43840c3898a0eda004c5df0011013e02786c5098e13140618919087610bc3c889ef1281030e02785c50a0e153c13b406789fa030a027c837009e136c03340c394421a1c30e87ff07660a0412d814711fd017e2b8805e80cf019c41b40bb94a619fc305867d0c2615ac39587ef0dca1ddc05d8055149a18f408482808177139c2ef86f1017603fc0bf816d0d8502f6529867f0cba08dc27384c50bbe1bc449d80bb0b9a13ac285817f029a07542198111114502d60bf811103aa0532033c067037a005414a8013098a22ac409846f0ae206dc1fb845a8157177c2ab4067820e013c0f383fd00ce02ac05a8a530cfe19f4343860b144a184c30e80c30d8a131c05e88768187019c02780b514a61a1c30e867d0c26289433f860b020e079c1fe8527018602f631a87ff07660a0412d81470146082411386070bde02f435e86bb0bf502f652680bd0c79030e02780670156073a05ac01310420206009808081570b3c02886c500ff1ec426386ae80cf1314362405189ce177c378893b029e08ec2e6850b02fe0c6c0b7877a809f013c0de8295098a003c24b404f80a2013c2ef80a90186) (ReplayFast.packedGroup 6 0x17e1bc8a1880b702dc1eb405186820f7c2ec404d80a2232421688d48053089409c857c800f001c029400b8c1a22da003c029000e002c21c8029800e016a00dc06d00d207fa00ac4e700da01a400d81fc800f25b4007896d000e153403382cf0052005400483e9031613a402f40158b260134167801480bf231c151827f00be0e84249407188721e9a02fc27f09360a8a026c1a109ca02cc23b4029851e04d40048007020e019c2b88ac70e9e00a42cb867f0cba0194237867d0c26182c1258a4d031e116c026804301320f941f380d880ab19c4430843910a9001e0038052805713bc107869d1366052c2974007800e003602d8439001710cc46b400792da001c005800f034a039a005c00f0b260ae40048571001616543428653000e068446380ef0ae2035a005c0070b26003c0d088c701ce0b3c056400792da003c0058071000d002e02a87bf000e0024006800b001a01342b8874f158e10e4301846f14421a1416781e707fa01fc015823709ce02043db888509ee189a015c02b11da017c474402b94421a142ee86530ae200ac03a88f080ff28842b8804d0e9e2b1c2378685059e079c05f827f14421a142ee86530ae20ff41868075805213b42498489094605f407680ca801b164c15c804d0ae210e43018a210cfe193c34282cf001a1f44046807e809b288433e857100e90036510867f0ae2180c30586c5001a01340334055800e1efc02a80930e76002c43980090ae2165433e8a250d0a194c042887909ee1ff456c82df04ea02f44548090810b002c439808505a621da042c6cb071a215c1ac8084812700242b885950cfe182c38c811b0f99015602a800b000e15c400480930872180c42340938ae2024c040c0810b29024e21c885b02aa216202ac0070ae200242c982b90b2a19fc3278b030126015407483f9138d01563df858d001215c42ca867f0c9e180421c8593057211bc3e58713108e092c06a83610ce610bc4e383dd10a61b74225864700a9024e00487bf000e024c07840ad857208dc27380ad01b503c62b885950cfa10ec39f8075849601d2049c5710b2a19f421c846f0f9621644c3842f07ba214c22589ef071a07ac42e4007850625b4003800b0f7e002404980f10d8a03dc48a80f50056246a07bca210d0a1774329867f0c9e0b642b485710e9e12bc45a80d3117208dc27387b709ee0cdc45e40f18012001c00580930f7e03c4395890914d60b8448d80f593de028a078c37114421a142ee800b0ae20024563874f0052020413b87430546106c3658323091102060408684817f08dc27385c5124a1eda049c57110c6219423785950cfe1a14327865d0bba2c0c42884af1092020418b88688103067416c82370ba2139c3db8a1d09d602040e640078ae21efc00485950cfe182c00380930fde29340078708812700242b885950cfa184c33f865d0c16193c1fe8b0315c20264007809281330ea405f400780121efc003838707fa15c42ca867f0c9e2b8458181e70cfa184c32e860b013202fe014806508de15c41258a4d031e116c0218325017e175c2ea85ff0bb6107c1ce8a850416075a003c38706e215c42ca867d0c2619fc32e860b0c9e0ff4237806516062b8403380290ae2092c526818f08b6010c05f800681b708dc27380da808303c402040e7835613a4248855f01cd01361258a4d009a0fdc04840d78546035c13f409981321f4a077c8c703420b7433684e90336045c0568211038503b60c985f50c51039e0d7845e81c71c54219871681c313b457c83a50a5d037623884f90369036e0fc8201143a072206bc471092613b424d81d5094a08840fb81b30391034e276837312210346576856c81932bb426740c595da06a2061c2d502e902f6168882a81770b3c3cb40638b961082010c02107a901860318060816b1ba440b40af90f604c2055c9cf12a9026625786030fb1023611b84e715c21edc0c584eb0102074a042c38f10d901fe3f287cb0f86017c3f44077859e01da005c28309b60a0c0ce826f049e19942b4859312da256c06f80d3082a039c005818080ef1f143b6400d801a09da03ac46f0e9e0fd431840598afe255a006c58706c20fac006400980b200242608387098201c621c843311a5017e27787fe80bb0214092405980b2231c141405b941e243202cc32f0011012e2c3804a809b10e402f8724805f00bc41c400980120a8a025c5190959003622680f501d9002e0ed818880130a0c005893b001200344b682dd09ce004c2ef8237033a02cc2e885430a7a08042e285e7013216d402e83db026609ba005c00b001200341418013046e06742e88a1d07120732004c00d05060d14141800912da003400985df0e3609da006c28312da0b74273800b0026164c2ef8237016600540068087010a02241e88071045e016c3088059036224ec10081fd05721714181819503a211641bf84a7095200841c5851b0582013200ac23709ce231c0d086590cde02b450e893b070a0732006c28312da02cc005823705ba139c00985930bbe003449d85430a7a17142758015015a062c02e801313c6012c2cc405d85ba15b409583c50c2e179c163404b8cfa2894025805d07c21ffc3e684b70f9d017633e8a250e0e012e009807f00ee012441884b7105d0056006827712da0a0c11b853d0a12177c046809d024624ec05982dd0016))) (q (q (ReplayFast.packedGroup 6 0x962c2859d0b422bec04184730aca070432184230652009201cc2550f6a00e455182f500ca01b411a85e880cb1204093848312b201cc4af405d88da0d5c0f485e480b3070402c80c700ee16142b2855d0ac2199a02cc1c112f501361a0833f011a22f445683cd08860d5a024c067032201c2021c087016500e612a82f90f6900be228809c8057077400a4023809a09fa005c03b001500561cc80ac8017002c00485df12da005401186f1019219e40b682e70d85008e00584c1054500560058009096e13142ef896d002a028c2e684df04822aa405a808109d6141401180b50182029c02e82df0622251200ac00b09820ebc260801512ea00ba00ac0151001008e3d0881112ea1f5200ec4510a2e2c22005c00b011e171c4b682e908d2007413b4015886a1ef2005c18700ce29a433e8a250cfe193c047823303ce00544b6830500160ac40b9831505be0284515843f09d6008c2d88441008600ac21a8039056e003201cc18b033e122c068846b0f5a232a005ca690cfa28940f38015060a25b40118091086a00ac01c82df014228ac34885b1087e1104275804911821b6400540498fb60164464403994d219f4512801d007222bc45b8097009100e6034806e805729a433e8a250d0a177433f865d0ad6083c56380650072063c015807d040501be21788ca803b0b5c09585b70f92007437680c30ac204f40378a9e80d329a433f82d700d2077c0c582c704ca04ac21680d50e41024600a82a28087010c21c88c30db22332021c8fb0db22412011ca690cfa184c512867f0c9e15ac0f3896d05ae0c141bd824b0086258c04884e3116601a40ef802303160b7c2a2848a812329a433e8a250d0a177404884390dce00ac46b40918de600ac486402394d219fc32782d709c601a40ef85e10316008c163863b0246144c121408f80ce0614038c09100e21eba02cc2d702560e644ae83130721015e055837e803b04ac3e0825d0721005600a82f112d90056049848512da0b5c00e801509ce08ec2e6893b0de213ac02b8a6914561a1416f808f0f6e1b0c0b6821b10be14fc38580b880af015c2b880590f6e20ea064c4e703be008a049c96d003a08ec2e680c901021bc42758505014e0b7c5158186803b25b400784df0b9a25b412080c91552150c2758505014e0b7c51580930039029e12085cd05ae219c053831a819325b435c88368157078c05540bb8dce1b8c2f5408583be1f6c28a80848173250c216894c816f2b04491864c8147028c00440b589be13fa057c57b01b902b657687e680f7169c03d40a38b8e02e43ef850109be08c412285390c4a0bcc2de831d0ab61a2c26a406989c60adc4af83b100d201cc05182130a56157c24181271545028e0ef80bb0dda17841df822a80db138c0ef87ad0f8a144c036409789d61782049c1850f5210e43d9408f82561a9c518843f0aaa028416f87c08097023c463803d8146023c2c78473007a27f40e08380807b00f4051808f08e6100c04181c113fa169c4fa804b03ca25ca01ec0a3011e163c4fd84730126100c01e89fd038226b425886ef070602cc0e6403d8806028c047858f13f6024c0e089fd135a033414d86ef069a02cc01e408f92da02b416e84e9015e028c035808f12ee049c3cd408f815a25b416e80930b26023c2e783b8811f25b40578403015a023c04b81ac8163100c00740af815e028c2c982770832164c1b48410815f164c049896d08f202bc2e7801f001d00fe039803e815f164c4b6847909c2024c2e785670a81024e4b68093014602b4119866d114e066c17180ae8127100c05180b50126171c177858b093e085412080b10a3d024e4b68479080602d411080930546003410781868163163c0e0829913fa02c42a980cc816b028c4b682d7015a13a4100829905c60c5409d8978815f0d241a3837e814709dc056896d0806001c2b384e914720ec416e812b01460ce424a8037069a0cb405a40ad88060a0a051c021011604ac19c849506920d1c3ca80d1015e236c0ed815f05ca085a049c4030011024621a87a4807700ec05b4077884e0574048403b80760ab42d6404f88a616e201dc03b034a132c01d81a50126100c003403b807602da026c5f70fe60a7201dc2930126001c332896d007602b4027403b80ee00ec13780c90316024c127896d0c7e1b6c0518989009900ee4b680770ad21994166824f01ca037c24182770ab204ac01d85628193071c30240a98442249203bc0b7055a02a403b8093000e199406580a9012601dc06440a992da003c04980a912d9032600380b7055a1da2054c277049e0b3409580a9019101de1278093033a077c15b822900ed032e38d88ce817f11bc1ff408585860c0c1618157059101fe042807f12dd02f61c68ab4816f25b4332824f009e1eac00780ad84ee026e09583f1072e10aa04cc09b0e090226044843311b20aa404c8058811302b435b86be810f021c04485228167085412340ad92521a8c4934093812604640568327012502b615280930b1208fa04cc4f51299024e15282390cd6199413481a3032e25b4049827707e623d2049c66b033a19940cb896d04a6068c1f6800f04ee0e5c22540918caa109a046c33f068222c202fca1500be269a042c89f021e04344db408189be150a03fc10b12f901d603a873107961c8a03ac3c9079a1c9a036c5fd09b1) (ReplayFast.packedGroup 5 0x22c20d801d0d8a06b41478003096a10fc00f86410ca6195c2ee845d01e602bc2648375091214c407083ad000a18bc23180a5088e02ea00fc57712da18cc1ee8a9e803b0dc400d801500320cec0448011007625b4006805300ce00840c3827f07a615dc1258471097a00740ad83eb003e0a3c001805d087e0f3453f808d0179007e1b883d3007613a433681a1008e11dc2068a1900621a7c564810300fe01d200ec27f097a0dc4022801d09d219b40d084770062017a00ec4bd06e20a3c1a5804d0a0628341e6801c80332c6400c401d9162014445f4019803625b413f82a305ba170c1dc828f002a003400880530af600ec033824b004200642f9818b003a25b415d84510045007625a847109da075450e89df0616197c32e86490ca219a406983dd0d8a013c54f826b03b200ba00dc015002225b416e85650036170c58c89ef003a014c01085a90826007c011c03b12da0b7400c812b112e0b1c1c889bf043a0bec2f18acb03ed007e1b8803b12da0b7400c802100ce0a8c463828f001a00740ea81f103da07cc095889703b222941c8809d019e00b407586dd02c2016c04f826b149a009c1cd81b30c1e182430585b700c2195c309861905be0444184827909e213cc294804101c5006e46380150022006c4b682dd0256007c0688a9f00661584034401f83aa10fc006828f0546014c05f81868037160400a801112da0b7409582bb058e0ce404c88f313ba251c3464015802225b416e856509c612cc39485c3003611ec00a81df09b2137430b833d058d005600d808b12da0b7400a8029003e1584042401b807625b400d8023005200560cf8195002900a627182dd040207ec039802a8047022c01d896d0442007c1ee828f0546014c033818704fe15dc12584f508da12d433b401f884a16e41ca821c803710fc001c28f0546014c033818704fe15dc125846d096a0d5c36086930d32193c339861d00060fd41d388b110a2119c57a401192da00442b282dd0e52170c045803880230a8c008801b03420a3a00dc011054225b416e828f004213a400f88c70cda1e2c00d85c304fe022419d8795141612f43624011801a0a842c2856512da0044010862d032a067c0c5808b030e0fcc4ac8037049200a401140378076019c578837d098609fc0fa86c4802315942c2896d05ba01ac0958129012a095416f82c903aa076c19c81870f7613bc15780370066174c21f803f02f20042047c071097225b2043c3a3057501e603c82ba810725b41bb827681030b1c16284d10d0501f627b80b680ef0684025406f8076019a036c4e50d6501a6311817a80cb15cc34b404586da01141b583330849)) (q (ReplayFast.packedGroup 4 0x14147802504fe13d42b986a50c89001600580130b5a1a841518277096a130c13f80050d89002e01d80670012015413b800312da002c2d686a10546088c008828f04c2186435283068023000c00480550076019c00585ad0d420a8c11182a104ee079c3168a030116061c012827f00861232005c00900aa09dc00181e712da164c0c28019051e19fc343803d0c1618740c5824c8013020c01d80670006079c004800b00a60a3c006c81500790026037896d05ae000c0f380090b5a1aa4270800e80130a3c4b682d700121aa42d640098b5a000c0c8827712da0b5c00384df054604ac04082df05d2061c2fb85b304fd001e00181e70505000e0018071000e12840c3896d000e12e415186fb001a0b5c2e583b9051e11bc2d98063056608cc13f82df096a01f4032818b0366072a003c5ad04ee25b41bb800b00a60a3c025803b002e062c033800907d1000e4b6800300e200442d68277000e006433e8a250252025400a818705be00342b580a1157210fc1518a9f0a6e031403c40198b3616b2003c277000616b4038896d000e005609581df010d00462d6801100ee0a3a008c009096e130413f893f0545000e0018070800b1474150840f08120162001c277011e0a8c00a800d003609fc238801100a600ec033824b0032061c4b680210112) (q (ReplayFast.packedGroup 3 0x61c008875101520e4a008c00303ce062c0248403051d0036005803b00ce00140298003030a0fa4147818b0805002e01d8067000a014c001800b051e00344ba85ac801b001c00682a309be1acc4b6400d800a014c01d80670006002402a800b051e001c0f38049044613044b584b50ea216b416f827f0a22061a005c03b00ce0014029800303ce002c00685ac801725b4001800900aa0044005822300da0a8a008c5df04ee000c0f3896d05be003c168812b0136100c01a8056801700ec033800900aa0014029800303ce25b41ec818b01610016004805504ee000c4b6800b0bbe004c2d686a105420a8c3168223030e) (ReplayFast.packedGroup 2 0x4805504ee000c4b6803b00ce001402980010546088c00382d10256002c2d68565001a1d441ec818705be170c03d85a8801b001c01d80108017002c01d8067000a014c00181e7030a0fa4147818b0079000600181e712da003c00280530076019c004805509be00342d685c90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17351 : (runProg 6 (evenMask 217) (s17351,get4 s17351 0) p17351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h84 h93 h102 h106 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s17351 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5399 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1128,Z7631,Z1128,Z1128⟩,(R Z2214 u44 44),Z3534⟩,⟨⟨(R u71 Z318 71),(R Z5658 u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1366 u28 28),(R u121 Z2550 121),Z3860⟩,⟨⟨Z538,(R Z5763 u106 106),Z538,Z538⟩,Z1598,Z2853,(R Z4649 u112 112)⟩,⟨⟨(R u65 Z843 65),(R Z6783 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u108 Z1846 108),(R u121 Z3046 121),Z5023⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5467 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2332,Z3632⟩,⟨⟨(R u7 Z341 7),(R Z5687 u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1429 84),Z2632,Z4002⟩,⟨⟨Z593,(R Z5782 u106 106),Z593,Z593⟩,(R u1 Z1663 1),Z2875,(R Z4851 u102 102)⟩,⟨⟨(R u84 Z903 84),Z6875,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1923,(R u126 Z3201 126),Z5253⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5498,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z1226 84),Z2404,Z3757⟩,⟨⟨(R u65 Z415 65),(R Z5721 u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u93 Z1490 93),Z2677,Z4318⟩,⟨⟨(R Z702 u110 110),Z5825,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1726,(R Z2929 u116 116),(R Z4941 u102 102)⟩,⟨⟨(R u84 Z952 84),Z7079,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u71 Z2021 71),(R Z3261 u125 125),(R Z5297 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5610 u106 106) u112 112),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2452 u112 112),Z3806⟩,⟨⟨Z477,(R Z5740 u102 102),Z477,Z477⟩,Z1560,(R u126 Z2803 126),(R (R Z4516 u102 102) u106 106)⟩,⟨⟨Z758,Z5869,Z758,Z758⟩,Z1799,(R u121 Z2963 121),(R Z4995 u112 112)⟩,⟨⟨(R u93 Z1064 93),(R Z7276 u116 116),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u57 Z2089 57),Z3341,(R Z5368 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5405,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1139 7),(R (R Z7766 u28 28) u116 116),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 Z2276 108),Z3563⟩,⟨⟨(R u71 Z322 71),(R Z5664 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1390,(R (R Z2581 u54 54) u58 58),Z3866⟩,⟨⟨Z547,(R (R Z5768 u106 106) u112 112),Z547,Z547⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2857,Z4745⟩,⟨⟨Z859,Z6790,Z859,Z859⟩,(R u108 Z1862 108),(R u121 Z3056 121),(R Z5039 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5474 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1209 84),(R (R Z2345 u110 110) u125 125),Z3649⟩,⟨⟨(R u71 Z362 71),Z5703,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1433,Z2658,Z4038⟩,⟨⟨Z632,(R Z5787 u106 106),Z632,Z632⟩,(R u65 Z1689 65),Z2884,(R Z4860 u106 106)⟩,⟨⟨Z907,Z6926,Z907,Z907⟩,(R u46 Z1942 46),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z5267 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5588 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1235,Z2423,Z3763⟩,⟨⟨(R u65 Z427 65),(R Z5727 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R u93 Z1498 93) u125 125),(R (R Z2740 u54 54) u61 61),Z4350⟩,⟨⟨(R u7 Z723 7),(R Z5839 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1754,(R u57 Z2946 57),Z4946⟩,⟨⟨(R u84 Z1017 84),Z7189,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2041,(R u126 Z3301 126),Z5340⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5614 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1322,(R (R Z2479 u44 44) u64 64),Z3827⟩,⟨⟨(R Z489 u106 106),(R Z5744 u102 102),(R Z489 u106 106),(R Z489 u106 106)⟩,(R u93 Z1583 93),(R u126 Z2816 126),(R (R Z4528 u102 102) u112 112)⟩,⟨⟨Z777,Z6739,Z777,Z777⟩,Z1814,(R u126 (R u121 Z2998 121) 126),(R Z5006 u102 102)⟩,⟨⟨Z1077,Z7416,Z1077,Z1077⟩,Z2105,Z3388,(R Z5372 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5449,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1161 71),(R Z7830 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R u108 (R Z2289 u106 106) 108) u112 112),Z3570⟩,⟨⟨(R u71 Z327 71),(R Z5668 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1421,(R Z2608 u116 116),Z3881⟩,⟨⟨Z573,(R (R Z5772 u106 106) u112 112),Z573,Z573⟩,Z1639,Z2862,Z4807⟩,⟨⟨Z882,(R Z6837 u116 116),Z882,Z882⟩,Z1893,(R u121 Z3060 121),Z5044⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5483,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1217,(R u62 (R u46 Z2356 46) 62),Z3703⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5710 u102 102) u106 106) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u84 Z1437 84),(R Z2663 u116 116),Z4262⟩,⟨⟨(R u93 Z644 93),(R Z5800 u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,(R u65 Z1698 65),(R (R Z2900 u54 54) u64 64),(R Z4886 u112 112)⟩,⟨⟨Z915,Z7046,Z915,Z915⟩,(R u7 Z1990 7),(R (R Z3234 u61 61) u64 64),(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5598 u102 102) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u121 Z1270 121),Z2441,Z3778⟩,⟨⟨Z452,(R Z5731 u102 102),Z452,Z452⟩,(R u126 (R u93 Z1536 93) 126),Z2755,Z4450⟩,⟨⟨(R u71 Z739 71),(R Z5846 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1763 u102 102) u106 106),(R u121 Z2951 121),(R Z4956 u106 106)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z7199,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2075,Z3317,(R Z5352 u102 102)⟩⟩,⟨⟨⟨Z287,(R Z5637 u112 112),Z287,Z287⟩,Z1340,(R u57 Z2518 57),Z3833⟩,⟨⟨Z499,(R Z5751 u102 102),Z499,Z499⟩,Z1588,Z2828,(R (R Z4562 u106 106) u112 112)⟩,⟨⟨Z795,Z6749,Z795,Z795⟩,Z1818,(R u57 Z3022 57),(R Z5010 u102 102)⟩,⟨⟨Z1109,Z7463,Z1109,Z1109⟩,(R u121 Z2126 121),Z3427,(R Z5377 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5457 u102 102) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1169 71),(R Z7848 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R u108 (R Z2294 u106 106) 108) u112 112),Z3615⟩,⟨⟨(R u71 Z331 71),(R Z5673 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u84 Z1425 84),Z2613,Z3886⟩,⟨⟨(R u108 Z585 108),(R Z5776 u106 106),(R u108 Z585 108),(R u108 Z585 108)⟩,Z1655,Z2869,Z4832⟩,⟨⟨(R u84 Z894 84),Z6853,(R u84 Z894 84),(R u84 Z894 84)⟩,(R Z1919 u102 102),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z5055⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5491 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1222,(R u62 (R u46 Z2365 46) 62),Z3716⟩,⟨⟨(R u71 Z370 71),(R (R Z5714 u102 102) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1443,Z2669,(R Z4286 u112 112)⟩,⟨⟨Z679,(R Z5818 u112 112),Z679,Z679⟩,(R u65 Z1704 65),(R Z2925 u116 116),(R Z4926 u102 102)⟩,⟨⟨(R Z942 u20 20),Z7069,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u71 Z2013 71),Z3257,(R Z5285 u112 112)⟩⟩,⟨⟨⟨Z185,(R Z5603 u102 102),Z185,Z185⟩,(R u121 Z1277 121),(R Z2448 u112 112),Z3787⟩,⟨⟨Z462,(R (R Z5735 u102 102) u112 112),Z462,Z462⟩,(R u126 Z1544 126),(R Z2767 u125 125),Z4490⟩,⟨⟨(R u71 Z746 71),(R Z5851 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1787,(R u121 Z2956 121),(R Z4984 u112 112)⟩,⟨⟨(R u93 Z1051 93),(R Z7252 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R Z2081 u112 112),Z3326,(R (R Z5363 u102 102) u106 106)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5642,(R Z297 u102 102),(R Z297 u102 102)⟩,(R Z1362 u28 28),(R u121 Z2542 121),Z3840⟩,⟨⟨Z525,(R Z5756 u106 106),Z525,Z525⟩,(R u93 Z1592 93),Z2838,(R Z4567 u106 106)⟩,⟨⟨(R Z809 u112 112),Z6757,(R Z809 u112 112),(R Z809 u112 112)⟩,Z1825,(R u57 Z3032 57),(R Z5016 u106 106)⟩,⟨⟨Z1124,(R Z7594 u28 28),Z1124,Z1124⟩,(R u46 Z2154 46),Z3503,(R Z5390 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5400 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1132 7),(R (R Z7695 u28 28) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 Z2220 108),Z3545⟩,⟨⟨(R u71 Z319 71),(R Z5660 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1377,(R u121 Z2551 121),Z3861⟩,⟨⟨Z540,(R Z5764 u106 106),Z540,Z540⟩,Z1604,Z2854,(R Z4651 u112 112)⟩,⟨⟨(R u65 Z849 65),Z6784,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1848,(R u121 Z3047 121),Z5026⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5469 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1197,Z2336,Z3635⟩,⟨⟨(R u7 Z342 7),(R Z5689 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1430,Z2634,(R Z4010 u106 106)⟩,⟨⟨(R u93 Z628 93),(R Z5783 u106 106),(R u93 Z628 93),(R u93 Z628 93)⟩,(R u1 Z1666 1),Z2876,(R (R Z4852 u102 102) u112 112)⟩,⟨⟨(R u84 Z904 84),(R Z6876 u116 116),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1925,(R u126 Z3203 126),Z5257⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5502,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z1227 84),Z2407,Z3758⟩,⟨⟨(R u65 Z418 65),(R Z5722 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R u93 Z1495 93) u125 125),Z2678,Z4322⟩,⟨⟨(R Z703 u110 110),Z5828,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1729,(R Z2930 u116 116),(R Z4942 u106 106)⟩,⟨⟨Z969,(R Z7080 u116 116),Z969,Z969⟩,(R u71 Z2022 71),(R u126 Z3291 126),(R Z5316 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5611 u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u46 Z2456 46),Z3809⟩,⟨⟨Z478,(R Z5741 u102 102),Z478,Z478⟩,(R u93 Z1580 93),(R u126 Z2807 126),(R (R Z4525 u102 102) u112 112)⟩,⟨⟨Z764,Z6731,Z764,Z764⟩,Z1805,(R (R u121 Z2964 121) u125 125),Z5001⟩,⟨⟨(R u93 Z1067 93),Z7284,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u57 Z2095 57),Z3351,(R Z5369 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5407,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1145 7),(R (R Z7768 u28 28) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 Z2277 108),Z3564⟩,⟨⟨(R u71 Z324 71),(R (R Z5665 u106 106) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1391,(R (R Z2582 u54 54) u58 58),Z3868⟩,⟨⟨Z548,(R (R Z5769 u106 106) u112 112),Z548,Z548⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2858,Z4746⟩,⟨⟨Z864,(R Z6791 u116 116),Z864,Z864⟩,(R Z1867 u116 116),(R u121 Z3057 121),(R Z5040 u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5480,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1210,(R (R Z2346 u110 110) u125 125),Z3663⟩,⟨⟨(R u71 Z363 71),Z5704,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u84 Z1434 84),(R Z2660 u116 116),Z4046⟩,⟨⟨(R u93 Z635 93),(R Z5789 u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,(R u65 Z1692 65),Z2885,(R Z4862 u106 106)⟩,⟨⟨Z908,Z7038,Z908,Z908⟩,(R u7 Z1981 7),Z3211,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1239 57),Z2438,Z3764⟩,⟨⟨(R u65 Z428 65),(R Z5728 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u126 (R u93 Z1530 93) 126),(R (R Z2741 u54 54) u61 61),Z4422⟩,⟨⟨(R u7 Z725 7),(R Z5840 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1759 u102 102) u106 106),(R u57 Z2947 57),Z4947⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z7192 u28 28),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2042,(R u126 Z3303 126),(R Z5341 u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5619,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1336,Z2507,Z3828⟩,⟨⟨(R Z490 u106 106),(R Z5745 u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,Z1584,Z2825,(R Z4529 u102 102)⟩,⟨⟨Z785,Z6741,Z785,Z785⟩,Z1815,(R u57 Z3019 57),(R Z5007 u102 102)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7418,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2121 121),Z3390,(R Z5373 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5453,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z1163 71),Z7831,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R u108 (R Z2290 u106 106) 108) u112 112),Z3572⟩,⟨⟨(R u71 Z328 71),(R Z5669 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1422 84),(R Z2610 u116 116),Z3882⟩,⟨⟨(R u108 Z581 108),(R (R Z5773 u106 106) u112 112),(R u108 Z581 108),(R u108 Z581 108)⟩,Z1642,Z2863,(R Z4827 u102 102)⟩,⟨⟨(R Z885 u20 20),(R Z6841 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,Z1908,Z3071,Z5046⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5488 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1219 84),(R u62 (R u46 Z2360 46) 62),Z3706⟩,⟨⟨(R u71 Z367 71),(R (R Z5711 u102 102) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u84 Z1438 84),(R Z2664 u116 116),Z4266⟩,⟨⟨Z647,(R Z5801 u112 112),Z647,Z647⟩,(R u65 Z1700 65),(R (R Z2904 u54 54) u64 64),Z4890⟩,⟨⟨Z917,Z7048,Z917,Z917⟩,(R u7 Z1997 7),(R (R Z3235 u61 61) u64 64),(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5600 u102 102),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u121 Z1271 121),Z2443,Z3780⟩,⟨⟨Z453,(R (R Z5732 u102 102) u112 112),Z453,Z453⟩,(R u126 Z1539 126),Z2757,(R Z4470 u102 102)⟩,⟨⟨(R u71 Z740 71),(R Z5847 u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1764 u102 102) u106 106),(R u121 Z2952 121),Z4960⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z7200 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R Z2077 u102 102) u112 112),Z3318,(R Z5353 u106 106)⟩⟩,⟨⟨⟨Z290,Z5638,Z290,Z290⟩,Z1341,(R u121 Z2535 121),Z3835⟩,⟨⟨Z503,(R Z5753 u106 106),Z503,Z503⟩,Z1589,Z2829,(R (R Z4563 u106 106) u112 112)⟩,⟨⟨Z796,Z6751,Z796,Z796⟩,Z1819,(R u57 Z3029 57),(R Z5011 u102 102)⟩,⟨⟨Z1112,Z7469,Z1112,Z1112⟩,(R u121 Z2128 121),Z3430,(R Z5378 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5461 u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1171 71),(R Z7852 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2295,Z3616⟩,⟨⟨(R u71 Z332 71),Z5679,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1426,Z2619,Z3986⟩,⟨⟨(R u108 Z588 108),(R Z5778 u106 106),(R u108 Z588 108),(R u108 Z588 108)⟩,Z1656,Z2872,(R Z4838 u102 102)⟩,⟨⟨Z897,Z6858,Z897,Z897⟩,(R Z1920 u102 102),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z5212 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5492 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1223,(R u62 (R u46 Z2367 46) 62),Z3722⟩,⟨⟨Z386,(R (R Z5715 u102 102) u106 106),Z386,Z386⟩,(R u93 Z1481 93),Z2671,Z4289⟩,⟨⟨Z680,(R Z5819 u112 112),Z680,Z680⟩,Z1712,(R Z2926 u116 116),(R Z4927 u106 106)⟩,⟨⟨(R u84 Z947 84),(R Z7072 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2016 71),(R Z3258 u125 125),(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z5605 u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u121 (R u93 Z1279 93) 121),(R Z2449 u112 112),Z3789⟩,⟨⟨Z467,(R (R Z5736 u102 102) u112 112),Z467,Z467⟩,(R u126 Z1545 126),(R Z2769 u125 125),Z4494⟩,⟨⟨(R u71 Z748 71),Z5857,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1788,(R u121 Z2957 121),Z4985⟩,⟨⟨(R u93 Z1054 93),(R Z7254 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R (R Z2082 u102 102) u112 112),Z3327,(R Z5365 u102 102)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R (R Z5653 u102 102) u106 106),(R Z298 u102 102),(R Z298 u102 102)⟩,(R Z1363 u28 28),(R u121 Z2544 121),Z3854⟩,⟨⟨Z529,(R Z5758 u106 106),Z529,Z529⟩,(R u93 Z1594 93),Z2839,(R Z4570 u106 106)⟩,⟨⟨(R u1 Z814 1),Z6761,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1828,(R u57 Z3033 57),(R Z5017 u106 106)⟩,⟨⟨Z1125,Z7615,Z1125,Z1125⟩,(R (R Z2160 u44 44) u58 58),Z3505,Z5391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5401 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1135 7),(R Z7738 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 Z2221 108),Z3546⟩,⟨⟨(R u71 Z320 71),(R Z5662 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1388,Z2560,Z3862⟩,⟨⟨Z541,(R Z5765 u106 106),Z541,Z541⟩,Z1606,Z2855,(R Z4654 u112 112)⟩,⟨⟨(R u65 Z854 65),Z6786,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1857,(R u121 Z3048 121),(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5470 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1203 u20 20),(R (R Z2342 u110 110) u125 125),Z3642⟩,⟨⟨(R u7 Z344 7),Z5694,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u84 Z1431 84),Z2635,(R Z4022 u112 112)⟩,⟨⟨Z629,(R Z5784 u106 106),Z629,Z629⟩,(R u1 Z1668 1),Z2877,(R Z4854 u102 102)⟩,⟨⟨(R u84 Z905 84),(R Z6881 u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u46 Z1926 46),(R u126 Z3204 126),(R (R Z5258 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5505,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1228,Z2413,Z3759⟩,⟨⟨(R u65 Z422 65),(R (R Z5725 u102 102) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R u93 Z1496 93) u125 125),Z2680,(R Z4330 u106 106)⟩,⟨⟨(R Z704 u110 110),Z5831,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1734,(R u57 Z2939 57),Z4943⟩,⟨⟨(R u84 Z997 84),Z7104,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2023 71),(R u126 Z3292 126),(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5612 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R Z1312 u28 28) u58 58),(R u46 Z2458 46),Z3823⟩,⟨⟨Z483,(R Z5742 u102 102),Z483,Z483⟩,(R u93 Z1581 93),(R u126 Z2809 126),(R (R Z4526 u102 102) u112 112)⟩,⟨⟨Z770,Z6735,Z770,Z770⟩,Z1808,(R u126 (R u121 Z2992 121) 126),(R (R Z5002 u102 102) u106 106)⟩,⟨⟨Z1072,(R Z7285 u116 116),Z1072,Z1072⟩,(R u57 Z2097 57),Z3382,(R Z5370 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5443 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1146 7),Z7811,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 Z2278 108),Z3566⟩,⟨⟨(R u71 Z325 71),(R Z5666 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1392,(R (R Z2585 u54 54) u58 58),Z3875⟩,⟨⟨Z551,(R (R Z5770 u106 106) u112 112),Z551,Z551⟩,Z1637,Z2859,Z4793⟩,⟨⟨Z869,Z6815,Z869,Z869⟩,Z1871,(R u121 Z3058 121),Z5042⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5481 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1212,(R u62 (R u46 Z2351 46) 62),Z3665⟩,⟨⟨(R u71 Z364 71),(R (R Z5708 u102 102) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u84 Z1435 84),(R Z2661 u116 116),Z4099⟩,⟨⟨(R u93 Z637 93),Z5793,(R u93 Z637 93),(R u93 Z637 93)⟩,(R u65 Z1694 65),Z2888,(R Z4863 u106 106)⟩,⟨⟨Z909,Z7040,Z909,Z909⟩,(R u7 Z1984 7),(R (R Z3232 u61 61) u64 64),(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5591 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1265 121),Z2439,Z3775⟩,⟨⟨Z436,(R Z5729 u102 102),Z436,Z436⟩,(R u126 (R u93 Z1533 93) 126),(R (R Z2744 u54 54) u61 61),(R Z4430 u106 106)⟩,⟨⟨(R u71 Z733 71),(R Z5843 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1760 u102 102) u106 106),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4951⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z7193,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,Z2047,(R u126 Z3305 126),Z5346⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5626,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1337,(R u57 Z2509 57),Z3829⟩,⟨⟨(R Z492 u106 106),(R Z5746 u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,Z1585,Z2826,(R Z4530 u102 102)⟩,⟨⟨Z787,Z6745,Z787,Z787⟩,Z1816,(R u57 Z3020 57),(R Z5008 u102 102)⟩,⟨⟨Z1106,Z7420,Z1106,Z1106⟩,(R u121 Z2123 121),Z3417,(R (R Z5375 u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5454 u102 102) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1165 71),(R Z7832 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R u108 (R Z2291 u106 106) 108) u112 112),Z3579⟩,⟨⟨(R u71 Z329 71),(R Z5671 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1423,Z2611,Z3883⟩,⟨⟨Z583,(R Z5774 u106 106),Z583,Z583⟩,Z1653,Z2864,(R Z4828 u106 106)⟩,⟨⟨(R u84 Z891 84),(R Z6843 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1911,(R (R (R Z3092 u44 44) u58 58) u64 64),Z5047⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5489 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z1220 84),(R u62 (R u46 Z2362 46) 62),Z3707⟩,⟨⟨(R u71 Z368 71),(R (R Z5712 u102 102) u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1439,Z2667,(R Z4274 u106 106)⟩,⟨⟨Z652,Z5806,Z652,Z652⟩,(R u65 Z1701 65),Z2912,Z4891⟩,⟨⟨Z935,Z7050,Z935,Z935⟩,(R u71 Z2007 71),Z3246,(R Z5278 u112 112)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5601 u102 102) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u121 (R u93 Z1274 93) 121),Z2444,Z3783⟩,⟨⟨Z456,(R (R Z5733 u102 102) u112 112),Z456,Z456⟩,(R u126 Z1541 126),Z2758,(R Z4474 u106 106)⟩,⟨⟨(R u71 Z742 71),(R Z5848 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1765,(R u121 Z2953 121),Z4961⟩,⟨⟨Z1023,Z7201,Z1023,Z1023⟩,(R (R Z2078 u102 102) u112 112),Z3323,Z5358⟩⟩,⟨⟨⟨(R Z295 u102 102),Z5639,(R Z295 u102 102),(R Z295 u102 102)⟩,Z1352,(R u121 Z2538 121),Z3837⟩,⟨⟨Z515,(R (R Z5754 u106 106) u112 112),Z515,Z515⟩,(R u93 Z1590 93),Z2830,(R (R Z4564 u106 106) u112 112)⟩,⟨⟨Z798,(R Z6754 u28 28),Z798,Z798⟩,Z1821,(R u57 Z3030 57),(R (R Z5014 u106 106) u112 112)⟩,⟨⟨Z1118,(R Z7472 u116 116),Z1118,Z1118⟩,(R u46 Z2141 46),Z3495,(R Z5379 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5463 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u71 Z1174 71),(R u46 Z2297 46),Z3619⟩,⟨⟨(R u71 Z333 71),(R Z5680 u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1427,Z2620,Z3990⟩,⟨⟨(R u108 Z591 108),(R Z5779 u106 106),(R u108 Z591 108),(R u108 Z591 108)⟩,Z1657,Z2873,(R Z4839 u106 106)⟩,⟨⟨(R u84 Z901 84),Z6864,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1921 u102 102),(R Z3119 u116 116),(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5493 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1224,(R u62 (R u46 Z2368 46) 62),Z3754⟩,⟨⟨(R u1 Z389 1),(R (R Z5716 u102 102) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u93 Z1485 93),Z2672,Z4291⟩,⟨⟨Z683,(R Z5821 u112 112),Z683,Z683⟩,Z1723,(R Z2927 u116 116),Z4931⟩,⟨⟨(R u84 Z948 84),Z7073,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u71 Z2018 71),(R Z3259 u125 125),(R Z5295 u112 112)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z5607 u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u121 (R u93 Z1280 93) 121),(R Z2450 u112 112),Z3803⟩,⟨⟨Z469,(R (R Z5737 u102 102) u112 112),Z469,Z469⟩,(R u126 Z1546 126),(R Z2770 u125 125),Z4510⟩,⟨⟨(R u71 Z749 71),Z5858,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1794,(R u121 Z2961 121),Z4990⟩,⟨⟨Z1056,Z7273,Z1056,Z1056⟩,Z2083,Z3335,(R (R Z5366 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5655 u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1364 u28 28),(R u121 Z2547 121),Z3858⟩,⟨⟨Z531,(R (R Z5761 u106 106) u112 112),Z531,Z531⟩,(R u93 Z1595 93),Z2840,(R Z4594 u112 112)⟩,⟨⟨(R u1 Z817 1),(R Z6762 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1834,(R u57 Z3034 57),(R Z5018 u106 106)⟩,⟨⟨Z1126,Z7624,Z1126,Z1126⟩,Z2189,Z3519,Z5396⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5402 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R Z7751 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2241,Z3547⟩,⟨⟨(R u71 Z321 71),(R Z5663 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1389,Z2576,Z3864⟩,⟨⟨Z546,(R Z5766 u106 106),Z546,Z546⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2856,Z4706⟩,⟨⟨(R u65 Z856 65),Z6788,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u108 Z1859 108),(R u121 Z3055 121),(R Z5037 u112 112)⟩⟩,⟨⟨⟨Z35,(R Z5472 u106 106),Z35,Z35⟩,(R Z1205 u20 20),(R (R Z2344 u110 110) u125 125),Z3644⟩,⟨⟨(R u71 Z361 71),Z5702,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1432,Z2657,Z4030⟩,⟨⟨(R u93 Z631 93),(R Z5785 u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,(R u1 Z1672 1),Z2878,(R Z4856 u102 102)⟩,⟨⟨(R u84 Z906 84),(R Z6883 u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u46 Z1935 46),(R u126 Z3208 126),(R (R Z5261 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5587 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1232,Z2420,Z3760⟩,⟨⟨(R u65 Z424 65),(R Z5726 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R u93 Z1497 93) u125 125),Z2683,(R Z4342 u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z5838 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1741,(R u57 Z2941 57),(R Z4945 u112 112)⟩,⟨⟨(R u84 Z998 84),(R (R Z7135 u28 28) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2030,(R u126 Z3294 126),Z5321⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5613 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u46 Z2469 46),Z3826⟩,⟨⟨(R Z488 u106 106),(R Z5743 u102 102),(R Z488 u106 106),(R Z488 u106 106)⟩,(R u93 Z1582 93),(R u126 Z2813 126),(R (R Z4527 u102 102) u112 112)⟩,⟨⟨Z775,(R Z6738 u28 28),Z775,Z775⟩,Z1813,(R u126 (R u121 Z2996 121) 126),(R (R Z5005 u102 102) u112 112)⟩,⟨⟨Z1076,(R Z7290 u116 116),Z1076,Z1076⟩,(R u57 Z2099 57),Z3386,(R Z5371 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5444 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1148 7),Z7824,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u108 Z2288 108),Z3568⟩,⟨⟨(R u71 Z326 71),(R Z5667 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1393,(R Z2607 u116 116),Z3880⟩,⟨⟨Z557,(R (R Z5771 u106 106) u112 112),Z557,Z557⟩,Z1638,Z2860,Z4794⟩,⟨⟨Z873,Z6834,Z873,Z873⟩,Z1879,(R u121 Z3059 121),Z5043⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5482,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1215 84),(R u62 (R u46 Z2354 46) 62),Z3670⟩,⟨⟨(R u71 Z365 71),(R (R Z5709 u102 102) u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1436,(R Z2662 u116 116),Z4254⟩,⟨⟨(R u93 Z641 93),(R Z5799 u112 112),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u65 Z1695 65),(R (R Z2899 u54 54) u64 64),(R Z4864 u106 106)⟩,⟨⟨Z910,(R Z7043 u28 28),Z910,Z910⟩,(R u7 Z1986 7),(R (R Z3233 u61 61) u64 64),(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5594,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 (R u93 Z1268 93) 121),Z2440,Z3776⟩,⟨⟨Z440,(R Z5730 u102 102),Z440,Z440⟩,(R u126 (R u93 Z1535 93) 126),Z2749,Z4434⟩,⟨⟨(R u71 Z736 71),(R Z5844 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1762 u106 106),(R u121 Z2949 121),(R Z4955 u102 102)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z7195,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,Z2062,(R Z3315 u112 112),Z5347⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5632 u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1339,(R u57 Z2512 57),Z3830⟩,⟨⟨Z493,(R Z5750 u102 102),Z493,Z493⟩,Z1586,Z2827,(R Z4554 u106 106)⟩,⟨⟨Z790,(R Z6746 u116 116),Z790,Z790⟩,Z1817,(R u57 Z3021 57),(R Z5009 u102 102)⟩,⟨⟨Z1108,(R Z7448 u28 28),Z1108,Z1108⟩,(R u121 Z2125 121),Z3425,(R Z5376 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5456 u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1167 71),(R Z7846 u116 116),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u108 (R Z2292 u106 106) 108),Z3613⟩,⟨⟨(R u71 Z330 71),Z5672,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1424,(R Z2612 u116 116),Z3884⟩,⟨⟨Z584,(R Z5775 u106 106),Z584,Z584⟩,Z1654,Z2868,(R Z4831 u112 112)⟩,⟨⟨(R u84 Z892 84),(R (R Z6846 u28 28) u116 116),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1914,(R (R (R Z3093 u28 28) u58 58) u64 64),Z5052⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5490 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1221 84),(R u62 (R u46 Z2364 46) 62),Z3708⟩,⟨⟨(R u71 Z369 71),(R (R Z5713 u102 102) u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u84 Z1440 84),Z2668,Z4278⟩,⟨⟨(R u46 Z665 46),Z5810,(R u46 Z665 46),(R u46 Z665 46)⟩,(R u65 Z1703 65),Z2914,Z4893⟩,⟨⟨(R Z940 u20 20),(R Z7051 u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u71 Z2012 71),Z3256,Z5281⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5602 u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u121 Z1276 121),Z2446,Z3784⟩,⟨⟨Z459,(R (R Z5734 u102 102) u112 112),Z459,Z459⟩,(R u126 Z1542 126),(R Z2766 u125 125),(R Z4486 u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z5849 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1773,(R u121 Z2955 121),Z4982⟩,⟨⟨(R Z1044 u29 29),Z7224,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R (R Z2080 u102 102) u112 112),Z3325,Z5362⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5640,(R Z296 u102 102),(R Z296 u102 102)⟩,Z1358,(R u121 Z2541 121),Z3839⟩,⟨⟨Z522,(R Z5755 u106 106),Z522,Z522⟩,(R u93 Z1591 93),Z2836,(R Z4565 u106 106)⟩,⟨⟨Z801,Z6755,Z801,Z801⟩,Z1824,(R u57 Z3031 57),(R Z5015 u106 106)⟩,⟨⟨Z1123,(R Z7481 u116 116),Z1123,Z1123⟩,(R u46 Z2143 46),Z3498,(R Z5381 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5466 u106 106) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1175 71),(R u46 Z2300 46),Z3620⟩,⟨⟨Z334,Z5686,Z334,Z334⟩,(R u84 Z1428 84),Z2623,Z3998⟩,⟨⟨(R u108 Z592 108),(R Z5780 u106 106),(R u108 Z592 108),(R u108 Z592 108)⟩,Z1658,Z2874,Z4848⟩,⟨⟨(R u84 Z902 84),Z6866,(R u84 Z902 84),(R u84 Z902 84)⟩,(R Z1922 u102 102),(R u126 Z3200 126),Z5219⟩⟩,⟨⟨⟨Z87,Z5496,Z87,Z87⟩,(R u84 Z1225 84),Z2401,Z3756⟩,⟨⟨(R u1 Z396 1),(R (R Z5718 u102 102) u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u93 Z1487 93),Z2674,Z4294⟩,⟨⟨(R Z701 u110 110),(R Z5822 u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,Z1724,Z2928,Z4939⟩,⟨⟨(R u84 Z950 84),Z7075,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2019 71),(R Z3260 u125 125),(R Z5296 u112 112)⟩⟩,⟨⟨⟨Z189,(R Z5609 u106 106),Z189,Z189⟩,Z1288,(R Z2451 u112 112),Z3805⟩,⟨⟨Z472,(R Z5738 u102 102),Z472,Z472⟩,Z1553,(R u126 Z2800 126),(R (R Z4514 u102 102) u106 106)⟩,⟨⟨(R u71 Z751 71),Z5868,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1797,(R u121 Z2962 121),(R Z4991 u102 102)⟩,⟨⟨(R u93 Z1058 93),Z7275,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u57 Z2086 57),Z3339,(R Z5367 u102 102)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5656 u102 102) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,(R Z1365 u28 28),(R u121 Z2548 121),Z3859⟩,⟨⟨Z535,(R Z5762 u106 106),Z535,Z535⟩,Z1597,Z2852,Z4602⟩,⟨⟨(R u65 Z840 65),Z6780,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1837,(R u121 Z3045 121),(R Z5019 u106 106)⟩,⟨⟨Z1127,(R Z7630 u116 116),Z1127,Z1127⟩,(R Z2212 u44 44),Z3524,(R Z5398 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17351 ok17351)
