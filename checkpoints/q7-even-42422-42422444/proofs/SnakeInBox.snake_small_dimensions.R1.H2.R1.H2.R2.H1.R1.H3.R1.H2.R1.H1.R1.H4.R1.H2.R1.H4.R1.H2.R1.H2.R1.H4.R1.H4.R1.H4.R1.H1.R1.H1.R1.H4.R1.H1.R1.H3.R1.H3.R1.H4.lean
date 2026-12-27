import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s33586 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490125) (lf 57349) (lf 57349)) (node (lf 12953329817) (lf 8486367048604578218008) (lf 12953329817) (lf 12953329817)) (node (lf 12027736546106338197510) (lf 1144037459110920250) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798918) (lf 8560199054298754662412) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1138699) (lf 83571943604235) (lf 1138699) (lf 1138699)) (node (lf 11879620745) (lf 8412580083304722071596) (lf 11879620745) (lf 11879620745)) (node (lf 1958095) (lf 1117015860944044104) (lf 1958095) (lf 1958095)) (node (lf 15906480301) (lf 8560081977201117233194) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 1080962874132037643) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 8486367063997741006900) (lf 106114751783085) (lf 106114751783085)) (node (lf 999917878626533526) (lf 1103490769752735756) (lf 999917878626533526) (lf 999917878626533526)) (lf 7986798647)) (node (node (lf 7969714099905612644488) (lf 1144030862041055243) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 140200686117047) (lf 981884780365283382) (lf 140200686117047) (lf 140200686117047)) (node (lf 17114603743) (lf 1103509464806129726) (lf 17114603743) (lf 17114603743)) (lf 3293455))) (node (node (node (lf 1204359) (lf 3244383) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 8412670144302153367576) (lf 12013838499) (lf 12013838499)) (node (lf 12101532526851584983048) (lf 1080969471201968192) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8781695141208057757862) (lf 8560289130689348747284) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11610988677) (lf 1026904286984699928) (lf 11610988677) (lf 11610988677)) (node (lf 11745452195) (lf 8265060173910305767468) (lf 11745452195) (lf 11745452195)) (node (lf 131955221430416) (lf 9150593979034708475980) (lf 131955221430416) (lf 131955221430416)) (node (lf 17114718439) (lf 111063828348996) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925139) (lf 112155286781963) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 8412634130898297126964) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210304249880) (lf 1103490770423824406) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1121531563521933528)) (node (node (lf 14832328845) (lf 1080989264223535204) (lf 14832328845) (lf 14832328845)) (node (lf 106115691323553) (lf 8855464076158700388406) (lf 106115691323553) (lf 106115691323553)) (node (lf 193520556818464) (lf 1103509466953613406) (lf 193520556818464) (lf 193520556818464)) (lf 3178785))) (node (node (node (lf 2483134469) (lf 3424615) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 810742494819418156) (lf 125905692565667) (lf 125905692565667)) (node (lf 1679437) (lf 9150593972437638709312) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 108861986488346) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1433739) (lf 954857684640038919) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 8855464070661142249516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 9150612004428334268512) (lf 14698569875) (lf 14698569875)) (node (lf 16175194289) (lf 8560172060188781084734) (lf 16175194289) (lf 16175194289))) (node (node (lf 10256524826167014998022) (lf 139646432919563) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638307581975) (lf 8412724202890844700724) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558295504352788506) (lf 1103489671851704356) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 140204243271902)) (node (node (lf 4228112411) (lf 9150359763266782461976) (lf 4228112411) (lf 4228112411)) (node (lf 15235342531) (lf 1144019866924613690) (lf 15235342531) (lf 15235342531)) (node (lf 1876195) (lf 127552476479496) (lf 1876195) (lf 1876195)) (lf 3326251))) (node (node (node (lf 73735) (lf 3375481) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 9371765739143089799212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15906480325) (lf 981901273039798344) (lf 15906480325) (lf 15906480325)) (node (lf 16040878251) (lf 127554355527716) (lf 16040878251) (lf 16040878251))) (node (node (lf 9731940489) (lf 864790088797028363) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 98960878813236) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 16442785800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2023635)) (node (node (lf 18143619751945) (lf 125353654517832) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576050203) (lf 100060390441014) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305037) (lf 1103489672657010736) (lf 15101305037) (lf 15101305037)) (lf 3178761)) (node (node (lf 35736342749209) (lf 819738699897421848) (lf 35736342749209) (lf 35736342749209)) (node (lf 125908377182403) (lf 1144026463994478650) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909316706469) (lf 87970325725196) (lf 125909316706469) (lf 125909316706469)) (lf 3162439)))) (node (node (node (node (lf 548871) (lf 3473749) (lf 548871) (lf 548871)) (node (lf 15101075617) (lf 918817891968155672) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177349128326) (lf 1144039658134208570) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726957799) (lf 107762072190996) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 614411) (lf 810731505138958360) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 9371810775139363586092) (lf 96768164659336) (lf 96768164659336)) (node (lf 14966972615) (lf 1117018059967332424) (lf 14966972615) (lf 14966972615)) (node (lf 69826572574767) (lf 8560172049193664806954) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161207443) (lf 1144013269854748679) (lf 14161207443) (lf 14161207443)) (node (lf 12953460909) (lf 918833285130944564) (lf 12953460909) (lf 12953460909)) (node (lf 1108007568218308758) (lf 1103509461450686476) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 16712130743)) (node (node (lf 972865490711117960) (lf 1080983766665396314) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 140200551833759) (lf 1116992771199664182) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070927) (lf 1103509465208782916) (lf 14967070927) (lf 14967070927)) (lf 3227925))) (node (node (node (lf 1335435) (lf 3375457) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 9371900836136794882072) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 8265060184905422045248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1908841) (lf 107762206408726) (lf 1908841) (lf 1908841))) (node (node (lf 253969) (lf 1080947482781679640) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 9371864818334892130348) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 8412724220483030745172) (lf 1728595) (lf 1728595)) (node (lf 17114718383) (lf 130855037943876) (lf 17114718383) (lf 17114718383))) (node (node (lf 12147957909) (lf 119856096297018) (lf 12147957909) (lf 12147957909)) (node (lf 12282388643) (lf 9371864822732938641460) (lf 12282388643) (lf 12282388643)) (node (lf 14564368537) (lf 1103489671180615706) (lf 14564368537) (lf 14564368537)) (lf 136905574121688)) (node (node (lf 14832279693) (lf 1080990363735162982) (lf 14832279693) (lf 14832279693)) (node (lf 106115624206496) (lf 9371981917422762115126) (lf 106115624206496) (lf 106115624206496)) (node (lf 15101321433) (lf 7305577260705321746440) (lf 15101321433) (lf 15101321433)) (lf 3195173))) (node (node (node (lf 4630814725) (lf 3285391) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 7822230229749414133804) (lf 15369347237) (lf 15369347237)) (node (lf 182524098199564) (lf 8855473088855513284672) (lf 182524098199564) (lf 182524098199564)) (node (lf 16175145191) (lf 8560262112390119358490) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695879) (lf 1026915279751708683) (lf 1695879) (lf 1695879)) (node (lf 1062946280693858444) (lf 9372026947921477763116) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531272257522516036) (lf 8855473108646722584676) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1085498367919587504) (lf 8560181070686570725444) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671562903) (lf 954868679756480519) (lf 10671562903) (lf 10671562903)) (node (lf 105015642841239) (lf 9371954894725486215220) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 1103503965503078436) (lf 122610245001371) (lf 122610245001371)) (lf 1148553160883421374)) (node (node (lf 6375858207) (lf 810731500642664472) (lf 6375858207) (lf 6375858207)) (node (lf 1613893) (lf 123151745351738) (lf 1613893) (lf 1613893)) (node (lf 15504007363) (lf 8191237149027105013768) (lf 15504007363) (lf 15504007363)) (lf 3260721))) (node (node (node (lf 1122439) (lf 3473785) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 954857684640153644) (lf 15503515811) (lf 15503515811)) (node (lf 130305886822541) (lf 1080980466318344264) (lf 130305886822541) (lf 130305886822541)) (node (lf 130857723052202) (lf 104464745218086) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10805715081) (lf 98965375221812) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 1008905279020417076) (lf 11745452199) (lf 11745452199)) (node (lf 14564352151) (lf 1103492968507588616) (lf 14564352151) (lf 14564352151)) (lf 1728691)) (node (node (lf 10330573015638421454868) (lf 136348502523976) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 483381) (lf 1026920777309962294) (lf 483381) (lf 483381)) (node (lf 1810637) (lf 1103509463866605616) (lf 1810637) (lf 1810637)) (lf 3293449)) (node (node (lf 10625612834976808763408) (lf 918817891968040984) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 125908377182341) (lf 1035944469373550650) (lf 125908377182341) (lf 125908377182341)) (node (lf 9003074085041039229124) (lf 7305658327697637818380) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (node (lf 123708011454609) (lf 1026904284635660312) (lf 123708011454609) (lf 123708011454609)) (node (lf 57730333745223) (lf 1144046255204073530) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608413863) (lf 7969876226739257507860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1663115) (lf 864774700667502616) (lf 1663115) (lf 1663115)) (node (lf 127555161342088) (lf 1008900880974020652) (lf 127555161342088) (lf 127555161342088)) (node (lf 16174932173) (lf 1117024657037197384) (lf 16174932173) (lf 16174932173)) (node (lf 17114734831) (lf 118759067680816) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 100064618414134) (lf 1220629) (lf 1220629)) (node (lf 132504104607917) (lf 1026919677798449204) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332377) (lf 16442884116) (lf 53332287332377) (lf 53332287332377)) (lf 2023655)) (node (node (lf 14698143899) (lf 1080987064931844192) (lf 14698143899) (lf 14698143899)) (node (lf 1144019871287591070) (lf 8855392018564662329398) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 140202699612319) (lf 1103503967784779846) (lf 140202699612319) (lf 140202699612319)) (lf 3227927))) (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 9150593950447406153752) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 8265096213702441074752) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642343) (lf 127553416003606) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 647199) (lf 810742500255236140) (lf 647199) (lf 647199)) (node (lf 3288702989) (lf 8855392013067104190508) (lf 3288702989) (lf 3288702989)) (node (lf 1745107) (lf 9371954912317672259668) (lf 1745107) (lf 1745107)) (node (lf 1974385) (lf 127556637229126) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 125353654517818) (lf 12147925125) (lf 12147925125)) (node (lf 3557072917) (lf 8855392017465150701620) (lf 3557072917) (lf 3557072917)) (node (lf 123709622493337) (lf 16442982432) (lf 123709622493337) (lf 123709622493337)) (lf 16376496348)) (node (node (lf 120956615032972) (lf 6641602569237720039448) (lf 120956615032972) (lf 120956615032972)) (node (lf 5033730115) (lf 918839882200645690) (lf 5033730115) (lf 5033730115)) (node (lf 15101304993) (lf 91268592222216) (lf 15101304993) (lf 15101304993)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3441009) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 8486313016404165951532) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832738507) (lf 954875276826345544) (lf 14832738507) (lf 14832738507)) (node (lf 16712016101) (lf 108862389141536) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600842271574581133446) (lf 1035922481624170540) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4228259887) (lf 7527091336166825705524) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522401300) (lf 9372026978707803340900) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 811059) (lf 8781623064364780814404) (lf 811059) (lf 811059))) (node (node (lf 6715326495144419672198) (lf 1035933476472012864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855784546461073558) (lf 9371972909123995729972) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999920078253801626) (lf 1103490771497566246) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260675)) (node (node (lf 14966595743) (lf 8264952076524132401176) (lf 14966595743) (lf 14966595743)) (node (lf 55530505183301) (lf 136347495497786) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876069) (lf 8560181037701221892104) (lf 1876069) (lf 1876069)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 1035922479140782124) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1026940568519524424) (lf 6375989323) (lf 6375989323)) (node (lf 1941733) (lf 118758396592166) (lf 1941733) (lf 1941733))) (node (node (lf 1319057) (lf 954862086377865268) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 1116991671687921716) (lf 16040452263) (lf 16040452263)) (node (lf 16577667223) (lf 1103512759717183496) (lf 16577667223) (lf 16577667223)) (lf 2007253)) (node (node (lf 88520954929289) (lf 1026937272601968724) (lf 88520954929289) (lf 88520954929289)) (node (lf 434221) (lf 7527136373262611120182) (lf 434221) (lf 434221)) (node (lf 69825498701855) (lf 16443293766) (lf 69825498701855) (lf 69825498701855)) (lf 3244301)) (node (node (lf 87046201075363972919787536) (lf 1026904284635545624) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026937276495052932) (lf 1026940568519524410) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9003074085041038983332) (lf 96766418878476) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3162443)))) (node (node (node (node (lf 1138821) (lf 3440987) (lf 1138821) (lf 1138821)) (node (lf 2885984291) (lf 7822338305145354944536) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 981890277923422272) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 8191246162823429537812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 981868290979348504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994520702001000833034) (lf 1116987273641525292) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16174915729) (lf 8486457149184428113996) (lf 16174915729) (lf 16174915729)) (node (lf 132507192058063) (lf 108864402407486) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10182981044251920580612) (lf 105557411708939) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 132504104607889) (lf 1144013269854912564) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 1103472078725873686) (lf 66526963769417) (lf 66526963769417)) (lf 1693419988264484952)) (node (node (lf 10805797005) (lf 1144037459715145824) (lf 10805797005) (lf 10805797005)) (node (lf 4362592305) (lf 8855446061760190873654) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1103509465611436106) (lf 1843297) (lf 1843297)) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3424613) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 9371972893730832941080) (lf 11611185315) (lf 11611185315)) (node (lf 13893198019) (lf 9371900858127027437632) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227529) (lf 91269800181786) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1302673) (lf 864785695783780396) (lf 1302673) (lf 1302673)) (node (lf 130303739125901) (lf 8855419034664868462636) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794259) (lf 9371972926716181774420) (lf 1794259) (lf 1794259)) (node (lf 202317723664432) (lf 127557845188696) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 7822230218758660702340) (lf 131950724382778) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134152566751380) (lf 8412697181293080428596) (lf 134152566751380) (lf 134152566751380)) (node (lf 52232909840411) (lf 1103473179177041956) (lf 52232909840411) (lf 52232909840411)) (lf 1720444884563640382)) (node (node (lf 2214846487) (lf 7527046284777389129752) (lf 2214846487) (lf 2214846487)) (node (lf 14161584323) (lf 1026926274868150330) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 108860778528776) (lf 6913040483) (lf 6913040483)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3359091) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 819749694074175532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713566560397) (lf 1035940071326974024) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960203) (lf 91270471270436) (lf 16040960203) (lf 16040960203))) (node (node (lf 3288473613) (lf 819754091852234763) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 8486322028001467220020) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 1103469878763061256) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007267) (lf 8560262136579375169606) (lf 2007267) (lf 2007267))) (node (node (lf 48929945346069) (lf 116557292929096) (lf 48929945346069) (lf 48929945346069)) (node (lf 1107989974220062870) (lf 9150666023434607001652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853205) (lf 1103503965905731626) (lf 14832853205) (lf 14832853205)) (lf 3482023)) (node (node (lf 12819095703) (lf 9150395792063801491480) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 1008918473160097850) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339044) (lf 8781623031379431981064) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178821))) (node (node (node (lf 9740205143286557491204) (lf 3408255) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637733541) (lf 864785691287486508) (lf 15637733541) (lf 15637733541)) (node (lf 7449862223) (lf 1144034160575987784) (lf 7449862223) (lf 7449862223)) (node (lf 16175177933) (lf 7305793449980110340134) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 1026919677798285323) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 7822284277342989189172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716423) (lf 1103478675124649996) (lf 16577716423) (lf 16577716423)) (lf 8121147495)) (node (node (lf 119307817394325) (lf 1080980466318344199) (lf 119307817394325) (lf 119307817394325)) (node (lf 69823350956087) (lf 9150449851752004452406) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025195727) (lf 16443572328) (lf 123710025195727) (lf 123710025195727)) (lf 3162383)) (node (node (lf 15100813471) (lf 1143997876692008984) (lf 15100813471) (lf 15100813471)) (node (lf 12027628456416746422278) (lf 1026943867054456890) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731273252903) (lf 111060070252556) (lf 57731273252903) (lf 57731273252903)) (lf 3375437))))) (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (node (lf 15100813465) (lf 8855301930079440338968) (lf 15100813465) (lf 15100813465)) (node (lf 13893165251) (lf 1035953265466703930) (lf 13893165251) (lf 13893165251)) (node (lf 108203214782563847118798886) (lf 82473304375316) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 106507) (lf 774702708119928856) (lf 106507) (lf 106507)) (node (lf 15637815461) (lf 8486367059599694495788) (lf 15637815461) (lf 15637815461)) (node (lf 13893198023) (lf 1144037459110920264) (lf 13893198023) (lf 13893198023)) (node (lf 1957999) (lf 104465013653546) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 1080962875944468532) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 8855301945472603127860) (lf 12953460911) (lf 12953460911)) (node (lf 1108007568621060246) (lf 1103492968776024076) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 17114800375)) (node (node (lf 972865490711134356) (lf 1008926169741606923) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 140200686117039) (lf 1008906378532159542) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101321375) (lf 1103490773510832196) (lf 15101321375) (lf 15101321375)) (lf 3326223))) (node (node (node (lf 1335431) (lf 3277151) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8486457120597125791768) (lf 15235063971) (lf 15235063971)) (node (lf 12101532535098123534344) (lf 1116998268757803072) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9076843046387410583718) (lf 87970996813846) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13758472325) (lf 1026904287253135384) (lf 13758472325) (lf 13758472325)) (node (lf 783720904639398026) (lf 8412634126500250615852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1080987069697327248) (lf 8486529206778466173004) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16040911055) (lf 118760409858116) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408787) (lf 116553870163979) (lf 14295408787) (lf 14295408787)) (node (lf 12282405043) (lf 8486421107193269551156) (lf 12282405043) (lf 12282405043)) (node (lf 12691900403601361141784) (lf 1103500666028621846) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 136905708437736)) (node (node (lf 10805747853) (lf 1117018060974129252) (lf 10805747853) (lf 10805747853)) (node (lf 106115624206496) (lf 9371972910223507357750) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315872) (lf 1103512766159634536) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211553))) (node (node (node (lf 4630618117) (lf 3457383) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 7084360466799689891884) (lf 125906229436579) (lf 125906229436579)) (node (lf 42336231399437) (lf 9371954901322555981888) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835916005) (lf 111061009776666) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1695883) (lf 954857688331354156) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907620) (lf 9150611975841031946284) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1744981) (lf 9371972933313251541088) (lf 1744981) (lf 1744981)) (node (lf 16175177961) (lf 8560262132181328658494) (lf 16175177961) (lf 16175177961))) (node (node (lf 10256632912558071889926) (lf 139647305891898) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11437512784544503578662) (lf 8486511179185817124916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 1103490771363348516) (lf 122610379350219) (lf 122610379350219)) (lf 140204243271870)) (node (node (lf 6375596059) (lf 6715425574329711493144) (lf 6375596059) (lf 6375596059)) (node (lf 14161633475) (lf 112155286896698) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 130851011411976) (lf 15369789635) (lf 15369789635)) (lf 3178801))) (node (node (node (lf 188423) (lf 3408249) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 864785690750566444) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758931085) (lf 1008922871206674504) (lf 13758931085) (lf 13758931085)) (node (lf 16040681643) (lf 93469628776486) (lf 16040681643) (lf 16040681643))) (node (node (lf 10805715085) (lf 864790093830291508) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 918833285130829876) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 1103486371437723656) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2023603)) (node (node (lf 48930482233365) (lf 126452897726536) (lf 48930482233365) (lf 48930482233365)) (node (lf 32439015923739) (lf 918834384642457654) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843421) (lf 1103490772168654896) (lf 1843421) (lf 1843421)) (lf 3211529)) (node (node (lf 53328528793625) (lf 9371765728147973521432) (lf 53328528793625) (lf 53328528793625)) (node (lf 125908377247941) (lf 981901273039798330) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 90169349013516) (lf 130307766132933) (lf 130307766132933)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3490133) (lf 155659) (lf 155659)) (node (lf 106113677861009) (lf 954846689523990552) (lf 106113677861009) (lf 106113677861009)) (node (lf 48933166964805) (lf 1080990361923141690) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407277777095) (lf 108861583835156) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1155211) (lf 83566776221703) (lf 1155211) (lf 1155211)) (node (lf 127555161342116) (lf 918828887084433452) (lf 127555161342116) (lf 127555161342116)) (node (lf 16040714439) (lf 1144039658134208584) (lf 16040714439) (lf 16040714439)) (node (lf 13503521126143398363182) (lf 8560262121186212380714) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013756563) (lf 1144013269854748683) (lf 12013756563) (lf 12013756563)) (node (lf 11879686289) (lf 954862082686779444) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 1103472078591655956) (lf 1777753) (lf 1777753)) (lf 17114783975)) (node (node (lf 1269787) (lf 1026943869403299936) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1144014369366540342) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 17114587355) (lf 1103512763743715396) (lf 17114587355) (lf 17114587355)) (lf 3326229))) (node (node (node (lf 1597579) (lf 3408225) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 8412724187497681911832) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 8486421113790339317824) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454243941) (lf 108861718052886) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385041) (lf 1116976279532273688) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 8265096202707324796972) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 8486511196778003169364) (lf 6107603027) (lf 6107603027)) (node (lf 140203773452495) (lf 111063962566726) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14295441557) (lf 123154631229498) (lf 14295441557) (lf 14295441557)) (node (lf 12282388627) (lf 8265096207105371308084) (lf 12282388627) (lf 12282388627)) (node (lf 16711950553) (lf 1103509462390210586) (lf 16711950553) (lf 16711950553)) (lf 2007277)) (node (node (lf 87971266199692) (lf 1117019160485757030) (lf 87971266199692) (lf 87971266199692)) (node (lf 12953452704) (lf 9372026953419035902006) (lf 12953452704) (lf 12953452704)) (node (lf 123710025179297) (lf 82472499068936) (lf 123710025179297) (lf 123710025179297)) (lf 3227941))) (node (node (node (lf 9463472261) (lf 3309935) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 8043591158634331406380) (lf 12148056197) (lf 12148056197)) (node (lf 1495237412451287052) (lf 9371981922920320254016) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16712016103) (lf 91270202834976) (lf 16712016103) (lf 16712016103))) (node (node (lf 1433759) (lf 1026915282369413164) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 819754092120686644) (lf 1433647) (lf 1433647)) (node (lf 1531272257522515988) (lf 9150621013826612281444) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 974947) (lf 8560199085085080240196) (lf 974947) (lf 974947))) (node (node (lf 12282175639) (lf 954868683447631936) (lf 12282175639) (lf 12282175639)) (node (lf 105015642742935) (lf 8486529193584326639668) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 1103509463061299236) (lf 120410684874907) (lf 120410684874907)) (lf 3195139)) (node (node (lf 10805829787) (lf 7527082313574408159256) (lf 10805829787) (lf 10805829787)) (node (lf 46734143692867) (lf 125351037042746) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007331) (lf 8560172030501967134728) (lf 15504007331) (lf 15504007331)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3506553) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 981879282807029804) (lf 12282355879) (lf 12282355879)) (node (lf 8707854107422429315212) (lf 1117009263874179144) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 129757540335786) (lf 107763280150566) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 11879456905) (lf 918833285130780683) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1026919677798334516) (lf 12819226795) (lf 12819226795)) (node (lf 14967054535) (lf 1103500665089097736) (lf 14967054535) (lf 14967054535)) (lf 1108019663920054450)) (node (node (lf 88520954929301) (lf 139647037456456) (lf 88520954929301) (lf 88520954929301)) (node (lf 483373) (lf 1080963973643714614) (lf 483373) (lf 483373)) (node (lf 1826911) (lf 1103512762401538096) (lf 1826911) (lf 1826911)) (lf 3326217)) (node (node (lf 10625756950164884619280) (lf 954846689523875864) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1026937276964839618) (lf 1080980466318344250) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 9003074085041039229092) (lf 7453232280287582666764) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 8265006124671624741008) (lf 1080947480969412632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 48933166964745) (lf 1144050653250650170) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407143526599) (lf 8191237155624174780436) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1155085) (lf 83571943997464) (lf 1155085) (lf 1155085)) (node (lf 127555161325704) (lf 1026915279751938092) (lf 127555161325704) (lf 127555161325704)) (node (lf 16175079631) (lf 1144046255204073544) (lf 16175079631) (lf 16175079631)) (node (lf 16175194319) (lf 127555160834096) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801155093) (lf 100064886849590) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460881) (lf 1035926877187407924) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 1103489670777962516) (lf 66526426865737) (lf 66526426865737)) (lf 16577781943)) (node (node (lf 14698111123) (lf 1080987065200279648) (lf 14698111123) (lf 14698111123)) (node (lf 9371810785588483047582) (lf 9150539923744552026166) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587343) (lf 1103509465343000646) (lf 17114587343) (lf 17114587343)) (lf 3277079))) (node (node (node (lf 7158066364012550996100) (lf 3514795) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 9371954879332323426328) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 8486457142587358347328) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 8560172038198548529174) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 81605370723245044590002182) (lf 819749699509993516) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 9150539918246993887276) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (node (lf 62129856913457) (lf 130855172161606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14295408773) (lf 126450682773515) (lf 14295408773) (lf 14295408773)) (node (lf 1387137825643986964) (lf 9150539922645040398388) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136903762026649) (lf 1103489671583268896) (lf 136903762026649) (lf 136903762026649)) (lf 2089087)) (node (node (lf 120957017686156) (lf 774702702684110872) (lf 120957017686156) (lf 120957017686156)) (node (lf 5033746499) (lf 954868679756480570) (lf 5033746499) (lf 5033746499)) (node (lf 15101272225) (lf 7969741112153366380552) (lf 15101272225) (lf 15101272225)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 8855247897879028072492) (lf 125906229502117) (lf 125906229502117)) (node (lf 15906480331) (lf 981896874993221704) (lf 15906480331) (lf 15906480331)) (node (lf 16712081641) (lf 118757993938976) (lf 16712081641) (lf 16712081641))) (node (node (lf 1187857) (lf 1080958476085461003) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 7822239241346715402292) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237829) (lf 9372063007504822370404) (lf 121510599237829) (lf 121510599237829)) (node (lf 679987) (lf 8560289157077627813956) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 1035933476740448320) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 8855473082258443518004) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 990912328639266970) (lf 1103500667102363686) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293443)) (node (node (lf 10671579287) (lf 8412526029114077249560) (lf 10671579287) (lf 10671579287)) (node (lf 55531042054213) (lf 139646433034298) (lf 55531042054213) (lf 55531042054213)) (node (lf 55531981545509) (lf 7969903241739952013320) (lf 55531981545509) (lf 55531981545509)) (lf 3522871))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 1080958476085575724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731147) (lf 1035947767908483144) (lf 7449731147) (lf 7449731147)) (node (lf 1941709) (lf 122056931524646) (lf 1941709) (lf 1941709))) (node (node (lf 1450129) (lf 981883680853491723) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 1144013269854797876) (lf 16040583343) (lf 16040583343)) (node (lf 14967005383) (lf 1103464381473275916) (lf 14967005383) (lf 14967005383)) (lf 2007221)) (node (node (lf 119307817394327) (lf 1035944471588290644) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564735) (lf 7822284278442500816950) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 16443326538) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260685)) (node (node (lf 10625756967207516176400) (lf 1035911484024504344) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 8412670172895966150788) (lf 1080983764853276730) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 8560081960708442816524) (lf 1892455) (lf 1892455)) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3473755) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 8412634115505134338072) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 1008911876090298432) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805189808295) (lf 8560181044298291658772) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11611021453) (lf 1008889888475185176) (lf 11611021453) (lf 11611021453)) (node (lf 10994520702000933650442) (lf 1144008871808401452) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 16175079569) (lf 8855392030659290234956) (lf 16175079569) (lf 16175079569)) (node (lf 132507192058031) (lf 118760007204926) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268876947) (lf 105562444922938) (lf 10268876947) (lf 10268876947)) (node (lf 8855301943827497320592) (lf 7822338320538517733428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287234073) (lf 1103478675795738646) (lf 53332287234073) (lf 53332287234073)) (lf 206716307161192)) (node (node (lf 14832378011) (lf 1035953267681312868) (lf 14832378011) (lf 14832378011)) (node (lf 4362592289) (lf 9150593966940080570422) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018337) (lf 1103503968992739416) (lf 53332690018337) (lf 53332690018337)) (lf 3162395))) (node (node (node (lf 2483101701) (lf 3457381) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 9150666008041444212760) (lf 12148056227) (lf 12148056227)) (node (lf 14698537163) (lf 8412724209487914467392) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738633) (lf 93468823470106) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1433745) (lf 94567060275244) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 8855446056262632734764) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 9150666041026793046100) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 130856380121176) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1237015) (lf 136347495383051) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 8855419039062914973748) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275530) (lf 1103478676735262756) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 1720444884563509310)) (node (node (lf 4228128799) (lf 7822194189957278826520) (lf 4228128799) (lf 4228128799)) (node (lf 15235326147) (lf 1035933474257109050) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 111059801817096) (lf 6778806339) (lf 6778806339)) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3391859) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 1080976068271767624) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040960171) (lf 8560054952304818077732) (lf 16040960171) (lf 16040960171))) (node (node (lf 2214731785) (lf 819754097556504628) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 8855256909476329340980) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 1103472077786349576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007251) (lf 8560289158177139441734) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768329) (lf 116557561364552) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341787) (lf 9372026952319524274228) (lf 4228341787) (lf 4228341787)) (node (lf 14832853197) (lf 1103509463463952426) (lf 14832853197) (lf 14832853197)) (lf 3514795)) (node (node (lf 14966579351) (lf 9371756720948718764056) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 1026932871938015290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1603338648727093284) (lf 8560289124092278980616) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3195205))) (node (node (node (lf 10268778629) (lf 3441023) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 7527136367765052981292) (lf 11879637129) (lf 11879637129)) (node (lf 1695947) (lf 1026943867054456904) (lf 1695947) (lf 1695947)) (node (lf 16175177901) (lf 7969876236634862157862) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 1026919680415924276) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 8043645206227906461748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14966907031) (lf 16442818572) (lf 14966907031) (lf 14966907031)) (lf 8121147447)) (node (node (lf 119307280490633) (lf 1080980468130512980) (lf 119307280490633) (lf 119307280490633)) (node (lf 69823216705591) (lf 9371810780636921724982) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862875) (lf 16443621486) (lf 140202833862875) (lf 140202833862875)) (lf 3211535)) (node (node (lf 123705863954585) (lf 864774696171208728) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217785703672605851654) (lf 1035951066443415610) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 118756651761676) (lf 65428391780423) (lf 65428391780423)) (lf 3391821))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 9150449835259330035736) (lf 12953329809) (lf 12953329809)) (node (lf 15503777987) (lf 1080989262411497530) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777123) (lf 87970862596116) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 221195) (lf 810731499300257799) (lf 221195) (lf 221195)) (node (lf 15637717129) (lf 8855301941074556616748) (lf 15637717129) (lf 15637717129)) (node (lf 14966972619) (lf 1035953265466703944) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 118758665027626) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403111059) (lf 1116991671687872523) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 9150449850652492824628) (lf 16174686383) (lf 16174686383)) (node (lf 1108004269683425430) (lf 1103500665357533196) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16712130791)) (node (node (lf 972861642219094152) (lf 1026940571136852058) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117023) (lf 1026920777310076982) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862863) (lf 1103500669115629636) (lf 140202833862863) (lf 140202833862863)) (lf 3178773))) (node (node (node (lf 1597575) (lf 3318163) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 8855392002071987912728) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1144019866924679232) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 91269531746326) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758734477) (lf 1035911486239457304) (lf 13758734477) (lf 13758734477)) (node (lf 1417261) (lf 8855355984270085161004) (lf 1417261) (lf 1417261)) (node (lf 131956429406352) (lf 9150611993433217990732) (lf 131956429406352) (lf 131956429406352)) (node (lf 16040911023) (lf 122058944790596) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 116557561364538) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 8855355988668131672116) (lf 12148170915) (lf 12148170915)) (node (lf 15101272277) (lf 1103509462121775126) (lf 15101272277) (lf 15101272277)) (lf 136905708437720)) (node (node (lf 14832378005) (lf 1144039658134208519) (lf 14832378005) (lf 14832378005)) (node (lf 12953567408) (lf 8855473083357955145782) (lf 12953567408) (lf 12953567408)) (node (lf 193520556769312) (lf 76974940848136) (lf 193520556769312) (lf 193520556769312)) (lf 3244321))) (node (node (node (lf 2483200005) (lf 3309929) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 810742495758942252) (lf 12148121765) (lf 12148121765)) (node (lf 182524098199620) (lf 8855464081656258527296) (lf 182524098199620) (lf 182524098199620)) (node (lf 15638257893) (lf 118757591285786) (lf 15638257893) (lf 15638257893))) (node (node (lf 1302663) (lf 981879286095626284) (lf 1302663) (lf 1302663)) (node (lf 1062946280693907596) (lf 9371981911925203976236) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48933972369429) (lf 9150666047623862812768) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175177905) (lf 7969885260326791331908) (lf 16175177905) (lf 16175177905))) (node (node (lf 10256632915856673923078) (lf 105562176553024) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11437512784544503578646) (lf 8855446060660679245876) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066955) (lf 1103492970386636836) (lf 122610245066955) (lf 122610245066955)) (lf 140204243140798)) (node (node (lf 4228112407) (lf 810731499703140376) (lf 4228112407) (lf 4228112407)) (node (lf 15235375299) (lf 116553870278714) (lf 15235375299) (lf 15235375299)) (node (lf 15369789603) (lf 7305793433487435923464) (lf 15369789603) (lf 15369789603)) (lf 3211569))) (node (node (node (lf 319495) (lf 3424633) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 94562832302124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832738445) (lf 1026937269984591944) (lf 14832738445) (lf 14832738445)) (node (lf 130857723248842) (lf 96768163708966) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 11879456909) (lf 98965106786356) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 954862082686664756) (lf 12819243183) (lf 12819243183)) (node (lf 14967054547) (lf 1103489669972656136) (lf 14967054547) (lf 14967054547)) (lf 1859795)) (node (node (lf 48929945329673) (lf 126453166161992) (lf 48929945329673) (lf 48929945329673)) (node (lf 11584834533905444192282) (lf 954863182198292534) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 14832804045) (lf 1103500667773452336) (lf 14832804045) (lf 14832804045)) (lf 3227913)) (node (node (lf 53328528744465) (lf 864774695634288664) (lf 53328528744465) (lf 53328528744465)) (node (lf 117111747289221) (lf 1008922871206674490) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474179749) (lf 8560027917512914272268) (lf 128108474179749) (lf 128108474179749)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3178841) (lf 286731) (lf 286731)) (node (lf 123705863905425) (lf 981868287690866712) (lf 123705863905425) (lf 123705863905425)) (node (lf 57729259987013) (lf 1117019159478976570) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 127553281785876) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269899) (lf 83566776221707) (lf 1269899) (lf 1269899)) (node (lf 1044931881714614408) (lf 954857684640268332) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040845519) (lf 1080990361923141704) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538181550126) (lf 107763951239216) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 100059450884107) (lf 14161240211) (lf 14161240211)) (node (lf 16174686381) (lf 981883680853655604) (lf 16174686381) (lf 16174686381)) (node (lf 53332287332425) (lf 1103473178103300116) (lf 53332287332425) (lf 53332287332425)) (lf 2089207)) (node (node (lf 10404224882845061103626) (lf 1026943869671735392) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1144019871287656622) (lf 8265096208204882935862) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 14967070879) (lf 1103492972668338246) (lf 14967070879) (lf 14967070879)) (lf 3162391))) (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 8486511163792654336024) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 8855355995265201438784) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500755045) (lf 118757322850326) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647185) (lf 1143997877296545816) (lf 647185) (lf 647185)) (node (lf 3288703013) (lf 8412670155297269645356) (lf 3288703013) (lf 3288703013)) (node (lf 5704933443) (lf 8855446078252865290324) (lf 5704933443) (lf 5704933443)) (node (lf 140203773452463) (lf 118760544075846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190661) (lf 125351036928007) (lf 99516071190661) (lf 99516071190661)) (node (lf 819754100241744018) (lf 8412670159695316156468) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101272217) (lf 1103472079396962336) (lf 15101272217) (lf 15101272217)) (lf 2007261)) (node (node (lf 120957017735316) (lf 1144046255204073483) (lf 120957017735316) (lf 120957017735316)) (node (lf 1597507) (lf 9372062982216054931510) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 84671522357256) (lf 15101321377) (lf 15101321377)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3375473) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 8264952087519248678956) (lf 15369412773) (lf 15369412773)) (node (lf 182524098150412) (lf 9372026958916594040896) (lf 182524098150412) (lf 182524098150412)) (node (lf 136905372803301) (lf 96767761055776) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1695903) (lf 1035922481355735084) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 7084369478396991160372) (lf 3288719403) (lf 3288719403)) (node (lf 12544182333624451366932) (lf 9371981942711529554020) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 974931) (lf 8191327254005001420868) (lf 974931) (lf 974931))) (node (node (lf 12282159251) (lf 1008911878976176192) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322663) (lf 8855464075059188760628) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867210) (lf 16443031590) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227907)) (node (node (lf 10805829783) (lf 7822230218754297856024) (lf 10805829783) (lf 10805829783)) (node (lf 55530236715075) (lf 126450682888250) (lf 55530236715075) (lf 55530236715075)) (node (lf 1859779) (lf 7969885227341442498568) (lf 1859779) (lf 1859779)) (lf 3391797))) (node (node (node (lf 1368199) (lf 3539321) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 1008900880973905964) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 1144030862041055304) (lf 1695823) (lf 1695823)) (node (lf 130857051963562) (lf 108862791794726) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187977) (lf 954862082686615559) (lf 1187977) (lf 1187977)) (node (lf 16040452267) (lf 1035926877187293236) (lf 16040452267) (lf 16040452267)) (node (lf 14967054487) (lf 1103503963624030216) (lf 14967054487) (lf 14967054487)) (lf 2040053)) (node (node (lf 84122774184073) (lf 1035940071326973963) (lf 84122774184073) (lf 84122774184073)) (node (lf 532533) (lf 1116992771199549494) (lf 532533) (lf 532533)) (node (lf 69825498701915) (lf 16443228222) (lf 69825498701915) (lf 69825498701915)) (lf 3178765)) (node (node (lf 10625756967207516225560) (lf 981868287690752024) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 954875284410613892) (lf 1117009263874179130) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9003056068993060733092) (lf 93467883945996) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3457353)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1116976278525247512) (lf 1335331) (lf 1335331)) (node (lf 57729259986953) (lf 918839882200711232) (lf 57729259986953) (lf 57729259986953)) (node (lf 127008828350631) (lf 8560172037099036901396) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887652990688889487364) (lf 954846692946640920) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1400875) (lf 1035922479140896812) (lf 1400875) (lf 1400875)) (node (lf 16175079629) (lf 1144050653250650184) (lf 16175079629) (lf 16175079629)) (node (lf 16175194287) (lf 8781623053369664536624) (lf 16175194287) (lf 16175194287))) (node (node (lf 46732801122309) (lf 954863185889493046) (lf 46732801122309) (lf 46732801122309)) (node (lf 16174817457) (lf 1080962874132201524) (lf 16174817457) (lf 16174817457)) (node (lf 48933972287513) (lf 1103490770289606676) (lf 48933972287513) (lf 48933972287513)) (lf 2023607)) (node (node (lf 981871590588432522) (lf 1117015861950873696) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019320927797406) (lf 9371900852629469298742) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 17114587295) (lf 1103512763877933126) (lf 17114587295) (lf 17114587295)) (lf 3293463))) (node (node (node (lf 1089541) (lf 3375461) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 8855464059666025971736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13758980291) (lf 8855392024062220468288) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755017) (lf 8191246163922941165590) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 94561892663307) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 9371900847131911159852) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 8855464092651374805076) (lf 14295916739) (lf 14295916739)) (node (lf 202317723713640) (lf 118760812511306) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 14295670933) (lf 126453166161978) (lf 14295670933) (lf 14295670933)) (node (lf 99517816152213) (lf 9371900851529957670964) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117015867454554264) (lf 1103490771094913056) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 69826438225983)) (node (node (lf 1302559) (lf 7084324427007554584600) (lf 1302559) (lf 1302559)) (node (lf 13356277955) (lf 981890277923356730) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 96766150443016) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3482023) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 9150395803058917769260) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980237) (lf 1008918473160097864) (lf 13758980237) (lf 13758980237)) (node (lf 1117024664621465828) (lf 122056528871456) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140957193) (lf 1080958477897957420) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 8264961099116549947444) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 9150666050922397696102) (lf 121510599237781) (lf 121510599237781)) (node (lf 1666396739890462770) (lf 8781695121958818873412) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619768341) (lf 1080969473014235200) (lf 18143619768341) (lf 18143619768341)) (node (lf 1107989974220161174) (lf 9150620987438333214772) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 999919527894007962) (lf 1103503965637296166) (lf 999919527894007962) (lf 999919527894007962)) (lf 3318163)) (node (node (lf 12819095707) (lf 8486313005409049673752) (lf 12819095707) (lf 12819095707)) (node (lf 55531042086981) (lf 954875276826345530) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 8191327221019652587528) (lf 57731139018789) (lf 57731139018789)) (lf 3391803))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879637157) (lf 1116987273641410604) (lf 11879637157) (lf 11879637157)) (node (lf 6375989319) (lf 1080983764853276744) (lf 6375989319) (lf 6375989319)) (node (lf 1941677) (lf 127554489745446) (lf 1941677) (lf 1941677))) (node (node (lf 1204243) (lf 981883684142137396) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 864790089333997620) (lf 1450033) (lf 1450033)) (node (lf 14967005335) (lf 1103469879031496716) (lf 14967005335) (lf 14967005335)) (lf 2023543)) (node (node (lf 119307280507017) (lf 1035944469373550603) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738356244535) (lf 8412580088802280210486) (lf 35738356244535) (lf 35738356244535)) (node (lf 12913288357932668928030) (lf 16443441240) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3293453)) (node (node (lf 10805829785) (lf 1080947480969297944) (lf 10805829785) (lf 10805829785)) (node (lf 1026937276964839556) (lf 1117012562409111610) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61029942616135) (lf 107761535320076) (lf 61029942616135) (lf 61029942616135)) (lf 3244363)))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 9150503878454858579992) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745161) (lf 1026926274868215872) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266394310) (lf 8191327227616722354196) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 13758505101) (lf 1008889885857349643) (lf 13758505101) (lf 13758505101)) (node (lf 11745468587) (lf 7822338316140471222316) (lf 11745468587) (lf 11745468587)) (node (lf 131956429406412) (lf 9150539935839179931724) (lf 131956429406412) (lf 131956429406412)) (node (lf 140203907735759) (lf 127556100358206) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516071190675) (lf 9060286522) (lf 99516071190675) (lf 99516071190675)) (node (lf 1466419) (lf 8043699249423435006004) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 16442900502) (lf 66526963769369) (lf 66526963769369)) (lf 206716307161176)) (node (node (lf 10403094669) (lf 1035953267949748324) (lf 10403094669) (lf 10403094669)) (node (lf 35738356162593) (lf 9371954895824997842998) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556818520) (lf 1103509466550960216) (lf 193520556818520) (lf 193520556818520)) (lf 3195163))) (node (node (node (lf 4630585349) (lf 3506533) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 9372062965723380514840) (lf 15369281699) (lf 15369281699)) (node (lf 14698504387) (lf 8486511185782886891584) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642313) (lf 104463939911706) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1695889) (lf 94562832187403) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 9150593961442522431532) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728659) (lf 9372026969911710318676) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 127558247841886) (lf 16175194345) (lf 16175194345))) (node (node (lf 30238650343447) (lf 136348770959418) (lf 30238650343447) (lf 30238650343447)) (node (lf 134152566636692) (lf 9150566944242804670516) (lf 134152566636692) (lf 134152566636692)) (node (lf 1558297154224275482) (lf 16443015204) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 140204310388927)) (node (node (lf 6375612447) (lf 8264916047727113371672) (lf 6375612447) (lf 6375612447)) (node (lf 13624729795) (lf 1080969471201902650) (lf 13624729795) (lf 13624729795)) (node (lf 6778806307) (lf 118756383326216) (lf 6778806307) (lf 6778806307)) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3424627) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199971) (lf 819749695013699628) (lf 30239724199971) (lf 30239724199971)) (node (lf 130305886871693) (lf 1117004865827602504) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906463915) (lf 8560081973902582349860) (lf 15906463915) (lf 15906463915))) (node (node (lf 3288473609) (lf 98959939239947) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 9371765743541136310324) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 1103473177297993736) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007219)) (node (node (lf 48930482233367) (lf 119855827861576) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959840795) (lf 9372062981116543303732) (lf 3959840795) (lf 3959840795)) (node (lf 1810651) (lf 16443113520) (lf 1810651) (lf 1810651)) (lf 3547567)) (node (node (lf 14966841503) (lf 819738698957897752) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289283) (lf 1080976068271767610) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 81373255860236) (lf 128108474425541) (lf 128108474425541)) (lf 3227973))) (node (node (node (lf 10268844169) (lf 3473791) (lf 10268844169) (lf 10268844169)) (node (lf 15637815463) (lf 7822284272944942678060) (lf 15637815463) (lf 15637815463)) (node (lf 1695943) (lf 1035951066443415624) (lf 1695943) (lf 1695943)) (node (lf 15906676941) (lf 8560181054193896308774) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1035926877187244043) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 8265006135112823734324) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16577716375) (lf 1103486371706159116) (lf 16577716375) (lf 16577716375)) (lf 8523800679)) (node (node (lf 119307817394313) (lf 1117009264881107028) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691372719) (lf 918834384642572342) (lf 106115691372719) (lf 106115691372719)) (node (lf 123710025195679) (lf 1103489673596534846) (lf 123710025195679) (lf 123710025195679)) (lf 3244303)) (node (node (lf 123708011454623) (lf 7822284261949826400280) (lf 123708011454623) (lf 123708011454623)) (node (lf 12027736542807803314182) (lf 1080987063388209210) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808136231) (lf 127552744914956) (lf 61029808136231) (lf 61029808136231)) (lf 3440973))))) (node (node (node (node (node (lf 155655) (lf 3424597) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 9371810764144247308312) (lf 15100813457) (lf 15100813457)) (node (lf 15503843527) (lf 1117018059967332410) (lf 15503843527) (lf 15503843527)) (node (lf 128108608643271) (lf 91269397528596) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 352267) (lf 810731499300257803) (lf 352267) (lf 352267)) (node (lf 15637815433) (lf 9150449846254446313516) (lf 15637815433) (lf 15637815433)) (node (lf 16040714443) (lf 1080989262411497544) (lf 16040714443) (lf 16040714443)) (node (lf 69826572574799) (lf 127554758180906) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013723795) (lf 1116991672963498036) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607919) (lf 9371810779537410097204) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568620961942) (lf 1103503963892465676) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 2040055)) (node (node (lf 972865490711134344) (lf 1035947767908483083) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 140200551833775) (lf 1080963973643829302) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 1103503967650562116) (lf 140202833862815) (lf 140202833862815)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3342687) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 9150539907251877609496) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 7822338327135587500096) (lf 50033081294923) (lf 50033081294923)) (node (lf 9076870067985174806694) (lf 7305658333195195957270) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7527046280383705464964) (lf 1035911486507892760) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 9150503889449974857772) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429389968) (lf 9371972922318135263308) (lf 131956429389968) (lf 131956429389968)) (node (lf 17114718415) (lf 127556503011396) (lf 17114718415) (lf 17114718415))) (node (node (lf 10268876933) (lf 119852807700491) (lf 10268876933) (lf 10268876933)) (node (lf 12148170899) (lf 9150503893848021368884) (lf 12148170899) (lf 12148170899)) (node (lf 16711885013) (lf 16442933274) (lf 16711885013) (lf 16711885013)) (lf 1121531563521933528)) (node (node (lf 14832377997) (lf 1144039659006836836) (lf 14832377997) (lf 14832377997)) (node (lf 12953567392) (lf 9150620988537844842550) (lf 12953567392) (lf 12953567392)) (node (lf 15101321437) (lf 81372987424776) (lf 15101321437) (lf 15101321437)) (lf 3277089))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 7527082324569524437036) (lf 11611185285) (lf 11611185285)) (node (lf 1495237412451287052) (lf 9371972915721065496640) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905372803303) (lf 8560172040397571784730) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433735) (lf 1008900883859898412) (lf 1433735) (lf 1433735)) (node (lf 1062944631225090188) (lf 9150666019036560490540) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 9372063005305799114848) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175145137) (lf 8191246189211708604484) (lf 16175145137) (lf 16175145137))) (node (node (lf 10256632915856606773254) (lf 105562444988480) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512780695877238806) (lf 9150593965840568942644) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245066907) (lf 1103500666968145956) (lf 122610245066907) (lf 122610245066907)) (lf 140203706269886)) (node (node (lf 6375596055) (lf 7084360455804573614104) (lf 6375596055) (lf 6375596055)) (node (lf 8338874188302428700867) (lf 119852807815226) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 7969876220142187741192) (lf 1892579) (lf 1892579)) (lf 3244337))) (node (node (node (lf 581639) (lf 3449251) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 918828887084318764) (lf 12282290339) (lf 12282290339)) (node (lf 15906480269) (lf 1035944469373550664) (lf 15906480269) (lf 15906480269)) (node (lf 130857723248810) (lf 8781442903887011250214) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187981) (lf 98960878764043) (lf 1187981) (lf 1187981)) (node (lf 16040468655) (lf 981883680853540916) (lf 16040468655) (lf 16040468655)) (node (lf 14564352199) (lf 1103490769484300296) (lf 14564352199) (lf 14564352199)) (lf 1859763)) (node (node (lf 48930482233353) (lf 131950724382792) (lf 48930482233353) (lf 48930482233353)) (node (lf 532539) (lf 1008906378532044854) (lf 532539) (lf 532539)) (node (lf 1810645) (lf 1103503966308384816) (lf 1810645) (lf 1810645)) (lf 3260681)) (node (node (lf 53330676293657) (lf 83567716024344) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311429) (lf 1026937269984591930) (lf 125907840311429) (lf 125907840311429)) (node (lf 130307497435301) (lf 91268860657676) (lf 130307497435301) (lf 130307497435301)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3227993) (lf 548875) (lf 548875)) (node (lf 123708011454617) (lf 1008889885857742872) (lf 123708011454617) (lf 123708011454617)) (node (lf 40136939708425) (lf 1117024657037197370) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 7305793440084505690132) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1400971) (lf 83572212318232) (lf 1400971) (lf 1400971)) (node (lf 127554490237064) (lf 981879282807144492) (lf 127554490237064) (lf 127554490237064)) (node (lf 15101190349) (lf 1117019159478976584) (lf 15101190349) (lf 15101190349)) (node (lf 16175194343) (lf 108863462883376) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 100064886734902) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 1008905279020531764) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769429) (lf 1103478675661520916) (lf 66526963769429) (lf 66526963769429)) (lf 17114783927)) (node (node (lf 10404368998033136959498) (lf 1035951068658057312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1144019871287656606) (lf 8486457137089800208438) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202699612367) (lf 1103500669249847366) (lf 140202699612367) (lf 140202699612367)) (lf 3211543))) (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8855446045267516456984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 9371864829330008408128) (lf 120410416455883) (lf 120410416455883)) (node (lf 57731273498697) (lf 122055857782806) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 385031) (lf 810742494416699403) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 8486457131592242069548) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 9150593983432754987092) (lf 5704933395) (lf 5704933395)) (node (lf 9372026984762097385646) (lf 122059079008326) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108257235077) (lf 125351036928011) (lf 117108257235077) (lf 117108257235077)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 16711884953) (lf 1103478676466827296) (lf 16711884953) (lf 16711884953)) (lf 1941725)) (node (node (lf 120957017735308) (lf 1144046256076603504) (lf 120957017735308) (lf 120957017735308)) (node (lf 4765294659) (lf 105557948629050) (lf 4765294659) (lf 4765294659)) (node (lf 15101305049) (lf 87970057289736) (lf 15101305049) (lf 15101305049)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3408241) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 8412526040109193527340) (lf 15369281669) (lf 15369281669)) (node (lf 13758980293) (lf 9372062987713613070400) (lf 13758980293) (lf 13758980293)) (node (lf 16175145189) (lf 107762877497376) (lf 16175145189) (lf 16175145189))) (node (node (lf 1695919) (lf 1035922479140667403) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 819754093060210740) (lf 3288719399) (lf 3288719399)) (node (lf 1531270608053633044) (lf 9150666049822886068324) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 811091) (lf 8560262135479863541828) (lf 811091) (lf 811091))) (node (node (lf 12282224791) (lf 1026926277485690944) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322647) (lf 9150611980239078457396) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253867162) (lf 1103489671985922086) (lf 999920078253867162) (lf 999920078253867162)) (lf 3252619)) (node (node (lf 12819112095) (lf 8043591147639215128600) (lf 12819112095) (lf 12819112095)) (node (lf 46734412161093) (lf 131948912115770) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859747) (lf 8191246156226359771144) (lf 1859747) (lf 1859747)) (lf 3359031))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 1026915279751823404) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 1008926169741606984) (lf 5302214727) (lf 5302214727)) (node (lf 1974509) (lf 111061815083046) (lf 1974509) (lf 1974509))) (node (node (lf 11879587985) (lf 954862082686615563) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1080962874132086836) (lf 12819226791) (lf 12819226791)) (node (lf 14564253847) (lf 1103509461182251016) (lf 14564253847) (lf 14564253847)) (lf 2007269)) (node (node (lf 119307280507029) (lf 1008922873824018516) (lf 119307280507029) (lf 119307280507029)) (node (lf 532525) (lf 864791188845625398) (lf 532525) (lf 532525)) (node (lf 69825498701903) (lf 16443277380) (lf 69825498701903) (lf 69825498701903)) (lf 3195149)) (node (node (lf 10625756967207516225552) (lf 1008889885857628184) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1026932878448541828) (lf 1144030862041055290) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074083391570215076) (lf 8560054939110678544396) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490121)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 2617548835) (lf 1143997876692123672) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 954868679756546112) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941383) (lf 7969885233938512265236) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887797105876965343236) (lf 954846689523597323) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 10994466657705893576714) (lf 1080958476085690412) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15101173905) (lf 8265096220299510841420) (lf 15101173905) (lf 15101173905)) (node (lf 140203907735783) (lf 107764890763326) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10182836929063844724740) (lf 1008906381418037302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16174686353) (lf 1116991671688036404) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 1103509461987557396) (lf 66526426865689) (lf 66526426865689)) (lf 2039929)) (node (node (lf 10805797013) (lf 1117015860944044043) (lf 10805797013) (lf 10805797013)) (node (lf 1581121) (lf 8855419040162426601526) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161129118) (lf 1103500669518282826) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3326231))) (node (node (node (lf 872488965) (lf 3391845) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 9150611964845915668504) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698520779) (lf 9150539929242110165056) (lf 14698520779) (lf 14698520779)) (node (lf 66528037642341) (lf 8560262110191096102934) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187975) (lf 94567328596012) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 8412697176895033917484) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 9150611997831264501844) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138928) (lf 127556905664586) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 117110136283269) (lf 131950455947322) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751396) (lf 8265123228703135580212) (lf 134152566751396) (lf 134152566751396)) (node (lf 1794139) (lf 1103509462792863776) (lf 1794139) (lf 1794139)) (lf 1720444884563640414)) (node (node (lf 2214846491) (lf 774702703623634968) (lf 2214846491) (lf 2214846491)) (node (lf 13624713411) (lf 1008911876090232890) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 107761266884616) (lf 1859683) (lf 1859683)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3506545) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 9371756731943835041836) (lf 125906229436549) (lf 125906229436549)) (node (lf 121509793849541) (lf 1026932871938015304) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040960227) (lf 127554087092256) (lf 16040960227) (lf 16040960227))) (node (node (lf 2214731789) (lf 1116987274916986924) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 8412535051706494795828) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1103458883646619656) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023669) (lf 8191327255104513048646) (lf 2023669) (lf 2023669))) (node (node (lf 13745439023113) (lf 1116998270033264704) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107986125593821334) (lf 9371981916323250487348) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 16443064362) (lf 15101305051) (lf 15101305051)) (lf 3449251)) (node (node (lf 14966579355) (lf 8855247886883911794712) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 981896874993221690) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339076) (lf 8560262102494514708488) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3350935))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 1144008871808286764) (lf 11208532105) (lf 11208532105)) (node (lf 7449731143) (lf 1117012562409111624) (lf 7449731143) (lf 7449731143)) (node (lf 16175177957) (lf 130853024677926) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 1008905281906409524) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446957) (lf 7527136372163099492404) (lf 62126769446957) (lf 62126769446957)) (node (lf 14161600663) (lf 1103472078054785036) (lf 14161600663) (lf 14161600663)) (lf 8523817079)) (node (node (lf 88520954912905) (lf 1035944471856726100) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956091) (lf 8486367065097252634678) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321435) (lf 16443490398) (lf 15101321435) (lf 15101321435)) (lf 3326221)) (node (node (lf 12953329823) (lf 1116976278525132824) (lf 12953329823) (lf 12953329823)) (node (lf 1630279) (lf 1144034160575987770) (lf 1630279) (lf 1630279)) (node (lf 61029942616103) (lf 108861046964236) (lf 61029942616103) (lf 61029942616103)) (lf 3342667)))) (node (node (node (node (lf 1597573) (lf 3211615) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 8265096191712208519192) (lf 11476967587) (lf 11476967587)) (node (lf 12101532535098123534404) (lf 1035933474257174592) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9076870068535266394278) (lf 8560262109091584475156) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112711552868493) (lf 1026904284635267079) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234467) (lf 8043699245025388494892) (lf 11611234467) (lf 11611234467)) (node (lf 123159128408208) (lf 8412724216084984234060) (lf 123159128408208) (lf 123159128408208)) (node (lf 140203907735727) (lf 108864805060676) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117108257235091) (lf 9328721978) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 8265060178308352278580) (lf 3691421747) (lf 3691421747)) (node (lf 66526426767385) (lf 1103489670912180246) (lf 66526426767385) (lf 66526426767385)) (lf 206716307046488)) (node (node (lf 14832328853) (lf 1080989262411497483) (lf 14832328853) (lf 14832328853)) (node (lf 4362477601) (lf 8486529194683838267446) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401457315872) (lf 1103512765085892696) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244315))) (node (node (node (lf 1409392645) (lf 3359079) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499043) (lf 6715425585324827770924) (lf 99517413499043) (lf 99517413499043)) (node (lf 8043708269824413548682) (lf 8855446067257749012544) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13282196222757368004680) (lf 107762474844186) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1302667) (lf 94567328710700) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 8486529189186280128556) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 9372062998708729348180) (lf 14698569923) (lf 14698569923)) (node (lf 132507192074417) (lf 130857453863016) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84022336846697872777953286) (lf 139646432919559) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 9371927873127721943092) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 1103486373316771876) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 140203773386943)) (node (node (lf 2080595991) (lf 8855211858086892765208) (lf 2080595991) (lf 2080595991)) (node (lf 14161600707) (lf 1116998268757737530) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 122054918258696) (lf 15504023779) (lf 15504023779)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 7527091331768779194412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14832738501) (lf 1144026463994478664) (lf 14832738501) (lf 14832738501)) (node (lf 16040878283) (lf 118758262374436) (lf 16040878283) (lf 16040878283))) (node (node (lf 3288604689) (lf 98965375107124) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 864790088797077556) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 1103478674856214536) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023651)) (node (node (lf 48929945346057) (lf 123154362794056) (lf 48929945346057) (lf 48929945346057)) (node (lf 3959775259) (lf 864791188308705334) (lf 3959775259) (lf 3959775259)) (node (lf 15101305045) (lf 1103486374122078256) (lf 15101305045) (lf 15101305045)) (lf 3383707)) (node (node (lf 1318945) (lf 7084369463003828371480) (lf 1318945) (lf 1318945)) (node (lf 125907840311491) (lf 1117004865827602490) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474425509) (lf 82472767504396) (lf 128108474425509) (lf 128108474425509)) (lf 3342661))) (node (node (node (lf 684626317392527492) (lf 3506559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15637733513) (lf 8265006130714777223212) (lf 15637733513) (lf 15637733513)) (node (lf 1827023) (lf 1080987063388209224) (lf 1827023) (lf 1827023)) (node (lf 15906676909) (lf 8560262118987189125158) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 1035926879670681652) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 8412580087702768582708) (lf 11879702701) (lf 11879702701)) (node (lf 1108007568621060294) (lf 1103489670241091596) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 8523800631)) (node (node (lf 720660063086346376) (lf 1144030862041055239) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691372703) (lf 954863182198407222) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321423) (lf 1103490773108179006) (lf 15101321423) (lf 15101321423)) (lf 3260687)) (node (node (lf 10805780625) (lf 8412580072309605793816) (lf 10805780625) (lf 10805780625)) (node (lf 12027736546106405347334) (lf 1117015860944044090) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 65427854647335) (lf 7453376395475658784780) (lf 65427854647335) (lf 65427854647335)) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p33586 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcea139c06d04e50a8e04782a2844b023c11244dd8de21372204c06f0811054603581508bd31bbc2f445f18dde17c22f6c6ef0bd917be37785ee89c71bc427144df8de2137a26dc6f109b5138637884e086731bcc19c433d8de60cf2391c6ed0e451c9e37687268e431c14390503380a23c8276ec06d1db940c61798fc68f731ee414b502f8cfa1cc27edcfdb00e53e460e6806b02d63e420c6c08501f20632816c5cd006540ae23184a0a053119c78850278ad206b214dc2d101be0e7417c41c1810a07041b080fb00ca0b6c10d8341053540960a98f75809601a47ba474f8b66129214dc29b0e9e1ef2811c0f1094940862cb901f8972154a80ec6750589406e3488746a03303c425047f78fae1fda3cdc86f0f35405e04180d9055e010404a501581ee055409f5013805e006c1f850118c5a2dd2807c1cd01a1403601883f2a0170144780426180ca0982804c0e900ff01a403f477f80d24022059c77f01654026296807ea00f03cc23e80d0a00b03cc7c14fb59f6a0262801c30301a1400618280d09fff0e740f44ffd81ce06ca2d5c5ab0a093fee3f087609ff3059c0f54ff78fc61fce43887f29feb023c17080d08f1b1e344378f989fe701b417180d09fe3062c0d74f079e0e06ba7f7c23506da0be23cac3410f293fb601b80988f071e0c059477981661de4437876100ed3fae030815b02813fa63bc80b29fcf0c541d44f7f9efe098242dc87310b61b527d4c0611f513f963b287c69f5300ec0394f8f80c23e323dac061007a106c03a479580c21e5441287b504be00440028f8e8f2b01843b487951f513f8e030815b02893f863e5879e9fbf033c25247dd90be1f727eec21f05891fae3eb87ea9f6b3ed4059477b8ef602ca7edcfbf03d13f6603080d5012a01d47ebc7650ee11f5643987d48f7f1f2c3d247758f7e20943ba4fd58ada1d727e9c4ab0a2e3dba3adc75b10153f46253859e9e6b1bdc38d481790e6205a432c86710c91e063c080b2900b21cc40247b98f723cd417c4fcf84ea0d4a7e6c20907513f2e0ea83949f9318b4778487590ee21d47b147878f0e21c43b14fc7890203427e2c48d0b2d3f0e43787b89f83077406847b190be1ec27dfc7a50ecb217c3b24fbd82b607a23bec0630ef93e8e07885b304251e4606683948efb02cc3be874f8e9e1e440a347bb8f763e8c17d476f90e21dba3e1c7c305f53eee32986c89f0f1b547c388349f57021c032821b1f560a5c3d78fb990e21eea7dbc20907553ed63bc886f0ed93ece06c82af05f53ec63be80b29f5f02cc1fd877d0fcb217c3f24fad8f6a20943f44fab84360982798c04d1e613ea60398003027d3e9e04a82f91f4b1dbc7d1c8710f893e86048847b01a11f2e42f87908eab1d543e54f9f90de1e327cac0631f293e76031803b01b6056c7c6c0731ef702cc7bd87608f5b3e343d6479d90e21e723f0c86f0fc13e6e1d083909f331e840f54f9781be07a40598f7b0f413e5607d8f9381661df43a7879102813e4607e81508f271e4c42487b29f1f04fc039878d1f1b21bc3b04f8b8f463e2643887869f0f21dc42c4f8581be3df27c1c47f01a13e063aa87b49eff1ed405987550f010656046810503293df617c87c381661f0c7bdc86f0ef13de605c885381760e523acc75910a53dde37e884d909a1ce23abc8650eae214435a4f7581c201fa772c6f70e723b9438c4f738ada16727b8c24d066d3ba60468194871f1bdc774438d871e032c1c64f3b819a0e423e9c6970e851d7628c863d1e751c963ae87d284531bc42938724844f089c11486ea9edf132c7b6c80b0e3a1d6e3ad886a9ed73d4c3afc75f10e93da679c871c9ecf052c1ab4f658df218d438c4f638dee1cea3e6c8730f993d863798f608ebf1d7c430871c9ec30c8c19c4f5f95020d9c5374f5d8e123d1a7adc6ed0ca61c8a414c8750ebe20a42ce47218dda1c827acc6f70e393d5e79480329eab201c2654f518dda12c42938f509ea71bfc39d4f51826a13723e7c8770f9d3d3e2ce8f4d900a21cc4154f4b83fe04ac0d64f498de212c42948567025613727a3c6ed0e49217642e86d4900f219c4034f458e061d0a3ccc75b0f313d0e401881590ee2052390c6470e410c661d4830786320c1c0684f418db23bca79fc2eb05453cf639b884d8d6a21d443b884c9e771c6479cc59d094f2194433882c893b127405e84a69e6f006c01783ec9e270ef478943378de60cda79ac86f0f853cce037871108113cc603480e902ee01fa797c7e71e5b21243c94f2b818603240194f298442088c37545018e221404037848308113c9e24680d09e4b1b7c37285029e471c1439345a18ada1682790c0e900d205f403f4f1f82f214d278ec6810e611ca637687289e371bb438187249e3316b478bc47f09493c5617386ae9e270244241843e8a0f141c37085009e2316c43984f0f8b4e1cc277fc091076e3bfa786c47d1e1701bc1da84089e1311f42524f0783a216b4782c47f0b2d3c0e034847d08113c0603480ed00fd3bfe227847b087d3bf625d84bd0dd21b6c19b8efb84ae090c0194ef98df6147438e4ef78d023bd636d8ef38ad21cc2112c22505453bc638d85d91ddf218c41bc873106d3bb62b087309dd71ba4370826f06ad3ba638d8ee78e723b964308ee390ee21d2770c6fb0e393b7e25a84b700653b7611282e904e5) (ReplayFast.packedGroup 6 0x3daa8afc569014a06ca8aec2e50729456e84283aaa2b3123478a51579dc61cda8aacaf306e229da8a9c37114d90fd6107855f07e9209e2dc85d88c07180c4138834a2a3167c8a7c83110fd45362b185b4a2970c241d55149848a0cda8a3c129067145162af8730a287157c26d51418dee3f4a89fc4b90a9d44f61b983a6a27719bc3985139877a10221fac5b5075642141d343eb87d6007c1fa513788aa127289ac45907e944ce07380a6a263015c22c912f876e0fb2896c6e70bdd44ae3838f46a25315b42cf51278ab212cc26e5125886e432a891c805106e175c36784c8a2431bbc398511f84a60cea88ac55b0dee170421b854d222a199288ec14b0e2a142288dc3150d91446625884dea22f093419e51158d0615ac39b511389621372888c3e30bdd443e3798730a21b1704332510b84120e9a884c55b086e1532883c82b0b3944162e280328a7f15b429f4f55810a022487484ab1eaa2062881c6750e61440618a83aaa05f1bbc81750ff83ce169287ec13309c143ee2e285c3006543e628784cb022206cc87bc1df0b4943d6259854ca1e71b842a649878d3e0342103c20703f203424bac135067525b609584dc926719c439848fd88a61cc2467c6590e61206e40d88cf0e621bcc47e83691265206e04280890106159c2ae856912ea261c4b690e910361ffc22450f18112020c22448cf8cea233c1b58932a1df0c241d250ed88fe126c06850eb826a1372874c4ab0a813f2e1758fcaa1cf01943f487e51f023ec40068260a1cb02242398842a1c7156c2a9507983d241e404a50e18ede1f8a86fc3b3082a0fec86ecffb00ed3e0e0e880f11f05436e7cf876ca1b300f406e841b00ed435e2e38664a1ab158c0d950d39ff601d22c4c58909721532868c68108d5433e04a907903d543361ce81bb1fb5432e25c85570aee1532864c15109da062283bc67120ed1eee15382190f75431e2d78730a18b1b04252502d8b9e40b2861c6130c2e1baa860c5650de21cc285fc5670e6142f6172831aa1771c3c3a050b987820efc37550b7834e1cc285ac47d081142ce25884daa0970af482550b1908a206429d50af8d3a1d02856c323066d42ae03581d901a142a638685810e89429e03a90a59fae025a851c1db02a14286339866aa13f1a9c3a0509d8b8217a284dc66f21331a44334500f80d6403a84bc16d00fd42563628730a127035401b8072a1230b647d8508f819e127a846c1dd0715422e2328730a11319e439850878cf60b1a842c2e503ba4012841c1dd1e4d03ae075807ea1031abc2e3866aa0ff0ebc1fc507d8d260342818c1d900d640c283dc1eb012e41e63b787a2a0db1234836434f869e0d243754f2785e63c9a83bc5c10cd541d63c48770a0e719bc3355071a0c61292837cfbf03d541b639f905ca0d71e6c0c7477581be00fc3ba4dff9bfe17e4700477585521dd2834cf9f2081419e0a08f2d0ea13dfe8318f7ea0cb11f424f4f7f81c63dfa831c6c30e6140a68148760a0c300c41f7505f8dda1cc23dfc59b03d61efc0a04f9990863e6282ec2f30d5d416e090823b00650f2e1e58118a0b3131c08c4fe182823f840c7504da09a0e2a82bc5650e6141562458f0aa0a7013c03f50518e7e0e42827c38d07161c34826c2f30e81412e23380a6a0931c343a050478cea0b0a822c1d9208703f40a85041837e03ec0a0503f807e02523ddc2cd0f760a5a81ec6730e6140ee01681070672096281cc76500e540de1da83eea0533e7c425501581ce118c05350078bca1ee61da83f0800b0aa4166808710e600143dc4775812a1dd414b4fed8f9605027f5c3bb07721baa234c055057e11a40534fe98e1a16043a04fd98272159c0d74fb5859e3eae06c8041055e21ca7d3c0f1093d1ece06c82cf0082085c157825f0f5e1dbc04a41478f663cb40a34f9d86d2045a7bfc4a5205212821acc71506a50d461a886e306b121de7d683fa8f730b343dc487381063e9a438c0831f6921be0328f7e90cf013403f485f83723e72280c5010a0521760418fd890b306e480a485580de401a425c1b91fd521260418fec908f0b547d5407780c201da039c06100e501e6030807880eb018403a425f80ca097a04cc08301310a5e0438296831f02140c743fd80ce0ff21fdc06707f5025604180948857022421543f980ce0fe2200c06708010ffe03383fe84cb0194132426380ca098a0a3c063028d050603181408287018c0a1414580c6051209fc063027d10a60448428812f020c04b442d811210b214cc08705312116433885c9083219c42047d190ce1f4241cc86710711fee43987fa8e9b217c3a6480f90be203a3d5c85f0f551e2642f8788908721bc7f4483390de211a3f8c86f0fe120c64198830903b20cc40e480b9066202a400c83310011fbe41987ee907f215442147ff90aa1ffa3f6c8550fd920ee42a883a8dab21dc36a482790ee20fa3ebc7d7104d204e3eb88128fbf1f5c3ef4825904a212a411c8251089204642488228fb7212440847a790921e9a3a5c8710e951ea643887da8ea721c43d446d590b21b5200ac75300291d463a880148e9b1d3400a474b8e9600527edc0db00c23f6a7a5c5671e9506360db818c9ea3159c7a842298e0e08a279fc08f1e7d3c8e3768f22a06b03b47844f1981e23c6221fc091087d029e04580a68bd71bbc2f5433b8de6)) (q (ReplayFast.packedGroup 6 0x3c4a7f0c05b07dd2e962ad842f0b112dae0df80fb02aa3f8249bc6f90df61bd48548fe90b020bcc5d292310ac6302c5b586ab071224e449b80d1177a0dbc1b68a73040e2bbc04d86f3064648b425c90cb0cbe1baa918d21b16d548be3798f1c974b1bec1b386f9174948b60d790d501fe3ba28f1c5811fd242a429291d11c7a478c7c8834909621bc427f84db1e1a184c3754ba59fd242a45d283810d4231225d2cfe90d422e92915c863106e175a914c697244f1c2c3a052258df21c62911c4b124431c54375521f896a0fba90ec6d10665486e38783810e89486625c854d2272142290bc3d10c76175a90ac1cf22f5484e37b8718a423143431c920f87a6448a906c84f0d71482e3979209835e06b402980a6a40f10dc23552058c5e16e42eb8445100220f2897c5eb0bd2017489752038e2a13fa900c327024a0cea8ffc56d0a7547f634080a5058947ee088833ca3f33aa46e1840f1d6547de6d88e6b081e39b28f3c83910a1474e8c188b2a377022c047867f04a60b1a8c1c08b011e0c2412282c09d0f091419e48b3a30622cc8f3893d1d0e24e448786fb116e46ec38d871d0c6e24c41b888df2396445c49581350a1e24928ddd1cb125621ac41888690eb224e48dd91d30ad61c343a086830d6a47d631e891ea3a7472c2ce892aa30722cc8f3893d121e030405f83952306472c495518392860e9c0ef8201111e3be428e886b1062167c2b5856d23e93a1e8fb802901823a1c13983150186030405f80b5074a0eac8c183949d0f0c548fb88b3116e0a2c743824d23a53a1e8fb83151166479c49e88b70186030405f80b5074a0eac1ca8e87126a460e34b870b22361d0433c91829d0f24c418a808b011e18b47438dfd05523a4a8fbc8b323ce24f445b80c1005218a432783150c9224c41398935123e472c495851923ee3d947778826a3ef02d400c823104660a2446f807f067a05dc1d551e7a3ca479a8fad1ed125122ce8fa91e5116647128fac8b323ce47123e9c70b0fa5479e06180b504521c1c39191e7093d47ce08884caa3e31c1c7ad51ef818602d425251ed812202342ae8550a3cf15a48f351eb8e0a1c8a8f4c6bd0949479e06180b50122022c015801923ce0fc423586c30949479e06180b50c9a12928f2c52b225522ce1b588b2a3c712c42c0870d0a05478610783aaa3b302440479077011600ac00c867323b142663379098a3bf202c26451db8cee1cc2462c66b0cda19bc35748c38d1e1b22459c8b323b6231446151cd8aae4732462c6fb2396231c287871d10c621ac402883121ee23128eec66f0cd1476e2b3808b011a06c409a8369116147661f8846a918b022c04681af0356157408891c71189475e045808f062246f28eac72f0589472e045808d2395474e1b888dea3a3157c2929112a39f0dec1c751cd812202342bd8550a397158c10481aea39314448e3c4ab0995470e048808d0ab2470a8e2c36b11ad3f660458027003202347ec81aaa38712cc2a951bf8e5e06ba302c6050dd546f633d82c4a1bf11bc86f501f811e022c80f45558122023425c858b0aa94266048808f2131407e18482c49edf0914163486d8df621b2741c20f1c791c96392834490db0d1438e87258e4a21b2722c281075538f62c085b4929715b429e49158122023480f48f1806e01d47eb884891b73dbc01380bf02a246f48df8915129646fc01380bf02a23d247b780c1011602341c58201122e06ac0d7811102521574478836911b523c6048808f06421bec1b488f111ee23d4255850f0996200c36a85b70cd5245648a894d84020e9a4a5c08b011a1cbc0d78f91036124567228f49011e023448b89151d060d7c71e4917811602342b18203035d245648b850f12960dd448a4917929a0dd448b4e45811e02347228e8506c23a6a8dfc027017e05448de8f6f237e080489591c186ce255a8dfc027017e05448de808b011a06ac094912b06d2241a7b7c027017e05448de8f6f225624f27b7c027017e05448df8f9102223d24492890f0116023437d81af0aba158c494892b0956143c7b751bf804e02fc0a8808b011a06ac100891b011602340d8872f237e0ce41b688dea37f024404786e70cd546f6045808d02de05cc0d54845908a21ea8ddc519123d46e6383852f1e8d46de02b80a6a36b08ac11686eaa36711bc1d984011fee10b28d8c0f3094546be2fe8400a35b02242388842a357039415a80a68e731bf439c51a981de469e0e780d0a34b03bc0e880d0a3471b1c23e84a085670b8415991a1843e0a8a8cfc63b0c6e32328cec6310c6a18b4643487590ea21828cdc6370bb63bbc38d518d80d646328ccc5630a4a43ae25890eaa32f1bec38c51958d6e464e3ac8868a323218c40284caa1a70ecc237841321a60fe28c7c66d0ce610fa8c6c06f0a0d46163839184a31714e4214518980b204e28c3c61904e5461629585810a05460e2d6849ea30322e41b688b0a2ff40e43b8517d9fae025282cc04720b145ee04782eb01a145e678991778ce6199a8bac419098e14823c3c419098e01d43c38118a2e7042c7744f9380c63e4a8b8c05d006545be2e487130dd545b61668219054e0a5a8b5c4770bea0fea8b4cfa505f544e62419138a2cf0754175838aa2cb1674415882d100a219426884cb081a1b3438c51638a4a0fb215ec2bd22c303940534f6b86f6) (ReplayFast.packedGroup 6 0x17fa4b7c2dd0bc6263c92a89950c6a01a46e082dd0bc6263c94c806d00d236c42fe92531b8517fe268896e8bc7031421482dd0bc617fc92a898a932337042068db69317265403489911b8117fe06480b700de009400b85e3119a135c252925707e1178e06480b72545031694c82dd018a262c20a84131c2617fc06480b700da178c73f9277093e49b422792530dbe19924c5c0c505ba49544ca806913164a844c786351b52375a4c5c0c525320b7403680690c5236a46d985e30bff4a844c745e3a4aa26542ff85fd0e324a3443091571331031694c82dd24aa265406480b700da01a44b785130bc636cc0628dc7081a0f4c6eb898b1bb21292062c2dd24aa26544b7851300d2178c6ea9299004a005c1f883ed088201b40348db3019202dc252844f1ba603146ecd2530c8237644c740c580da01a46d98dd7018a17e44c745e385ba49544ca896f0a264a64207841512de178c38f4e13882a103c06480b700da3b3c73d8ed11c2612924c8c6350c7618f44c7898b24ae2642707c565216536a616e9255132a10a428f812b1135345606480b7093d178e431880509a110a6034806f0bc636a470c82dd085238542d48e17083234547074e11a0c6128268ac06f0b5a169c68a8e109c2b0b742f184290c5201a40378da9019202dc92a8995094a127c32786491316263c70a850b0832144c707896f08be444a70ad255132a1be438c88690fda107c1e483d312de22862b2862589621382214c06900de36a470c80c9016e386c20e8e170b5249544ca84a50c6a18ec21445e3819202dc450840f082a104c94d85e31c3e385471085a90c49178e450840f0bc64a6c8734e138bfa19244c745e39142103c20985e29c23032405b90d520c640aa4d5c64507e1178e94d8025002e47444d58e1d1c26458c2f18ef29357474494d8025002e16a470885e31de60fb2450c0691b4d10a64c7925713150b76034859905ba369c2cc82dd00de01a46dc9255254e495416e80c9016e01b40348db1114212946e092530852370a450c0c9016e01a416e84a51b7a01b46d89255004a005c20685f91b6e135c1f89257135645944b946f591561c747b2871f0dea2294314863b11414abe2df85eaa55b1b9436f8504a557008400b813925531bcc77944298bfa192421447ef8fde21aa3cac2db0f293b469298ed0a54f1464286851b12fa04ac45552a5834a418a951c64909494a8638892768c4b127c936925c88534a744d540c5876611bc06480c50be625442cb853708521002310c6250dbe188294fc56522254a7679c871ea537009400b86f10dde0fc468950e7819202dc24f926d1de5382e22890629c1300dc7c642dd819202dc03782dd1c163444252849f081e10547048e0d2117117c83142dd85ba422c0bc8de2a117032405b806f211635d4756840f093e49b492e8ea2a11701bc92a80c9018a02dc28c84130a1a1064757897d1d3e127c227845f251a065c8104ebb9d7610742098eb09d773ab420a8eb89bc74954037853509ae1bc426ad26b11990b7692a806b05ba054c28d9259081e135429a84d71c52056c72744d59c5a056c72942dda4aa032405b806f00da01ac03482dd030e22ac28c8ead1c5a39c4729840f082a06e4252849f01b63a8c75c86bd0d8e113c75d8e911d6a11dc2fe83b321ce100216ed255019202dc03782dd0a6a1bc426b84d520e22336466841b081e3ac2466ce9f082a3a9a16ec5292532105420780c9016e127c9368de3019202dc2528415081e01b40348025002e0b741f892570c9e0a3c73a829104921b0418a8ebf0bfa233216ec0c9016e1294036806b00be39ac7538e291c9e494c36380db03723aa4746807308ee0b742fe87651f62003e873800f0801378e01b803b1bc635bc8458df49bc7009400b83f108c637f42f28de2a53349b406480b7093e01bc6b88ef2a52f418c84a8290a52b00dc8bfd17f012d4a4e32783eea4af19043889256a5231bdc39b525f886e1992928c21724a13fde01280170cf219dc1f749518e16497a214cff7085123364a8836f11994a3e1d984289f2b06fc7ca528d8e1a49da945c5590e6141d604b907502314a2616e82cf1b861afc6da52878e061c8a942c03d00ea0f661ec87a90ec54a0e2dc85d6a5030c441d5527f8ab6443a938c06b00d249c293ec3691239178e01280170bc60fc293dc11309a149e638392769bb301bc0348dd90bfa373293bc06f00d612c42824e059c0a01ac03492759b7a05746d552719c0649c46d3806b00d249ce0aa8daaa4e301ac7018e0580d236ba701ce0502b605847014e059c0a055c7114147828e0992937c15b1ca949b606480b7094a19e424f526b816e0324934c4a5093e499e2b49062a4ab1c1c92a526590521cea931c7070e4549863848722a0af19e482b525f80de01b434b8624a4bb117c39848a1a4ae228292dc55d0e614966037806b00d238ac6dc815b1ca144b633f8253225a0cda92ac723019202dc92a525780de01b42df8622a4ab194c2525107a422441a929c0c9016e47a2873c2cf21cd4946167886ea49f1b94374822ea49b15740d9524b875e102c1fc5249842e491e16e8260a48b3cac204524389161022920c5c70cd948fe35185c70c3948f622c923b876e10fa91cc0f9031d48de3878742a46b0b4c06c8fb08a8f151c774523389760f1437552318a92))) (q (q (ReplayFast.packedGroup 6 0x338402f813f1b5e12bc779402580d21bd40368ce1019202dc012845f09a64a5c252413f807e020c07b81b9115a035c3b8876d0f961d34421825d027d134e0128441001e01a437a8ce109a6369401f806b1b5603dc4198daf037222b47f68770906716cc6e94025801e044406480b7004a005c24f91d107d9134e6ea80c9016e118c24f84d30e611bd62ff80c9016e01bc20a86f501aa036c41988cd1d7637f472b84630b66127a419c6f501b6037406a85ff081e20cc7468df11c0a3932419c6f501b603542ff840f0826032405b86c70942129441984631bc63a8a419cde10b6637ea37ac00f007201cc2ff8415019202dc03787610fe220cc4668ebb0dea16cc24f8441089e3adc23783b3085520ce41986f51332032405b8e1d0b66127c84584a48deb1d847cf8763001e00e42ff8413022201b4035806900be05fc44086f51ca638b47388e1b10b206e407b8eb508de0ecc44d4e138372377e07b81409137384c3a546f580d2003c088806b02fe26643b1876f0bfe00e420980c9016e3754863849f113611042318ddf1c3e15ac92a8f390de9377e71188ad1bbd387e00787611f3e03dc70f8e551c57071c0a04e1f801e03dc8144e1384ba210a419c7611f3e17fc2078413001e01ac7518e2901ee20cc2d9884b1c9d20ce2ff840f00da39ac3b08833019202dc0378069094a494c35886c723f23a3423b85fd05a61a2a2ffc0c9016e01bc70985ff1ae2387c71588cd0b6649a2715ce1f1c26003c035806f1c56055c2ff8039019202dc2d9849f0882118c6fb8e2781aa45fa710c76f012d387e709806f1ae217fc75d8e1d9ba649aa70dc025002e38662278eff1c2f449c1f64e05933203240d38f7e9bd30abc04a46258ace18926e9c5ad2319365620d8d828bff01bc2ff8e508f2b07143ca4d5189860462690c1b901b638122ffc5ff037201ac03781bd1c6a348400781111aa23c3c2d38dd303653546035806f1a42439a2ffce13001e032405b8e17093e49b46a885ff1de604446c6c72d036517fe06480b7094a49b424f816100de01ac02f846308aa11943988d211b06363420d80891b261b1c35e8d631b2a11cc2ff4d51819202dc252849f1c2601bc007806d1aa238646f4846308ca39e4831841b1cf93866035806f00da389c07b80c9016e127c2208039115a1dc43e5884a9c2f384c007816101b600e470b90390f49385e2cc8e13001e058406d81ea9c2701bc0348db8915b035c04b4895807e0462437c7890f3d134e01280170abe22b2062c03f01ae41d2007c0c910de02dc252800f09a60314037806d00d601a402f8ce11b4e36e46d88dab1b6e11d44c881c7075e494c36391f91b6a17f420087eb112a36940d49062912b020c16780d90f0521be44a800f10de01a42d98dae912b22542cc800f09a621bc062806f00d206f46708db91b6e11d44c883af0b5e031c7098e171b49384e3bb80c9016e01a402f808301ae010c3c192890942110404b40c780d201bc6dc84750192031c3f587d7080215d42f985fd0e66384c6e14e178e62374e06480b708ce374c2504e1580de01b438886229c271af43574895801e01b40348db0801f003c437806f112a384c2d78d710e61384e00784d300de23346b8926a9c0b056c8378072912b134c06480b700de23343618673094113561578098895f16cc936400f89a621bc035840f001e12bc7028e28895f103c269806f1ade1352007c415081e031423a84d310de032405b806f00da01a402f8e13038e233473584af094a494c36391f91d1a17f406e800f0bfd12be23a852d038e142c2cc852b0a4a22ac44a871f10c6201426684af095605042b987d70f2d384e0358e289c0b056c6f1c5b31c9d376e3c187d70ae5180634286008eb71d6c38f4dd98dca1b7c28444d3933237644378025002e134c22f83ec9ba31b8c2844dc59b5236e420c8e9e9b53104c2058db6914b1d6c264486f818a15ac8c645ff81ba0b3c4218f930ec2000c03945e38822105c6e244d989b23b1420e8ec889b3106420d8ed88853103c20a84131d9d031621480c50bc622942ff840f082613646d48dd91d45136626c85a71d99086e10d886e9b5326646c245ff8bc601bc2ff8eac9317115421f45ff818a10a42f188a5131616b4037806b00d2106475d8e9f030e17fc6e8849507c636a26ecc7311bab032405b84611fee12824cac4610e61262e06480b700de3b5c6c88419083a3b1c76d89951315263e43a8f348bff009400b85fe89b3009400b84d9115b15841f648a5885203142f1898f00de01b403580690b5a36e46d88dbd030e3814208858123ca22b445586f71e6a144c43088951dc64a8439b85fd1149374605b80c90942005c01292928f870abc3e14dcb9ba2102c6e54dd3802e44cc6e7c67b0e61372638187269b671a843a14da9a54249e432a4999804a005c37886ef07e1263e03780691baa373c2058dc9131e2656012801708be13641f6498f80d201bc6e78dd5081637242088ddb19da032405b898ba0c61cc423084a08bc7031403485e30b5236fa4b7c021002e1bcc37881388bc703142f1840f00de16a475745e3818a16a42f145ff87e20fb433e92aa8bc716bc2928ea5004a005c1f8902f07d90b76377867d1de5031621482dd24aa265494c80c50a16178c4c786350df21c64431880512de103c6f1850b0a52) (ReplayFast.packedGroup 6 0x1c44375525181be4942977c67725dd4c561b78a48a3bf477c41e4825904a1fa2989cb0106de2942986c50d07a61322984c36d26192bf69848afca6230dc4561530f87aa448a55bc371156d4c361b88a86a6170dbc52a530986de2932983d30706da0dc4544530794ae0dbc58353058dae1b6430e44d189a220f2981c36f15ed3f262dc86f91f9144162f885eb07ce4412980c31507494bfe3898356a5fb14bc39452fb86e22a0297cc36f14894bde1b78a4ea0031c540a58502862f0c5c80047098e123d6a973c7030e811eae37c92e6846b1eac11a52f586da0dc453e52f387da17ba978c62d2449134640584d0a353448c8d452ef878a0edc976c64f0bd14bae2df86410bd54ba604982c8a5cf18b438d52e587aa23324afc00f12bd4b8e02188729cf739ec28352e18e1a1baa96fc47b09494b763828626a5b71c4431352d981223b7c26d84dd076e048c01952d78c6e18ec58a52d5a5aa31ec28f8a2aa5ab146428e8a10894f167c2538718a5a74b4c88650fd8aca0f9487e52d386da0da45d752d1801e25a24a2c00f12894b3e10490e6a4af0da492b52cd805e007c09c52cb86ce2b9a964c50f21f21c7a963c36715d948b6574836715f948ae915836924594b161b68bb586d22ed25fbc36917ed4b0e287871910c643e441b86cf0bb208c490252c1897600ca95fc1131fa54af618682c8a57707d406852b9831606c295bc6cb0e3143e62b4886310d6201441890f8a56b202c41e52b38e16189a8f1d1e310f54ac629684fea55718c491252a78c7a1c62950c5bf25414a8e34286311dc91b4e36984caa543191430e46b78c6e1ada94dc8630e354a66431871ea527213c35a51878612461a946c6fd0d0a1cda944c4ab23fd49e625e86ea9e8712ac8748f43099149de1e9926ba246218a934c56d131d497602e83f0a4af0db45df525397fa3b6c5fd5247861e0b2291ac059059148b61b68bb2a4572b941b38af8a4471694253871ea40f21d438e520586120b228fcc6450bd5478e4328f34a3b31bdc1988ef08e731a1439c51af839603428d4c8632425468e286850f1911467e1b68c22a33b0f4c8cd518f849217aa8c6c8630e31461e12482c8a2fb003c4ac51658e061d128b1c30b0591455e37b86fb15b9239600788e4a22b14342878b16a21b2bd41b38ae0a1cf158c9164f6b8dfe3daa867c0d7219d43260ed90c8a17719cc88a505b8496416a3dfc1bd0f7d40ee07e903a90e7036443946038c56180a466c62d119937a606f8de88bff035c2ff46018dfa180283cc083246941d61e892049ff3036c7fc4775859a1dd2002c0d90009225607688668f27022c3c944d981f2225226ac04109a910a621484d8a0df156c903504b8de2488a81cc62d233d40be07991a2a0530b948d44e838a5a3a0a7fbc4730859217601b885c9b9f075c6e748ad807e22b279cc56123b13c9e38691e29db718ac4134ed985e2461a76bc0e72095212606a88489da319c4886454783ae151a174c1291ec1089617482249d9f19242044ecd891a0bb40684ec786da0da448c4ec5900219d475dc36906e222d2464c6750ce2232245ec37111793ade318871a9d6b194494348d386e2234a400ceb50cea22bc473866f1202200433888f907a2022404184490ffa20e431c82ad0bb539ee9018f90900320043378900900339ec4008eb591d61a0475a4e7b9cf623e433f8eb5915e39f61b588dc9cf718e44734801a1e2200442b86b89cf30e0491b4e558e1a1d0a728c5c10ce217aa727d18f0ccd1eb63d680729c9b1ba41ab43fd875e0ff271ac2a7053538a624681dd0e7e165a70fc36906ce271a601c6370c62300a70ec55f09b9332e31c86330c7a332a70dc62b0c7218dc6474e0b991246746424dd5806e37522a3c10d0a8d1e4e03480e11e4d05163c981449c0b05d47ba4df18966153a6f1c5cb0065378630592429bab03548be80729ba70e4485d838a9b9f12142a485969b6f19cc2e684350cc936ae2b18dce9b5307641c94999843a09ca301c5b9104e1a14301499180a201fa466c6f90b7248ac38d48a58bfa491a44dc569036508de3b887ab046d22062b284e090b312ac264475f9056169237ac75f0e6d17fe01f907a89a71b6c36b8508804b06e401244af81ae41e212ec46520c504fe6c48730818f0b4c421405f8e3e12ac452402581be3e4a007c00f00d2009402f80c702ae05646de40c780be17fc03580691b56104c716405f801e0444012927100d217fc03580c71b563474207805f1c51031e007802502ae031c0348ce1001e044401292710bfe26442d9926a818f01a4012800f02ae04449388ce100bf032405b84af0b66497424f402580d201ac37a8dab00da36c42ff800f022200946d489911b6e36f41d7813f0f2e3cb43f5825d02fe36bc44081b900be16642d480c71b7d017e034806b1b5606e42ff899100da36c406480b700de017c252925325121b1c8fc8db508ee037c059425d8bfe01a46db83af1b5236f44c8806d1b6201bc2d9925323f211dc8d7413f80d21bd42ff80251b5236f406480b709a616cc24f85ff00d2009437a89911b5236f426985b3019202dc2528ce104ba3694705813e84bb119412e44d380d21bd4007806b1b5603dc6d781b9028109760648f7e827f17fc03486f51b7611bc220800f004a36dc1d78da91b7a01ac6d5806d1b62)) (q (ReplayFast.packedGroup 6 0x516e3478666a4f31c4493c5459811a00ca979d43125e54ce605a80bf2671511e0489446a8af04a40ff81b2a8ab0de41bb8a58a7bf064c9ef5221897248825cdcb9b2405514e17082e70ccd4bae2e0867725d61a3c1598666a8a30b84151538981724e22a27c373071d230e33b8641118551361b38a76a897074c0828150a89307547745447876e00caa22c47b087d5076a0e8bc90a262f92a0ec50f28394bce9798ed0a8870dc41b48a6ca8830dac1b48a56a5e719dc2e09415003a00c4979543f86220b22a1ec50f13d550ee1bd8bc4a8730f0c21f4f158b823c525c6cb8d0a3250a25d3c73b1ea62e9aa1bc48908112eb66098375175950d62858506a8673ba40d654318b8219dc768866b043e5052a17c323244150b621e8ed09b9b10346e6542b8322153aa14cb7f1706143c5c45407a80e1b22392c6f70e4a3d625e0c36b06de2f02a12cefb281e50929a7c713280a1baa5b6cb6d269d509e171861ea84b048419c542386ee2d82a10c0f703723e4aa0fc3b5281d507628c8bc482130d5c08486eaa83702ec05c8390a8331c5493c54178bd61b9c19b54158cd61a541515413824200caa08ca910a1e2a32a07c325064e00ca900c3e1240150161949404a02b015c80a540d95322af42868ab2a81713c427486eaa81312e48c74f159e2a199aa03c481093d50161958032a80711fc24f53eba7d6282c28e8c62a7d7145c2878a0e9dcf1bdc77346f58dee1bd2900c13524014e2e9f59336a69f2efc1bd8b78a62b4c549a7938b195d50065e08369160d4806900833b064a00ca9ffc13506794ff638a84bd06561baa9fcc5671dbe00cc09184dc83eb06cc0d881f51dd1478e2b591e2a7ef4fe49abd3f726ad4fee5f7836916694d460a58350a23b04a419e4c41a4061c5437483529737447429a4b9397362e4a61bd351184630dc2868c40a6a34d44289850f18354fe664a8cbf0a1a331a9fbc5130a1e320a5d3c6fd174d4fd674d8e91073a394a9f9c37513f14fc65d9837b16e52db61bc837716d94fbe2b1905e8203040408186eaa7db02f40668212a57707fc95d53eb83a206b29f4c1af02f206c29f3c56921a1463e2ae854c9e2b170433a918f0b8219d4335848704920b0c35f8f14a7cb15b49bc53e3813606ba9f0c20701a2026c87353df8982153a9a9c71b1e6a4d4a78ac5eb0586191478a53dd959a0dec56f53db84920b1a8f1d1e325214f667e187a0a7af19d49eac5630e614f4e2858f5ca7a327349e7c51f16154f369e685130a2e26da9e6ca8d0a3e26ea9ddc02727754f2e388861ea147141485184fe97571bdc37d8baaa79318dc54b48bb801e0dc445d53c7855e37529e2c0bb01720e4a9e1c26706ad4ebe9d78b58a7830a44829828a99ab18bc66a539197521c629a1d34327214efe9d48336a77b12ec91983c6a76f0f549db53bb803204e499d53b9841244028f9c80523e54ede1e98c5ca76b0f541e98c52a767125c24780d0a7474e8c5564307860e0eaa9d8c20122014ebe31c8b169bc71c4437585c91bc54eb63418740a40f1bdc90353ab8a16444a9d4c23b049600ca9d3c7151ecd4e9625d916ea7470dc459653a18d2e48a484286c8a73f1fc43b6539d87aa0f4c62d539b8a16202c42c532d87aa0f4c62a40a38146226a57ed32d15f94e660c581aca20f14348834839907220b255bcab7167145468a8873aa72f18a48f5539584620cea9a1c36d26854e469c88b02a72718a4391539186e22a12949c63924224a4a991cf45091a459297dc13503654be61b88a9295eb4be457a52f7a5f60db497b52fba5f62bfa57ad32315e94be61b692f8a6070db498152b587aa216495a85daa71f140c28284890b2d4e3602981389dcf3b9c38e538b8a3631aa9c4c0cd093d4e1e28a8b0ea70b1a0c2b592e6a7070bb472a53818e161d0a9bfc4bb25c14df625d86eaa6f73e243f15379879e14349bbcf4f10b1215e4188856a6eb038c9b9c05703614dc63718722a6df1944391536da662464c955536b8ad616729b4c113239117b62df85eca6cf0c7c1a253658cee4baa9b1c6770be14d8622287ff10113db637d8f6d10b14d7e1e7885881c706b40d880e3014d4d7600e803107d9252e255894aa6b3193c12785f0a62b4d649a7530b8a1e144c28b8a0ea6134c249854af9a5ea4c5457c535b86e22a629acc5110a2a32029abccb10a3231b29aaccb10a3a28a25cdcb9b0a1a2e229a8d35118614d4e37c8b56a22b445458b8b470a1a2cca88ad353222a14645855353961e144c59553518a32305a5c6cb8d0a262e0a9a7ca31269b28542868a269127003c4494ba98dee1bec37c8ba8a69714644e453498a3e2c3a7a5c56702563d2c8db81b0a68f121424392e6a6074c0c523534586de28fa9a1ca5306de2c0a9a0c1cf03594cfe31e8b12a67b02d405f82131fb14cee046808b03614ce610981aea66f06b40d880e304253e2e08c8f8b03d5476e37791daa5db19dc9764ac786e22b1a99ac63d0e3d20a64148736a6671c4c13785bf0c8a187a998c6850c621ad2997c7571e694cb61b8836d14fd15060c58540a657192c8f553298a5e3c8e3258f22a64f0544284530ba6162c12992c07f05254c8e1b88a78a6430dc454150b38a1642ca98fcfd10e393bbe7778718a63b156425984db224e0edc7f0531b8b8a08f42f553198cee16fc32085e8a62f) (q (ReplayFast.packedGroup 6 0x32ee65b8cbb0c7231aaab6c1132ad155ae37786ed146e28ec31c8a14aad31bb437989d90a2a2c5aab3c6d70db607440e68502995732ac28e8a22945b143c28b8a2c945f143c28b8a2e97d32fa41b48b2eaacb08040c441818dae1b6c0a4850303a20602ab1c1110e5a4ceaab0c6d70db601ac037850481cb1cb495d80d101ca06caaafc69b2915557639686ef142231ecaadc2030b69556633a85c70ccd555e2b294e6aa6b19bc34895350d9142fe37890beaaab0c4ca345553870243baaa8d1232319553e350861ca0c300748304fa981ba3ea2aa6c36913dd552e3508e78aa93092433f85eaaa8f15941f184daa833506401955458702486c73c83a7074a469624691a4aa871a8497355418e1a16543a251a9879e18ec8d4553f8e161a8430f553d897250e2733c2d905aa0b34733553b80c2037416680b2aa730e741688faaaa6f1c540a58504a5171bc49455535a5ce42147a255338ada4a427c5c0f703723e2a070c04b01c14f9e02a9132a39347442af85251e9b016c26d45a1a3923d342d04fef8b8e4f9a3a9c7af0f621d4c3e38feeaa63159c2704f3d8c561a1437e8f3ca12f1a3c86b50118e5a06b274cce990bf239a25bcc0ed009e425a5bbcb7920222dda1ecc03d0762110c1ec80d500ed54be3278e50aa5b09bc145552ba9061d12a94c3d10bad1ca63298728aa4f03c42da5525829654928c9d1930d7154962da81db00d60eac18188db200908de02082af046e1352a91c03b00e907be0f787c98f4e1f2293ad27502ce056c71655218de24512a8fc037012954762378842aa3746d41515519890a48eaa4fc1b902b6527aa8bc3bb07dd54568da8f3e87f70ecc23783faaa2700dc03a551181720334250550580365412a87c02f003619cc33883eeaa1b294ca85c36914e554263ce87a2aa0f1784a7a5505805e0fba3bbc7df0eed540e33a93ee9e0b076c7825337a66e07340d65501809a04e2345c8250d1553fe23c859ca9b319dca6c54ad8ce252b28fcc5bf23f10d1e0318065068d53f67ba8288a9f710dc87147378aae15ec2a746878d0e15bc39b52f38af211ec2a64aa785ea1ae2552c14b030d2a8ea798aa7154a53cc5538a8b0c764bcc55154f985e22662806c05d201a0962a7bc36914cd53d602e8258a9e718a49315371849a4dc419b411da81e00cc08e8338954b2a9431e8a8aa9e317242028622908b04d47b0473b908a1ceaa77c55d20bd53b6242843ea9d71ba43718502937b53ac4de850f13752af65598abd0a222702a75c51d0a2e2aaa8b7c6f322dd207e2b9818f0f3a207aa74c6850c62473aa73c67320bd53961e894e38d6a479c2eb54e185ea0a42a6fc26f0e2653762e3861e8d2711ec34986649f8312647e054db86fe0e8aa6cc3150c9e1b22a6bc24d2159535621e854ca9a71d6435a54d19dba0a2aa67c2010745533618883a8a9970174a2354c98b165022a63c837100a176c19884cea98b3e0ca61c47d09fd53061d880490ea13e6e0e78f9a89f313e427991b48ef301843bc54bf8c223c2aa5ec03901f2036c0c7947300e952ee0e38ddea97311d492554b788de0ecc1fc54b581f206dc0c750a78832110c85354b3854608b433254b18b3606f47fc478780721e1aa57c0ed0b52500aa56c5c10ccd52ae34886c8a95301b4034801700460c5414482910c9e0962a53c2490511529634886669be315646f854a39ce20d0474d526f9c5e49bc6df487788ee085c43b54a1884a19924b6c56712d9527e06d81e91f7e01d27e8c3a105213d9628c8fd11ec94c7e287931ea4fb2394007927ca93b12e42c58508a327464c38d549b80da01ac37386df06ad46468c88718a8b719ec18886c88c071bf43014de9807e37a2709c1551c251c9e3838726a7cf19bca2d53df814a4f9a888c67d22211e4e0ee879289ab036426a506f8ce641ba81fc0d7207d380e2ab8e029fdb15749ef48a582b23fb243bc5fd10ee22927cac0851f2952660278f56a92f05bca25430f861e0c0406847278a561c9aa4ac70b0d5a1d0aa49c0f30755524634186b4a91f016c1f6548d864e0ce2a45c0f11f8d522611885da9c3b0844a4149878a62387234ec69d130d521e217854ca90b520c3a18745074e0e948d2c2e72349520e1c2838301a13c9e2af8f2690eb21d49094f538ada3d4a923c09b248d4ce602b805b03553ed67488e5f1bf63ed47384dd7811a022c99c4dcd811602442354553811a02442a94dc78852371c6e68dd6a903053428294370a0551f6a3e92f2a8ff11c429c928ea8335014a0c5021811a024405f902123d94d6633b83e726b151f62b491daa5e719dc32792f3049217042f540e181c2029aa37c55d28dd51ee2f885eb0b860fb2a3cc67728ef1bbc9ea52f38dde19dc85f92f28b8b171411e8267045d51d629692aca8e71e743b152f38c9e4bcaa38c20921a927761bb89dca5e719dc2e0912f25e551be8c785530b12075c068546d88f6127aa35c7130c4551a610283aaa8cf03b41484b93a22a0db461b4b8d971a2e4a900c3e924014cf62b3933b02564cf2a32c1cb1dd146260d981af01fe4622627c05b02712eb65d68c4ea11f02ec847546389760f1a9bec71526f951865958859166d509612b9424a8b306cc0d7812128b145be191916ea8bf147464b545d8d2a199a939c3671481380e2bb913e9b4f380c6d792731b4d) (ReplayFast.packedGroup 6 0x1af46c548ab8dda331434184930dda22ac39686d90e5608242da8fe70936160c8bd8666940b1bb451886ef146e32ec36c872b1476531c42786b50d0619941b68a0528e23bc622a80e708f61282662c36d140932eeab486f3144f144c28b89c89447005437686f10de6288c4e693cf1665288e51180150dda1bc465d8a270a32282a65dc6ed14461bc428d851d18d5288e285956114461bc400a86ed195e287c28f93ea9447005407281110de232ec6628a230de20dc44dd8ef128e20db44fe4ef18de2282c3778a210136029450c83eb07a236248768649080e1282662c01501ca04440ac816523b21cb40d88fad067e3bc265dc0152ac603942858f81198a142cab18f810dde1bb4378945d1442289c5058a290b723cd44318cbb106e2894a9484951431517619f81651f5a47667ba8ce09f5b35e46708cfb050e0a1413f8d5d1a7a1ecc6a64cc5802a044439686ed0de23314513815902ca33847ba81b11de3512c68e4cc5802a039428586ef0de23bc428f8c65198a31b2778c6f10df21bbc3958a21141628a42dc8f3506e2218c65d89bb1de220dc512830d046254a416480a514313e0639690a91fd238f417995672915349e10485b4998b03942dc91d8997721847718869107e1b5c36d8601251a0fdc3d6c56b09fd07ee7c385d680cb42a47f48e3d07060e14a454015802a32ec072850b022201940fd90350e5a083ca92818283f7142c0888189041e082c6bc86ed0dde331432a4065802a32ec072850b02221b5c36d8d7900ca062478c84fe80cb019414383aa80cb142c36b86db02e2141200ac7ad00f6005450986f10dde0fc41db83ad19761bb40328655050a09fc14385f31a7a35346ae8d711ae6085c167846f04c23eb4200406581ca35e200ac0e51af21bb465d87ad00fa51743778655050a09fc1438d3d008a17cc2858d6f081635c46a68d5d080e40d42508065042e0b3c0fd844104c21ebc7c0876f09aa33ec22a8d73219602241d8801501ee03e468e81951a4d51766b786f10de65172aadc21729870b3c130545d898e51729adc76f11594be60de85fe8f5b338465d935b02a60394a6186ef0dda1bc46bc8d6f0caa0fac3d68d71082601e43b0844f25f11eb62f98a130c16184402b805d1af6353467d8d3d249203543d654c399c21bc437984c708325176585836d182d4d6e37786f1007200fc0238ce519ae4c4623183ea8947166425152f98fc252dc6b95011838a377a65dd0110a161cb465d955a83f71cb40fd85830b69468e36c872b28b932ee808857702221cb42d685830a1632ec0c1519f8e5a07ec0ee85b4a1db35bc2058d70a15f164c85750118de21bb43798ffda7622e4a65dc195035908ce37986ed0de24454377940d046631fe65b91a3198107fe28981fe830331ec8d18c6481cb03940c086f30dda1bc488a869b86d25072182c6d90e56023c048866a83ff146465440e581ca07fc20b8cb483ff07fc0c080e50a165584314872d0dde1bc43958cb5098e31944ad862d18ce0c142da85830d3643b2182c49b09261cac0fd8c7e83ff060437881ff27d606040ff956301ca18a428581110dde1bc465d84c7141631940b181650c5a319c18290d51eea3362182c4932ac21cacab3955f060a081a65dc0e5196b1bbc378849510ff0fac6b741ff8dde1bc4289956e8303039428595610c521bbc37686f10e56558c0ff8411083a105c0c093150926126c24a83eb1b06339403f8f75003e42d443f956718ff557c18280d090ff044486a418190fe0602563c0510f710606ab1850b0222060403d8d71142b35bc509c6ef0de21ee20c0d5610e5606046728ce708fa3c34068869b8d360c1618286c890ff1bbc378807d19ca12641f5481d89f6060a0ffd56302221bb437886f318d62c5c2638113142a07fc40e82032202467a0ffc72d03fe3ff240ec50b0dae1b6c40e847f2985207637686f10a165584395881d19760c14a0186c905da47f45e8836b2819207628595610dae1bb4378872b0db613fc281900102922e2406883050d921a7434d82f327ee3c346be837b17a1039628595610c52044437786d70dda1b6c509881d2ac621fc2638ac71922322470d8c7f01ca32d42b584ff198b101c25240e58a161cb437786ed0de202ec05c80bd00fa07fc0729565036630dc04d809d281a0fac17b8d60996b142cab086ef0dae1bc436d8cb509fe140c6c38405080e05241f880d100f60174136828e996b142cab086d90dae32d465d8407091a187265dd2bb01a2075c8084cb58db209b435293ca98ff1bb43798b170e5a080c2da90d50afe039c250845508c64f7c9ad4ac7903a21fc509850b02221cb437786ed0de614345638b4f1982080c2da90d50afe039c250845508c64f7c9884ac782221cb437686f30c722d6466282030b6a43542bf80e70942115423193df158d21fe37786ed0de232ea40ec6ef0de22074ab6863b0c7a32d240eca1302a6142c08886ef0de61314289850f103a31ec588955d040615fc86a80e70942115423193df25f12076ab0862902221cb436c8637207231fc4b382031c7a16d486a9011192615ac2bf85830aee039c0c580d118ea14f4136881d279621fc341929094271bbcab595710a26145c5098637142155c637786f12ada55be28f863b144155b637786f118ca18dc634556b8dde1bb4378956b2ada))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c1ce81bb03dd182615d90148b5716ac28446058c121812632c679241530e685780d0943f4c549f5930b0a3e146450f4bef8a2e14746544a87950e0d9c53a4bad8cf60c347fd4adf933a0dac1b78ade96eb2e8c623837518112db65b68b7506f62ee25b6c37906ee2da2531cb6d14b6298c1bd8a8896db5154530837514ed278e4a793f3140d26664cc8292929f253c4f14abd9ca636bc0af8e2293bf2db45d649dd9dc22e8a4dec0db1f7926be1b38a68935326f455e49a7829e1c5428149a18aba50aa4cec36d06e20da453149939c3e27941b689c4931b351c4c4c0151a1526161d7916a92f701741f948f181aa23c24bbc0570dde1bc489a4915922a0b1a4b8c1d5021d259e2d9853492cb015c50949558d1e53724a9d439087e5174375494f93ba277a232c0e708ca500a4a3d4b30cd1250e263840b141524e62ea8c64926b0de4a114925972a2fbc1ba8c38921f307c1b38bcc920744bc1f5445788ae150ca8c48cb847a394245fc03107e122de337905e8b43372484c86912a6a4b9c2d4925482ef05dca3e85a0842712c498b4177921e232c31d8925117e0dc445b890f119618ec2d082130c52240c4a388e9126a474c880831504de05dc14848b7924a0d9c1b788b6926304d449c4925aaf21682465c92511f6232c1b6894e9197249447d85a123ae0dc4465492592621684492836b1195235606080b5051e3a6414845a18b42250c9ed89af11a9250e9ed890f0c7a250c1b5891e9287243c31e88be9273159c99d491b82524cea481c90f25fa258431a899c917300640148259122a46f2458c091011e41ca2d0c5a1121e18ec31e89a08b43243c4b3863712c1084e10988b1121e47d449c42138426022c04681ab117222c42d0891b120646ec1b588d4923722e42d08213121e022c0138019011a18a431e8631123604e48df91bb12864abc1b588d09287093445c491b826a23a246fc67d11bd22e645888b92aba084c045808d237e238c1b59240917322c42d09524916347644588213123622e44928367116d246e109910106de023c7f7891a9173249445c49359ec2474a45cd10111712496045808f0cf63dba48dc90f129e18b44a948e38116023c7b748a7914e145c4bb48a39146145c4b848df8aca0f8c6e648b184263f622d0c213065e3f62109c90f0c52168410988b111be238c4b38635135216fcaa4837111a9238e10988df121e268431d896691bf168410988b1121e18a431b863d0c6225844b285bf2a920dc445f48b1921e240c31e88e8915319fc8c342c1915222c2109c5a1017e02d4160821323ae238c458c8b106d6237a471c0bf016a0b0410991d711530da41b888b6858322a42d082c128f22454471808b011e421a48ac019005247aa160d4790b42006401482c1237a0962160c8a90b42022c04782c111c746041b8836f11c522a618a80190b4251e401491d704b202d431493248b43245405f80b50b42084c2b1933b026a249408888a912360dacabc88b8924b24542d080bf016a084c2b1933b022204d4454892506ce243c4a7863712a9249648a80bf016a16841098563267604d48dd8111115255cc48dc9150b4202fc05a82130ac64cec088813506ce22a6487891b124a223c49488a912863f4c37c89351fd20dbc34b88b723765572454c925111e450449445a1a3a60c8c4c6866f23a642b49cb83a507023d8410481352ac604444d3891503be243c4c28637115226244c985a112f526368e98f61034a443a4c2c8a3130a26342d08970aac7535c8e95397874209d41ac52fd921e18ec3168964935f0dac49c49a7921e26bc31b89a6a483243c46a86371195460e06080bf072a558a48ac55d1229243e4879182a03b022c047901ca3d70c3412c502181864082487c90f003200ac0148027272e491274cc2450635255e06080bf0715243e48795672305243e8f592fd018202fc014862904e6474c1c58957127a246c49a92871286243c74c4957a5fa474c1b394f312ad47ae31491eb23054716048808f2481470637186e70c39460e97e893d238a460c8e051c5a38a24f297ed2fd120e0da449e5579861a46f6045808f237955de1009571075555d68408668921f0ddc1bc890ea5fb18a497e8fd90c5255d405f80b50e4e084aabac0c1017e498439195630e060e529edc67f0116023c9ed557386d622e2ab8c309116555be06080bf11660e2aab6c0b5003201faab5c0c1017e0e42ab4d1c11279559e3149260918b030c0608091011e2312ab2c46f0801558e87788b2aabb24c449c8639123d553e2d48f16aa4b23ec481863911d1539638585c72a9d441633e9104a8bb00c4017832ca79f19f42f4534d848a447294dc67b20bd3bce3408ef28af310bc2bc854c86030c049d951218cfe44828ecc08f012241da7fdc24505853f5e31c94e49f5b162c8244f8189da05fa424cfd7109133160749052997710c43324a238dde1bb413786549423189c32a48aba3ae22ca0a1c0f70285131641b85da81cb1f84406401581ca044437780151446131c2628cbb022622ac2898a11144604440728015098e131465d81131156144c66295630a16558437893eb1f02285a662ca230222039400a84c7098a32ec08988ab0dee531c94d48ab8dda1bc49a688aa946301e4502cffb296d22ae3768cbb0a1628c450288ab0dde1bc424a83eb1b12) (ReplayFast.packedGroup 6 0x4cf24a8c9510fa54a3e237928ea18b03cc86255258ac25492a9fc68124fd51e638894788b4f05ec43344658b4e119256fc2a515bd386e0798e1a9023073440845798aae15e2a83c5c72a7d088e1119506aa270354a894f9b85ca3e6aa78c71129e1568e0ac94baa94b19bca52543f8cf650fa87ac55921e94276338909ca15f1c3485750978cde425a8e4c4b1239152660e98194a6e319449b8546f80d25262452c0f71149505625c946e974f3d8c5d34109865604229d0c66f28290fd629883f492a325449d0538387064e0a96cc56725b1437e06e90dea077006c81d542f8de650ba1dfc3b5077e1382ad0c47d262d26664cc8290a47348e443784d89eaf01647ab559f81ae07aaa8fc2a92a3d567610f8f3ea28311ec8a0496d80a2402c231901504920fbc1f583b912d91f0e06c87c28f7f07548bd415d82ba1efaacdcf131c0641928b4c0d922d202524c2c40d130939363708e4ca72b4e542ed555187aa143caa852b78a321674415882d106e219495b9216a4470e7c911526ba4d61c7aa69c8090d06534aaccc67b217d4a8e1bd92a2ab2f1c0c7ad52658ada4992acac63b241e4a628add15b2215564e298896ca32b465438d53998956471c29e8111273156460a99328888f1094223558f84de0d42693c5631a4d3dde3428f76ab1b2a9c1d5535f8a264d7aac5c4811cb91c9e3298726a353144c8d45527aa4e128245fc05d117e0962704c08300c2035470450c5890243123a9c217055e03640208752ab13561c06885912a55561e2c7909eab0b51bc21d80d12b0716344d0557f8d42435c33686750449041e083832caafb193caa455678cd6199417686aea8eb1a1493a539d8aca136a994c4d72acd4c5e2d98fa6a4c316fc98b51a586d229128b8c50501fa428a89ac05b09ae3cdc09c50518ca249827fdce4b1c4a056c6d84e159cc60d847344c9b8512303e1778272955b46943a24a7586d229d24dbc20b292521463388ffa9083210442889b70b32143ca06485b8642216a4dbc511237226da4ddc4b92211214654688418a1618a42cc850d0a361464a0689bb2652194478d8aaf155a2ad42dc86850d6a49d4428840b108218023bbc04307ae1ddc04b496fa26a187a4b5c6390c6e325235dd39d18d20f4464d4023804655f4a49905080df2d641b48c0e80471cfcabf81af20a206cc011806f0c520dcc341958680df55fc376932b2b09008e011872724a9008e39f81dd00de008c7e2406f80de01acabf896b2b0651d470a9584804701bc03680230e7e07741798549072a0eaca4d946b20da0c4435d941492d755fc4b795850e7e0dcc2b5800f00de01ac968896b240e142c8b8505185e607748285587801e4b441c7896aab0b44ec8365583aac214b44b75581837207aaabfc55d0ac638a2abec73f03ba0bcc841808d072206bc8e5855d1f8955ee0b19058a97b0584a5e469da906550434e55798e161614355c6ab0e8146961d383a5234a1d0aa0fc06f283d55ce239800caacf016c96683f0a20b0bbc846480f805a00c49ae910507e120363488e788a4311d420040ad8a42203440787e10f4a0fe405880ad03d5039623a859b07f2039429055638e161d12826d04d0e8955761ba837b1849551e20c94b11f7e3dba3c3c0f90f0d462e238918aaa6b4374a5b541b80c20b3c7c652c184ce4e9a7b3c1032581382e135837d26a133562bf847d0a0d333e33a905e999719ec9454c4398860db45a44bf78e2209bc7b3935102961ba436e86e70a061414a0d848903ba1014068934f05ca01ec5fb82889993382c6658ccf0c7618d46644ccf99963354667457d8afa268292fc67324bd549636b8f1c99ab17446658cd49ddf4bf431d8eeeaa3300c415182ed1b6d545e0bd889498cb19ec632521d906e1f3490e85d8a57b19ec12392bca9c71a443a1507d8d2a41f2440c3d50bad0f961f28880a9bb42b402c8f60a91304c419d54798b92101430e4bf780b2013c0c244cb8d9a132a59fcbf7167d3f3e12290ac9cb71a041644df3864642b47e783a49bdf0e048544de5978e32ae1b38c18945b28b465542a79cb637cc6f282a71bdd51560eb8ee886ab1b843748354a8570c441d254238cf61a0425052758c5616e4a7142d58cde3b44a8b866484370b5410d4abda4ea2af29f9c4b12a8d4fae2949112a23f0c9c090911ea7b719fc2f7539787925222992c6d70e614c561b58ae8a6170da460052fd8c76176a920c4372141469e0198edf07ba54c289ac6e70dbe0d4a740c67f049247e272ec2f3234d278e06f9134929f253c4f1837906f6279272dce5b1d020aac72e4e5b855e0aa472d4e1b85ce1b0418d4e0b9c1640e470d8c90a417015ca2351f58d5e121c33551eb8ce6435a8c3c459236d46061528224a2e34ab470a5141889e128289ac2d31f61421e7e583a2a0e7034c03b4ffb8b8217ba3a7c0f10d7a12043a74fef876a37827f5c67505913f1e20a916a9f7b06f48d64fa381e63e8a30dcf2d0ece01e212fc34104bd185630a861b0dd53e8e1738fc69edf036c0b38074902305cc7d1477d85b20a5a17ec01f00fd051e169814684cb52e42ba88110fcd051e35982fc801b0ec4215400b838a018c1a0800b1f621df43d8801104c9002e005800d028d3a660dd82d11085394e7f591709c4705d4805421b810e086a423c2a7108d36be33c86c883df)) (q (ReplayFast.packedGroup 6 0x220419087011f0d2af678d850b10b2202441d95ff179a0dac54a468d8d1a29e61b5836714f11a36532836f175d17ee00794850626571a1b0c13f157a486455e83fb07d60d8481643fb8b8e1a8433643619992195468a88250e6612ac1ea8e891336391c7658427244a0d841b18ec10e7e19b476a85b70b9a0b640fd94371d9217ec34683faa44b2f445e686f92aa216045e44f45abc63fa255ec6750cd61b64398497d9da62f1232dc9a3179504fe4be813f0dda3d1432d8730827f25f455e813f24332f0c8bec36b151504fe4be8abd027d40b65e38e4d86d62a3a09fc13f1b671c2c6d9413f87d6332432a8d15027e20965e2836b151904fe1ea813f0cb63952346c8250d193456afd8bca957b19d4adb86551992345455e8bc29a2b19d4adb865519920fac68a86751c9a2af45e24ed386ce305a726c6751a570f5409f4d158caa33245e58abd8e6234ac1ad8d8093470d9c60e497d85d625f439586750e1a546a4cdced31d9614e4723497da0be0fac39886d90cca1cfc3508cc90caa36646958da11b1214e463893b518c125ce322912e92d331ac9db8c88825b04b429a4963801e579ca6a803292bf003c816495d801e15ec8e695e3122125662128444923b093472849118af61d02472c00f277d22ee2ad903c91270f5460b48578b9a53b2410c66f29551e66386913f289648623afc8570d6912b61c0894c868315ec2da41699de62992064c58b0a0502de350922680db51940d9406b87ba4e72034c00f0262504a010d2a70c7a1d5a00bc5c70cea19b411292dc801f003c8f29255001f247405b800f0de2159c00b82090e62008409a894506820cf2010c91d11ca1d7c036401780da247418a80c92b91003e036891d062a0324ae4882111264b4448e8209104201ac0348021002e49c455e81110272142c726800f24b245f448886fb1dc23f4c431886b12ba20143cc857702d212b2432c3af07ad20ce129867f282d2086410927c905b083c1d3475f861222ea036c91d00da20b47db875f0a6920b648e820107562472036c06d123a032405b8fb7094a3454ab08ef3295101b6036891d10660eaa036c06d0ebf49b48608d1480db257ca4d862900d224740368289049a032405b882d134625f425289690a1a440490781df0ebd20b6a4d806900da0a24126895f0c52247406480b7094a440432481df10ca20b42d248658a32143c4ac482d905a21944158805244a1c644b1899b12e61b3498656079e220eaaa4dc06d00d20a42726d49b1c99528e10083aaa85f15ac69353ad8b3a1ad49ccc56b275949beb03833a92eb04d44ba86e92a6147ee09a89750dd21372726c06d00d63934a17413d827a07244364e2f8ada4e620f9c679221d07b60f980a903d905a609e8e2f037a05a2256c599123a01ac03484ad041249ba256c4750959208648e806b00d20804a514573846247ea266c557227512b68e3857310421f9483f83f9095a1332b04c537031d581e37484e09cb7029472d5605815201d2a51c12902fd38b6a518e2c928b04d4a9886e9067124764a2800f06ce24728cac6fb2329580e33d910eac03497c3729108abff16e431585d6a7c708149f1537380b64dca783c0a50ad214dc2b5853d03163c1aafec279142157ee1b58a92abf3199433582ed2a3557de06795ee8d3b1a74a418e549b5f36bc24f51af811a46baafac36914d157ceaec940cabe3120ca9e52af87e20fb433e92aeabdf1d041ca4c0b86d2302a2a2c545090a50e2956c7150a0a4ab43749418abdb157c27155eb9dbe1382a0cd37d28313ebe03384771f5d0f6e263804707b5579e26095e6abd3080c2b181acabcf12fc019516f878645baaf2c5c12b66559aaf1c7452b1616d2265c805099557861e884449ba702e405d857b1ba61d1aaefc655052551cea5a94732b993e3633a85cf053e199a234c5a909390d0623481b284bf055c7044145838a0d040a2825e9d9b023c7664ca381ba018416984771f19326662c8c9907a6328aaeec0b9019a1292aedd36b221156d6ada8f24abb3144c2878a9087e701441f955d78696303aaeac4b90a05574e66486551d715746397866a997f32fc2888cc6a49b49340d555cf835606cc2ae9448ab9b00e406d816100e549369269498ab97021c1668fb0ab9303cc25248419556210455855c7874a387670e83aaab8b1ba425a84b7275225d2ae1c3d509a22202ae0c6e30dce187a9edc24927b556fe31785b92a5108be14f822ea3d710dc8f553878b9e08ba28dd5bf0a364e1c59555bf9392274428689cc8a37146c2888b0aab7b10242844fa589aa3e947d955bb926a2f4aadcc50f238d25463248950ab6f1a8486b453f884a14fa71ec487087d269e38685810e8a38f40e7904c8b07160c4d3410f829a043aadad437255956ce35290d6ab633c4ca1c8504a00f017480355af810a14e42388ddaab5b08e412380328f93037c17c87c903e10e460608390ab5702242398024ab5312c48a153afa5ae4ebaa2fc51728bd2dd62e086512a910b5e16d82d71cc52db65b68b74ab4f1a447d64e4f8d42393a82bc6e30e812cf61b48b3c825f1bc482b411f823e04bc019559f836e567aabfc5c72afd562e078958aa97b06dca5e5547807a551a12fc2db04bd3f8e0dc8fe284271bc410949bd837226f2a9dc0872a7556962ab92f28d2719bc349533d9262) (q (ReplayFast.packedGroup 6 0x1fe600b84270ffa0dac1b487f9151e1d2458647f986d20dac00b84ab0fae23a452280a51de61b5c3fc92c9161d1fe600787f88ffb2f440078bc70956247c3eb8ae106e229940528ef325921b5c5e487f98412439c05c80cd0b0e54aa3ebc67325511eb61b5836915262c443a4c6f31de5109e00b84270e911eae34080a5058d109e53c8681084d1d2600b8701975e109c340865d86de29922fdc3670a7915d65c38637171114f661086371845109e95492d2802f109cacb80168a770baca5989532a2913e684d88572949109e00b842718a62f0c628853b182a13e462e8c590df2315c2dc84ab0d2219bc4068b7d0642216c431853d0ad642c421286650db24f549d88c551df2282229ec691209114ee1b38bc2884f005c2138691215e3fa47d3910088971a447f44427884e3b4c00b844b09f319243fc444b8896005c34884f91846307c37c862d2aa23fa460d44f986ce109a225c9a3084f005c5e58bc5178e2f441ea8427178a1a444068d151eda2d82213cbc507aa2f1c5e286911a2a2164969880b0de621ac9788ee1179a2d8438585c7212e0c8c4a986ea87f7003c5568385290a0c3ca3443c5801e55121b1c62906bf0914184833d05260d7679883aa827f52449134017827e0d7c29d835f002e1eb435d4017802e04fc1ae949906c60f541e28c7518e657fc41e880b1e36142c26484a9230a12721e2c36307aa005c09f835d0e0652640c584ab1e36142c42c8803102a14f42b592e722ca1a9ca24802f021a56f21b1c35f089607ea1afc017027e0d7432e8bc286bb1c0c37695430b8e151c0eb91730dd504fe00b813f0d42171c38587410e8607742a3944922e600bc37594ed0e56199209fccc9027e314c62e8bc318b6314462b8c59095616e41e28362827f04fc4cd8017027e1954664949903160fac399835d07aa38cc27c842707f631cc647835f11021b2caa8856318f913e61ea8c75191a0d7c9414427a9320f5471983d51b120fec1b587310cea2a521fdc3d503161cccaff883b10d20d7c3d58c7686bf20f44058835102a12ac87488590a7a133c21381c72b461e5c3eb85750b3212721aec13f06be07ee41287fc827f2f2c76a8bc4802f04fc36d835d12a607ecaa186a12b6e36cc1fd80170cea13e479f41fb86ba07ec5e1853b8e0214ea0fdc35d0cba1d243d6813f0dca0d744a987490e5e19ac04786650d4e197437084a908960f540fd8c8d1b92142c264880910764e4c94141fb8bf61974655865d06ce07ec3158c1e8e930d7432e86bb06ba04fc254874907aa38746678abd1e3631cc28591df2bfd38763a4835d18ea333c55e4749827e0d7432e86db1c3919765e5865d17890d7609f86e50dc20d7435087492afe189c27980b68e931b9437094391e26151406780cd25661d2413795ee9c3b0dac8818a929a574c3c94c4d159fd250723fcd4e52a0e3c4cabf435d827e12a4664835d18ba2f0c62d8c5118ae31642dc83c50db60dac8818a8a86bb1954664813f0ff20d744cdc35f0d750d761af835c92a71b84a1c8545213d0d7609f8cc90caa1fe436d84a907d60d723fed1031a290d7632a8cc906d61ff439886751a2a2a541ea835d1c8d1ff61b38c1d18464b9460f47f987d62f2c5e28bc717a22f341ea86f9244a55444cd8bc928721a9c7f4470186d60d9c1b48a8b182a1c0458447ad86d60d9c1b48a8d182e2c2c380c309048a0cf40d283aa83f72af432e836709560f54396872f03f63c6c184850b07564ad411890b7240907ee60f92d30b7245247e7831d16de1c040fd465d87aa2f1c5e78bcd2bfe20f440588590a163c6a2fdc00f0e065554a42444b8e5e0dac1b38369152630745888245240a06a474343c58df20da4584856318aa143c955919110c6044442d8f6116f904fe1af813e86bb16e4941883506ba0d6c36a8ec10df21c041c08b8886bf158c24e413f827e0d7c3768703268e10fc1e286eb063a4cac225853b9786333c8be444b9a56112c5e38ccf1c99112e212844b0a760f5478d850b26c2216229dcccf2bf5112e2558bcb179e2f341ea862b0b7257fc0fd883d0e02202c5b093d310b10d7e1af8bc306c70dac545867506d21cc43798b0886bf04fc789809106be1c2c2e386a12566539431495fd04de09f429d8363089631bc6388c6118ee38745c0444b889634aa29dc00f0b8e3c4c35092b329ca09f4137870b012202dc33394ed090a1cac017874312a64414a41833d075617ec4db8f1f2145112e2e386a12566539413e826f0e1657f43148091084a197411283631d123b241ea853b25d2112a29dc4ab0ffa1fe4403881510b214ec28587ac9d132f2c5e88b611792387637d955086c7003c38592272af21d0c70e910486bf04fc78983eb199219541b18bc718e2318463b8c73276a1be4723955106be31bc74486631fd10d8e1b18d2b978a1aee1b58f870cea2a321b1cd2b0caa33241f584ab1d962f3c6488c8d190e1aec37c85b91c8e3a241b181fa9d9734ac32a8cc907d63b2c1ea8e471d120d7c1ea8bcd244a57fc41e870d273613fa765cd150cea3b2a695c65d1a562f147c3c369221e2c2a695c65519920fac6958eca9dab0f545e888cd17993b2e5e58ec98e622096379836186d22c4209fc13f06c2333c90c8ccf205a0fec68a8825157b0f5455e8bcf06d62a5a6e4cc8d0b7237247ae8629170e) (ReplayFast.packedGroup 6 0x19647d648258ace449c26e84e3096e12d41f7882500ae01b2474c8e9123d40a6a2495411dd123a61b488e8a037005c7c3c5670de2440a7a5c5850b0e0e0c62e41e385a6078c764c1e51ef9299681b917081df005c80d933d01de4b4a412d37307dd1ab64128a6481df03bc80d80170ace04d43468245269a1ab419d436386c62f42356d38b03ae162c8b943bfa63a43d2077c0ef25a503ae14780eb051507d6147828b00a203aa077c017026a3d8400b8f87002e406c81480ef026a159c2709147064a0c9c1df81350ace44741258ed31d923d2c87a80b9014e07d21dfc017203640a49a680ef826a159c3788f8709c21c343a3904f0a120efc7f7924321861864a0f805700ba01449b981b3051a122c07786ad2005413ea259336a053005c42290288ff31fe45e84f4b826a3b2468a8f4b21ea3ba2814c0170ace04d4814904ea0fb29145e8505b840e034407390d4a05b07540e7951108ce46fa814c1d52681406e7938016a00b544482645478ace564c0958531040616d42a381ac8d3b42bc34e4e8386263a0a007c00f2bd53b360078ecca007003c8d74ff5801e4ab27e0c00f29093e8e00795e29f43003ca0c4f57801e3d5a7c3c00f2b893e0e00795ac823f003c08f4f6d801e56127b3c00f2b151efe00787be9e8b003c8ad4efd801e562218bc00f062d203e007880e9df7003c7b34de3801e378a5fbc00f17ed0c6600783189df3003c83e469d801e1a7276fc00f1f413b56007920a9ca7003c7294ed3801e532a765c00f1f4539760078e5c9d93003c8d34c39801e30e2180c00f06013b06007934e9d13003c87d4e83801e400a726c00f2a55391e007955e861f003c1874e33801e520a70ec00f2915372600794c4823b003c08e4db3801e4aea695c00f282934560079446999f003ca2c4cab801e5092648c00f27f13236007940e98fb003c9004c75801e4eca639c00f2809317600793e0860f003c1834c5b801e4ea262cc00f25b1315e007921498a7003c7fa4c51801e45ea611c00f20510fd600783f4840f003c1034c1f801e3e0a53cc00f20b524de00790829103003c8424803801e40123a4c00f1df51aee0078efc81a3003c0684033801e00ca2aac00f1dbd153e2b0800f0e0616042958f4483f717349bf40658af6442200bc00f03f6019400b84b90e1a162c2aa90af134254ac10283068a7b1a4480d87410dc21b7c387854f22ce5292217d0f3122107ee00b855d00ca4b4c0b4c6f32275019600b858b00ca005c973855d2992196482f406582d201940fd880286c70d9c61141fb80ca05a400b81fb06d60da454b953f162907ee03281fb02d2005c29e83630b16003c2ad842f143e1c342aa8ba52a560274a2b8369222910be90d842e8af308c43d6442f86d60da43a4842f0df62974a9f8ace885f0dac1b485790c6e1c6462888570d0210ba2bcca912a7e2c3a217c0a50ab6218c87c883709521b3c2a685d9085e08c4ae482c88a7b003c00b80650af647341b18497091e1c34a954363802e01940b48a792a7e4b4a032c169002e01942ae86ba80cb127429e81fb02d2005c2bc850b00ca316c648893719220dac1b48aad152e0d8c58a45798aae15ec4404065802e155c29e81fb02d20dac1b4806515321c0458b4065801e155c8e680650c6e15ec90d895d0af22df24aec6371a5514f60b4853d1da522064ae95270dc2569229ec1fb02d222041b38c15184630dc29e86cd1835220600b81690aae29e496987018cea443a0fdc01702d215740fd45798df61c64434875904125632032c50b00c905a60b495970af11976367888082d315e45e28bcb002e2f3c0b4865d1786156c3808ae110b60dc4532485b8d02417a380cbc50cba31445e1465d8e064e4c32e8bc90e02142c7a3470187aa448c415884f0b3a4e1435a465d923e155c42d41698af21bb45d781690af2005c24e87030aae14ac4ae4579802e15e432e867924fe2b841b889a314c9197600b8bcb0af219745e88bc51786314c2bd85572452486c74187988cbb2f4432e8701178519765e2865d0e1e307c629cbc9283a1b343168bcd0d2e3eb2366c3d52aa21b2c36691df0bad307e34889108cbb2f141ea8b610df623345e6870b0d2e48a468a89110ad63da45e4457997a22f2c00b87f90cba307c2bc8c2116c115e62ad8bc5123e1bec6288ae106e229943408731014a15e49618bc88af3003c36b86db0af615e424b952a98a31bcc45d4c1f8cba2f443fc8bc5002e2f0c60f8c218b16486a60fcbd117963a245b0857b0df62ab42858d26955b4c3c8c6465da5a62ebc00b8aad2a7e1972556cbc5002e2f0c556836f1f9e299255ec5171a552ab65e583d517a21fe4744857b119a02dc5e64a95a762287a213d41d17a1005e00b8427152a2ab433c92a910ad2ab653286792552209254ac0171346109a522c369162d282621290969347003c779830d237a47f436c86d70d22538c349829d1f821d022a0c0a527be06c4212854093370db458849538dda3bca42dc00f0a56019242bc36b2349109e00b8815084d20961b88ae0902b15a4a7347fd86d22c520b4c36f02d1109e00b84270e922f123d6c3091cb51d261b58369151a1d245854427802e109c3d6880317a11eb63fc87ad06d60da431b8a970e924eba3fccbcb0c6e2f3a213c427002e1ff43fc880386d60da454c8749162d)))) (q (q (ReplayFast.packedGroup 6 0x5c5c58b61096e0dcc1b58a5d299a077c10094291eb221ac41886f717062dfc98f91290ad62e042bac55d0a0344fc25c8501281112de00b8b8b28522e0c903856b0ada2e042ae913f097250249d88500884f0a549dc818a852b062c8428295096e109c2ba83670d1a4b4c61b8c1b1ed615ac2b68c190aba44fc25c9409269a14022bac5750315109e0c5801706ea12dc2ba84271792481c2b5856d178e157425c913f28121404346934d25a5140629a944b0a0e140420291388aeb4b4c2b18168896f005c5e9836718490d960528569035d0a565b7836716c1062e14a818b17a20dac1b48a99162e04d47434345861253f4902418b83161ab47c38294865b2094052901a846b3fb4196418b852a159c2ba86fb026a0d1425b85d306d6062c28591fb2232209480d8231079202948cd8a96831704d40c58e87152d062e1bd8321126204d4197863724263b9443a886310c21a242b588370faa3b8c2fd86a3096637c487a953103160edc1e483650bb64e5410c8297191a1ef401a82348d473a1c54745fb826a3d4c8cc8e871521174e14a8575068a12dc09a86fb179e1fe4351850b242617ec4318bc7106e12cca9883c90ba51a8e09a856723f644641188fa28bf7484c435883123323dcc5e444b7926204d42b38bcb06d62a4c25b83c9222646642858c7b1dc23dac431856b0ada1fec63889e112b243d21a2c295126204d42b385750df6005c5e98c8b19260dac54d84b707920d148cd4575852a2d841b583690ace297456781352756244c2b38135096e0f2400b8b8b170a15d49098863106e174e2ed834584620cf214ac29520fa0a5400b92d30d5a0d141b48b1916162c4458a8acf0dee4ebc1bd85fb155a4a8c77285d316122c4c34191eb161917ee28590b12229174e25586f7155a21d48c88b090ada04440529471161d0d1614a86ad25a6005c5e58bc516c22b845e987f90dfe0c7c79a886310c20d145e385d30a161a8ca0e45d3955a448c5e183c90fa10d1640b84ab0daa531c2e983c907aa48744168bc2852b0d1414a85fb17a11a8e2bb8d268bf70dac54c855d0e010a5614a86290ff217ec1b5835f27922a4a14ac345002e21ec1b3836b052a142c4ad89350d460dec8588a1f269a57cc5464935986e25ac49a495b8a1630942b993f6852b0dac2ae897d2426218c3ea896116fa256c5bf8c69151a0c841bd92a31dca21d414a8c6696fb1bdc556836b0aba2786379910f117619d45454961a426218c3ea855d12c2321c5c28a9306420dec9518ee510ea321414ac6830ad655647c68fed052a258c1b280a102624ae24bec0171916324c6368a9b12ba54fc62f487b8de62f2c5e2887b0a2e50744f3896b840604a48658ef121a921ee5b086fb155a22ec5e147d1814a41ba352c561245d0d16352834519921fe44b58b7d06f61f4443d8c6b18ee12ac1b58a9913c23a1c8f9887890f70dec190836b0dfe18a438e8ee710c21a0c77187cf1bca0d0c31b825b152e57048a447d18a1615cc50f82010252447472281888ae708248e585728d47142c5c68913041215ce7a28d26868b1a9400b86a3192a31ac6448b8917a231dc37f837b06d60c842558a9913c221e443d8837100a205c4be87d1068a04ec87d8f07276e176c2b984ce93c33d4c6908c8092fb31ac2558c89100a205c89191c7079225a4416c1110a811a8e352801712fa218c4308ee31bca31841b986a313c220b428b943b18d920b61b990f906f6507441689e693c32dfc5c68517105a2782351c8170d46420c1bd836b06b631b463c8a9b21d2448c987842507924f7c62f4c61802e25f443087cf0d4a318486186fb21e60c841a2813b21f615ac4c78c6d0a2e43e287dc50b1a4e287ca759146a1f3142c50b93f702522e1a879c50b283a42c45e950c38a162e2c5c690b1a85e263a630c6a5002e25f44308ee31bca218c3518c61210515062b4854098c30dac8588c61151e448c18482451cb64ed2858d0b118da2a347a983091f6e318a858c805261e471c0888e870fae2a2a841cbc5261e1f5c5e146a3902e20145bf8b6117021a8c891836b0956471c2b483c914ba04442a04de5802e322c5e58b8518e20dec1b58f53152631ec690c6750ac6443a352c5fb0d492df62ba8b8492d7005c645896b19251a965be86a4970f158c10181ad2932060a5bec68d269a24d24bec71b1e6a1bec5c5493592fa24d428b8362926b420c4fd46a58d1a25f4743811106c61c7c4318805238e3792351cb7f170e25745be465b8d461a9406845fb8ff217ec32d437586ea24d45b74baf8076348249ac3752aba2eba42bc6a3247e120c86b4375ab760dd449a8b8a89f31a4433784f929c50c1e07883068d5b215c356509f86d62a62842d5990d19420e1b389e68a77159c0b444f98a7613e27e0c9b71f813e8e1e4919a89c33e8c3a044b789c249bc25b84b504a208fc019505785fe0c2c068504f8b26034280dc567224e137425b806c923f257c33640ef870255bc7194017802e1aac07748e98b0e1d12355c5670de240f215ec70d0b261aaa036c06d036103be07780170ace1bc4398901b209e048c09a813309620af448f870d11d240a44af81af25c208140fb90570e8a1d0c2c986a901a1415e71985930d4e415a15ec1330ace1bc439881a3057a0eaa827c5670de21cc425895312a1e4dd4814891fa992) (ReplayFast.packedGroup 6 0x19d478a4aab9556503252dccab178116ee1b88a5a879b0f342dd85d695575044aec8519155527f61b78367136527ee4fe85170a2627ea4fec9fd0a3e305a4d7cbb306de26ba2f6c6450bd90a5638b920f052931f64988c7c813f1a0404f91629fa71c443738fd31919317e1e983d114311a8e9809101039e0c543248c5f072a1a5c79390af0d4528a6289851f1451320e1e983d117a931e66418a7a924b24949f8837906ce2d923e1c0830f85164e2c98c789fcf4e5c4a24fd3880a189a7e0c3230e2609bc1ab86f3029a4e9462d4fa38496016c19e4f8b824a316c19e4f73880a321a1f2c325024a0f94646411d991a04727b4cb3106d22faa577c36b06e22bba7afce550b2638ca7a9cf451e9b29241b58ae49e8b0dc4afa4a8395064c84989454187921502783d1c7225206344a5411d823a00b44724c798e1a3f024bac0930899095e09a89752a62095c63c4ee78aee322a772c2bb22c12e665cc850f172137c656a850f15a5379618491e09bc711fc24095ee9a4307643a24cad8b2a412264cd2c716012eee1b4836d1775325629c947294bb028495e469d86da2cba183d0af0d3a02e41834493892629725f7cabf0b1641321a6cbef0699324e1b58bb6991f51048aa4c6798ce0dac1b48a3e80d32f04125823b00d1322e55f84b91fda4c9a644c02f0976428a643c6e9064e428a5e0c337067a04c4646406980d2323419c4a89978251345444b5f8d3221e218cc0bb017202f41028395063129665af836f06ce29625afcb5f06d6296a642c99d15be49cc5214bb394fa0dac5d94c8386d62ec263dcbad048a0c34a684b89879e3262576cb8915d90efe2b583be98f3090c2aa4c77849a4472638cf7107c20c940924a6186e229825decbbd06ce0dbc5394bbd950a0dac5de4c6f897a1d22634c8591675319e565837114b1318618494a298bf02ec13693c0905b3d7c1b7882c983f4bdc1088c0b8e2e18ec0c54a6f8e2e0a5234cc36906e229ba310c699080e1882601d133237d2df61ef93ce945b52b483b86a7087d289602a80590365261e6d981b28d3f28b43188a24870f0e1c34f923692270f8c9e7421192262df410894d7130e300c318933e93cf0da44f34913981618f43188211130e244a605cc0b0c6a2df41b48bce98172df4605898704212abe1b88aae98330dc45584c0396a618d458a4bcb86123eda576ca5106d62bb25c4c371170b0da45384b83970628be529836b15dd28965178cad0a3a28925c1c3712a152e0638a86ef02ee18a42e086711ca242745b7954926362dfc76983b92bf1261e37786290b7e09bca7893fd0ce2261a5bfc24f047a00ca4c3c1770c5247e498d824f0065047e2aa811e8da71c7443188050f9a1b4c199420f841e47841d388810b69047e08f898696fb51f41084b6f8dde17049fe4b618e2a5202588d45b1ece50aa567c5c32b692b0624c849101a123a6387838911d12a66589891386d22f32412c91310492a0e1b6931294bb2a0c1b58bba905b0dac5dc434d9456143c5104211869a08441b6836715d63f3c1b78a6e842308445dc836915fe3f3c416449386ce0dbc538436186da2d5a1a6ca5d0c7618b4487821186c205dc1a68a9906fa0dfc880821109252a5600d80a6869b0d8454c837f06fa18a418a8a9502ee0eac60f80f115824f041a5834d159e12c42844acf8e2e14d42834ac1a7620d8255fc4b92b052a669808360952f07dc1d34a9582ee11f418380d0952702e405e859695030e1c068413786de29b2092c137024929e624d80d08927124c06847f9a3921fe226ecf4d09b929761b08629149f09bc3898954884f1bdc21349e1a39214943fcc3ef2b511f560ee80d086c31c5c664871506c218ec38b81770c5209bca7887d50ff20da49d7497da436123473c496b92d60db41b38aee92df0da45fe496b977a0da458144e18b0213824b0cb1106d22f2a4adc71719910496092803292b30da460449358e260b94173896e8fa30db45a5436186c21f446028fcf06d62b023e8c3610fa22d321b0c3610c6205dc7b08fcf215a29e449a8abf06d6300a49ac62904de53c21b0c63d0e2e0d843fc491386da0d9c575487b8246003a43ccaeb06d6293a412c825177120b61b58a80904b0da457f47d586463d843ea80fd06ad1f5662d90ac8fa30da460247bd8976378a39dc21129251c9637b90b106e63f3417a91928e031a0ca27453b82aa3e2a0c5c18b052a32245c48bd1002e32543808c81148a1c9429d8c6a8e4b0c841bd872518ee1574b01909e8e4b1bfc7a9856d095621e439d88170b724a245048c8e8e03062c9dc8363852a0d8a351d11b0cf23e9a2fdc68f2235174e29295a8852b062c25b82948a03159c87544b78ace1bc489d44278ada3da214ac42703160a5454a818b052a109c25b85d30bf64ec41bd8ee70d060c84392813b1ed615ac29a85010e5e15742b48f250a0e3c4c33245019ed60dec7ac88610df60c84392856b1dc61a8c28087011ea60dac1b48a8f2c062c32380cc63141e31bc0aa8fd28d473dac2b58f5910d620c437d85010b4a31bc6318a0f257e05a458745fb83160a5421384b70ba61bec3518fe706e64ec45e48f5910c23b8c9038f530bf51a8e5e48bc51eb221ac41881df04024c7c89485fb8ad615d45e345d38df6005c9fb8c830e3a21ac41890f7220112de21382950316)) (q (ReplayFast.packedGroup 6 0xbc25d80d11ee205442bf84031ba1094e1218fb722160b942b9852d2332472c034873b005e12ec06881510afe100c2848c751dbe1b7c1f594628487090c1f2835f04ae094c88f867f106644b48dd86bb223a0cf419b8bc1248e0ed437190f30c86417c0d28f5e87cb580c18892812856475c0d391d503ee0bac183839486bf474c121934d048601a4122914906120d7c018802f09764ffc371866c84870f94a3e824289131934931424387ca4dc445983e514b600c435d8257048608041f78489049a326a244c3e504ae22cc100853503ee48bc10283031ee2034437194eb0912321a121c3ab07ca445c45983e514b600c4a2885c3003e00bc12143ef805e1c4487c42438ce2481ca569453066a090c2f191f487cb22cc1f783e5060e0e941d582050f2239746d783e523e218a41f783e5075608040fb922f074a0dcc45983070de6062c65483390dd21b8c2d18535271e157483145a386721b8c374820103ee48bc0ef88b3060e251428086150d46142c284856b0b4620d443a8cd31eca333243ac87515860dac6034835998221d466145a39fce20d441e883b1dc620c443485a3174e4e446634ca987561bcc95243e587ca0ce409a83ef1952498c1d590231e3211f477d4ca987ca0ce4098812107de22cc3de87071dc91ef637986550f7a01a21f2c3ef29460c9c37186e907ca32a4931915d21e532a61f283270dc61ba41f788b300d232a4772d12b07560e940fb8205234910ce00f86e70dc61ba4a3185091b9e165c2ae843301c532a687984050ca919b6905828921e6184432a43e5928a0f9424e43ef862a22cc33683ef19520ce40988121228e1bcc03482830f7a498c50f90c2995322cc33683ef1dc9327e65483cf193d3b9619a83270dc60c0c189828304961c8c924820102fe052492680d11dca2e942b4943287df159c09a894506723e8c1f283ef076e0c0c18983271dca34ac036466d862a19b27fac3d107a62a72336d1af0cd9325e1e883d3192d19b619b86e311664ffc88e833d02424924189830326560c94a2886e70dd23d7c0fb8f9101a21424242848d0cd93d7e1d390450a1241b40ee8f5f1fe9492637186e9235e43ca91fcf910b551fe629285d3076a1fe27facff5075504762e686e5023a257c29a8b60a34f0c8c880864904de3f428aec47d234d090e3798242a1730a4c3088288824b10140924fd19fa20d4a7fad15d074d3e2e8218508824b04941098327064a3e2a77dcf911e3e141a30acfa3283d087638a8357043a3fd477d90b90c2a42d2917cf91291a0542506ca0d142e15b45074dcb8ac642526e3c47f094131be863849c92e31b2424c849105e640c44b880d08bc71bcc970937f18dd10a66e384290bc6372a913c5c72449090e12185bf244b49e43de8032a3bf44e49218ed0956748ecab349c1a79a2acc28a89c0998b33148ef521f83063dd290cd49300fd0f96498813507c93a5633e92a89d1b159c7464261a49209841678e94a42b18341444b11878e19643134a3b96224a0251bca3b0c7228da0afce7102be38926e2cdc51d453ace33a92048bf348542fb85f91d65485673685f51ced482e9958c9aa40f214468a9076923f12842408edf0186247a900d1f50ccd47ee17682a2a3e7199c334809112bd477e798833ca393016c1f84b11a3ae2c42747c45128d93a3622f83ea855739646f382ab1cc536d67478e8d081e36d28dec2851d71214e42984a0a35f11f4ae450c1807200dc6ee4ead981e0e9264dcc9b0749372e2148dca87cb0f741f24753842e1d4ca6145cb88c243022e4c6e7078d049637385c90b96049419c4ea39d5a3a8a8d3d5c920460eaa3c8c0cf0f213ab66de840f1d59469678b84a50e9e57da8cdd2932732441a268c4d12bfd464631585b92b854616744904b98e6412a8bec70f122130c600b8b18985330a41ea8c3096cf0bc43a14b6596ca2d9c5b486cd16c51b3e5698ad50d9a2b421a0c5570681032625c870d0191133e41b88050bae1b3c267517b8a1e169232ec65d298d3e5e35a85a50b3a1ae4a7f82d3037a3e5a8b9c513155945c625591150a83471c42c81110a810b1e047808b058d2fbe3868bee94ff144c58a49158cf6023c04589150589224e1e88892826f29fc1b38136a2cb0ac48c94bb5976a2bea8b1c67f22c31bbc92d515b9d124f6a649c12b1925455605a80c1063544fe5bf91f89927080c2b181b30142457cac98531243e446253fcc9314fd0f961f28338a237273428789d0a21f4d2c4e850fb8a3e29ba7f3cfe727fd43e620290f38a6a428a842c13302463a22566cb2b155a2c7a553caa71cb516ee84285bb159943ae1698ec898f331e41b3836f14cd430e29a95d2a16342bc122867b061a0b243798ef327aa026c24f504f8a6a35d22cac595209d429e2078dc0a13f0da45d84edd861a19ec76e508586da4d12841c2e304e526d64e38371136941f6327936284af093412b4edd85860b2476e94fc9b93033c6e44f1581aa3c521f2c6e907c92b3e2df8ace926b0b8c49a44e18e1a1382366c50f0d99406e31d92b698fb0354a8f480f8052203a12bcc7d1262095a5bec5c316f91d4e16787529edb0374a0d4dc98186372278ac043214d207e0e1881e9d3312e47b6480f803a203a3c3c1650f0d0b6e06f8e9884cb11d4132400b85b6002a0f7c0df03dd32ae04494c09767) (q (ReplayFast.packedGroup 6 0x158c39885530dea04d44a289310672543c1e045538ac615ec8e68fed00d200c400f8962825307cc2a9812906eb07cc2b4866106e903262c5870d0192348482645539162159c09a93ff128a24c419c8fa30aa522c68e180cb00d210f4a6448758d221c34ad3887491231a4443ac4f90e811bd65de882d135e1bd42b18c7912ba142c4d34129825204dc41689af0d9a31e237ac6731dd907960f285a48adf53fc2b786f4906b21ac41890fe8f7b216454f46bb8abe450c26e90368d3f1c7434f871a8c970c9c1e0843f2ba1178e2be80d08b9344e482a8664881347441f542698b8e09a411743c3a18e16a4229854c878310e402b806c86f70f0454343638c9e51ea10ecac3195218d45c441ff8b8e56cc8d0866a838307041bd8379176107065b1837716e105a696f846a81c7038c10e806c819707042b18169038247941e1833902420cdc125823b019607042b181ff00d23cac046808b118a06bc37286df081248fa0ffc3c3066e092c19c8121005607cc09a824d04620e3406587bd19920d8c74e8c9b03fd16ae2d98c028787032c37388c500d2007c37186e90382158c1e18553223a07048f280cb0dce2314034801f064a158c37980eb126619522a9c335048a10e6193806d0d76038c10ec0a701723ba2075cc8d01d620d410e43c186d60dbc5df4129977a18dc41640cb8382466437980cb066e0ce411d824b024204a403480c1017e02d40478f39123d04a6015922681971c440e086e9078604a40e087110dd20f0c065832503e60f040348439016a087446a8ed923890f060e087110dd20f0c06588b30aa624741e045538de619cc86343c1880a51e48cc85630de60fac46783c08787158c2a990cb0aee01a41de92b11915032e0e0812901960f0c8e280688787032c0e091e50c8a1b9c3748711080a22ccafe833d1b6e16a4a888f8a8197191437487110382182c306843901963b9c2bb92b08197032c094c1290a5a2e1a065c01f00560c9c37487112332158c37990a30786032c2d4850881970c9c37486f32896296c0a881af01960294a8d85e288730c94374856300d2006404588db0b56333a1e1c3eb0dce1ba4388856316221cc20e0c1c100d207cc3308569018602d424f41c1887217240e0866f0b9a0f0c332914918f60ef48e044398b92192c0e083c3803e00bc0188db70cde0f0c8f9843910e9192e324864a90eb0a8c05d849e8b9307046db849c8867320c1b58ff487831ba42e441c183e6070428083c10ad2198403483b508650f060e0850103e60f040348661011e0304245872f2102425c20446af93fa2242330c91b1bad0f060e0850100620f0424e90970cda192e122934d1db9190e12688508aff182c32a450181220ef403444338ce615a46e693df06eb01a4106c5cd2a32100a0e0c7d7038208341ba8f5b0dc61b7c8a48337047619b21bac20d24c608349b883751ea20faa1bac20d0c9607041ba4429817602f435743758de60dd419b83390476092c0908429118a3294034442992be198432b80c10afd0dd637486e706e9083610691470dce4d340e083250cda12721bac3c7118a01a2106c1f306ea127435e820c87871734336420d8a02287ca3e820d07d621d421443bb85ce0c6a1bac1f303820eec0348375048a4ffc29a43bb811e006401380b5017e030406188db1bae1cbc2ae90811f8a37644584375893a007c01780310a6a25141dd8642838307048a38129269a024403483b7003e121c89993891f4e493421941ff96da277c49283d317523bba0e0c1c10cc62eb424e41c18de6197c048806903fe48cc19c8337049a0edc4a283750e2214d41e186bd03e6386c0488069049a0edc4a280310cc60e3434a8273133205a45bc819f034a07044d489af026e0dac1b7851113c90f0e24386af019610f451e8fc50a0d0dd61db8ca483ff1b8c0ff8c86841b0e341ba41ff83fe1b8c0488069076e25141e1802f090e43cc419932b0d5e032c21e8fc483ff1b8c0488069076e25141e1802f0062197c28481510196196487988332656168a0c0c18103fe31fa03ec07d041a061a654c6350c7632ca652c70727792dde90a829295872b0c5bb8cb69937277c2898924991b0a4c841828e974f19cc85091fb0cc92dde1e783d319492b0e1e883d3193907069fa8e2d16ee0702458c8b11df247ca51ed03b02a128de51e8a3694b707349174a3d8c7a18ec51a48b38dc63dca43ac0ed043920d605d8272906747c429a46bb991a54642f1437586ea3a6a351c409248644e406789468cdb19bc9d086648c8734549d082d48c2b032c05c831a8bc71b9c2018c8c8b470a8c9004589918a3e822bfc5cd23e63cac3574403886a42821afc51714650d7665f8a3c84a710ec2c441c19cfe3a2c71b8e4903823b0a121cba90e350876829807f009a0cf20f9c1f3048642b410e8f60848707cc12182011c8a4472121d1d300d2007c0f98cc524310876140835c83e7090c0f991cb04a507ce1218f6106be087405a80c3220206940f9849e843b0d7c12187151eb6090c38a835f1be6211417485350806090c38a832329ba3d8485686f32202469c11d8fd12bae0872201c2430de60d7c7b092a522010d7e8f7835e87cb19cc900435f8486094e19186f300d217349be42438486442c7db86f327aa372c81682431f6e442c17285730a5a472c034873b04a6) (ReplayFast.packedGroup 6 0x17c034867110a217042e48f37189e225c8b18ab3019a4fb477481ab26720ee2448c71717251d26a3e8e510ce221442e085ef00be22445d9912122c60a745598f3b26a209f47f5827f034e06a43a4489180be51f442885c10ce22242373c6e7112f17bc1354891a6ba3cdc12d85a3019e514cab3828900f6345243ac36715ed212635a8445105b1a0ca50422f84ce08ba3ebd06d0a8a19923e9c6e5210a54c23e4c5190a3e28ca036c567003604cc03647bd952a4b3a3afc2090ac648223a4c14b02fd1aa6322952c8bdf017c2e085ef10a20f848ec83e9209517be35785c110a219c402f871723f217242f7850b143e052ca9b943509720d542a28e291da117be338952f0b82017c8ec83c523f2214437a8ab3019a1abc38b85c90bde3acc05083b9a2620fb476883b91f8a2e6a2f7c85100be47641e2952f0dea1abc1e4806906ea17bc38f46a79e92443a02fc05f01d719c485f405f81d601a41ba871710a20f2435786f52a5e017c5c6871f09260da4353405f97222e6402f8b968cc301a463340eb81d619fc85f885107921abc37d806906ea1c5c354952f0e36218c402866106d25074352c6a70d491c2ea3e849c8d531abc2ae91db0939198688a849284d701a464240eb8ce21bbc135925b217e03aa135d52f10a2170433886f523f209ac85f935c8bdf218c40284930bde0dc433045ef86e21aa2249c863100a17bc24986568deb19c48b046e78cfe51da371c36b15cd1abe377867127a91aa655d8ab9084e2b22353c863100a124c5eb885917a91a965f9885917d5094e55f92470aba094c74c830f05870a74161469786d229aa330c4930f7a2a7232bcc691661192e523836b15c5190e5958b1f161e0f3ca304603a62a2932249c8690eb2218c3fd84928bdf2c6c42c8b1c8b570b4c06f81bd1ef9164634894ac8aa72ca45688ae325462c8a2a1ca7f16611406424909289f30b441ce87c8867b075c06840eb8ce221442e0935d1e6e0cf435480eb0546481a249c4450d6a1094249435f8a1e0d7a249c6831da110e65148c6d0a2e285a1f7c51310b10dee28b8aac86eb18a4728433da95a3b4415180cf24750cee8ec874910a10ce68ec8324866f44e49218668864f120423f8746864b1aa435380d085d320ac42793ac84eb1474a1e424b912e3e5a11dc51713dd04b66508c9d0a22287208ecbfd17ba30143668bea820718a484e40cb8ebe1692064d383234101a608e932b023a032c19186f303e64e94064956900d1032e125811d019207cc08191490dd204b4065956907de01a2065c1f3023a032c373823b0e22160413a412d826a032409642758d4a4012125c0c903e64d341bd412d9d0e04b2122c6a12ab202dc9c0829d048908ee385864924521f4c34b91050c3d04763eb811c826312e49704129813a11aa090c3e70bdd047606481f30de604a406583231ec242b438a811d0262048411d82790b12257c391956882531bcc09490b110e904a624e80c903e6479409480cb1f9e0dea094c5630de6479406481f30aa64f543868fe90cea195cab481290202138409890290b5504a619c833d049604a2139cac312d109ae2d180cf1565096e133826b0b45095e33586650d524682126c273181e2d9a122c587071504b60f9837a82534cec21c410383e6040a092d4491dd2075c3a3410381920dea075c01f003a1aa435382a3087e19aa064c1031f9e0914065867511c603ac35095592b6e0a74064809f086203443508cac8193040c7e78675019603acadb80c90a025392064c1031d0e091419b81f31f9e19d406580eb2b6e171c35088e30e2e04a413e92b31e2604947f480c9025a3f4a094c103048a3f3c33a80eb11c6032c4a895b71de20b22075c1031f9e091488e8edd02063f3c12283371d0e04c488e8325025203aa0fdc591134104a609487170ca904a663b81031f9e190c12281fb066e0c9c37186e90cea238c63885c10b921c5c379812883f73a1c0814129a7aa43ca081c10329ae040c74a8103049a190c065825726ba3cdc0fd8131025107ee321824d04ae4d7433885c123b20cec37181fb0cce3cfc3a141fb8de60cec37186e92bf20edc33186a724b6192a094d2071a2a0a8c3548ed0820704a408186490d1e19bc8e28951149e032a081c103025212541ba410384b60ba40fd8103023b092c11d832303e61bcc38a858906ae0d4c2e6814d2ad6316a081c103108a07ea081c6f304b6092c0fd832304760ba42c4827904ea04a433787170206257c9ea80b5280d040e7b086f3064616242e6866f004e040c863811c805700ac1f88dcc85d304a40fd86f30e1e0e1c348909929c61d041c4825b23422b0484d88910a8644ea12dd0ad03f704a406581f30d221bcc38695a71caa32b43a0838b09f20bac84d8451227504a6094884502520c8c0f986f303f61c4c13792ff06a6171c3758109274a13dc31386a12ad623920fdc49302520c8c0f986f303f60ba438a8661046208ec12585890b9a01a4ab588a711460d4c12d8bbd0c062a22081c10316c107ee2498129064607cc37982e903f601a44d785170d5d0ba617481288cc342b4094449382520c8c0f986f3066e124c389826f06a6171cace8fc1274a48840618e4f2ad5124e0948323066e08c410881f3253220dc5de882d1db6124a246c48d2acd0f0629684e08253032c09481f30de6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x484461841e38ff64c3c2ce90f10d721ad42d288ed08f216aa08ac3090ac6472c6f28fcd07060e143868fe90b02378c350879918b90026325871f10c64c3c7a64001860e000400493570ba229bc7a487c88013000400481151651002611783070632000400481e304261c7c435883110d21d6443187fb054a0e5c11a859d0b4a1ae487886b506d211e40de82d301be24fc7be4235845e0c1c18c800100124c2c0f1421386d230420f1c71f10d620c44348759054a0e5c485890916922d6c7a4859d0b4a1ae435a89db08f2078a004c22f060e000418c82a5072e27f4004811586d22f82004c71f10d620c443487590d4a32f44bf898119622e542ce85a50d721ad47cb831f08f204f450e40018ba20a54129831900120e5c1528f3510c61fec434875910d620c414a856f10c23b8c37b868700021f3c41b85d114de0f3451486b52326045418f8369068e2484290411586d22d8a004c39706320a9479a88630ff621a43ac886b10620a542b788611dc61bdc3438001022a1fb441b8ad115c6154c8e78f6b0b8e1a0c2b587bd04263e3411a40018b3a169435c90f10d6a15b42b880df05a60be47be87c5000200243f98873085a11222b7c22f0ade2c941b48bdc8adf3cd4431829510d620c443487ed0ff620dc2e88a16852b045418c8307052a111c2e8850b14de0cb428f812b2a99111e3af81530d4d0a561838295116608bc1838319052a25bc79a88690eb2218c3fd88370dee0e5c2e8867514de0f4490b86b51dde16dc8c986830d123eac223866486f74184a828ed4852b0c1c1178319163e19d45a28ad51e6a218c3fd85d115d24cbca7486831686435c21295e114dd094e28c8a6e822b0a5418c8309045e0c1c8c194a30229092e435883110d21d6443187fb21e23e5a08ac11506f61474287836913d504561cb82a506f63cd4435883110c21f3c434875910c6205c40287fb0dee17442b78369023a2d9418f834704962f544f48921022a044c5eb921d0462094a125c95d0d7243c435a859d0b4a214c125437b916222ca14ac319054a08bc1838397052a318418c42958dee0dec14a851d22350a5644b86f706f63cd443185d10fae0a5458d47d79e6a218477186f70d0e21ac41888690eb2218c3fd895d0d721f5c878932f0b3a1694476885385a615c476447bd8ada174450b8b1c8633323c18383188ebf174487d89d0863317445378f3510d620c443487ed10c61fec41b89330dce0c6424dc37129ed0c6679a886b106221a43f688630ff620dc18c836b148d0dee1bd8b1e860f0c1c184849a860f08bc8e59511060e3f3418983030e023b7c69547018ebe1ef4774449b845e3f34183c7912a22214a117c22f11560c1a219c385070638cc61c86df0d2508be25b822e86332ba43738ae2845f4ee49d887170a6a287c2e883eb045e24545378a5d27620c6403f90651d4508be2e88a6f27621c5c18a85fb175224c424d8a1f0ba219bc8c183190e02496c219822e8e031b64349849e89373f34380849a9263174449884392319126e33793d50db23f34333849b1f961d7a544c673064a32ea4decb9d0a322e2a4a5cae90a1e2b9245dc56b2c0121b631d86d58ba229ba2dec55b086e22ec36d86d90a9a438c92f81d70d2a2b0208ac6f70a1e12ac4a595b925123c1c42c86d501f204541d8879f0b7a1d32290c6890a323cd44308ee30dee1a1c435883110d21fb43ae85a50ae21cd406f88430f0621b43d087eb137a1484211482daa6620b48ff4a87967629e45984a81896629fe92f91090d06478a53cc3d307dd296e83094f4949f192451d4a3d91d21c3c1928741246e16145404a338b8e3b02514cf35144f21a43ac9330943b0b4c7c24a178dce29ba2fdc66f0c9217ea4fecb49166a1b3459449afa8be14741bd49a7944e4f424ccc0ed0941261e18983032ae203424b4c57b0aae1e62499d4430c0512d6338893288071734201406b896a01aa4b1c08d14f1254699d8986928b070cad7435586aa258a499c0cf2bc924c641b893306e224c2499cb2916ae56fc6184931958a2a6cadf8aa8923f16cc6ba491d896239ea105c20b0745246e2078d8491cb157433a92470e62407c36b8efc91c71b848c748db98ce46545c148d581ce44cc3af801b2891233e3668a68912f225c59248c5949a291c3668a488bc7472c2b192f30bc522ce1b48bd891633cd4431865d114f0da45f2465d906e1972451c6fb1729221e378888686f72cac1bd89d0912f2d143668b3084a719d412945758ad615d2443c67522891f5e443888513ae3e5c4e846e7ab7e1b9a3a4c6850d691b9e28c859d07a215b422291b3083d1a963668aad0df62e7232ec3d50cb9164628c859c8a8b1c5c88a83711555124e64b8c9e877351749194355811a02442a8422f97521c644318837100a08bc9419123155e2cba117cab710b24e8a02fc05f1d02225a075c715029a12f49c7405f80be03ac38786ef23b221442e0889706aa0fa41f08c730dd608bc2aa4355912e1b9c07588510e2e017c1dc83c900d20dd41aa8a1f0e3e458c249435590a2225c02f80eb077219c42e085c922c6151428583548a8b214402f83b9079201a41ba871f0927124c1b48863100a1a921aac14b2a6e141c3eb835487731704338870f0dde0e1c2c886910cca1d0422b85452242546a075c0eb0e2e1b9c2f7874928fa) (ReplayFast.packedGroup 6 0x6ba093c3191e7201ac05283210a1615a42e88203024e457c0d7811b224a439ca4c81d729d6141c3dc93df086a44e47c18269006501ae355830700d20c842e88a6f0a262be2004c6f119263c4403580691fb2457c004812319223e0c14f87aa86430c841a3842c864319cc85f842d014a01a418c83070ce615a42d9915f035e03fca4b8321048a0d54a808c4f20de51248638d6d1a623474670815b129d0d5605282a50ce6054c1aa90c719f637546704321863210b42d980690ce60c84052856922be06bca4b92cd216a16a426990c686431c5c2e89039064110b6183826a86bf123433243198ba201a46058318865b10d40194319865a0c1c2e8831914de147c4c94319865a0c643398717217e0d7a1d4cbbb19310d7e29a83479aea3bca196c5d1068e142c1af83a902560cb21d4c30711210d7e7a48347060e2bf42878af8868f054c1a382a5014a3bcc6ba8cfb1baa33841aac07b06a90d1e355834686431954190807b2ba60d56790817b22bd0c8605282a502a6110419043478ba229bc183871f10c6483c57c43219b8214046fe4319990a0c1e0348000860315747f6835485870d7c9aa4275897229fa129c0a50ce648142b4825323110006436800083c708042b480a5035e02344a683851dee0eac04e81e3061d08d637092f283c7163ca43409d8ad2226c0d7811b2891002609980a2800300243558000801300042e8809d001209d42b48681203e3d0477b80a522be06bc07f81e305860ea20f1d44924be1cfc8844009801208d410081e303be0274180870d0e8a15ac18386fb18cd0c1e25389328603027411a820501de0e0c0fb870d1bc50bd607f8c4e846b027411a8001075619cc1c28987062655bc7a08a88846b08d404e42c3a64a1d143a181d705ce200a11ac3a92a820c9c4c3409d8ba2000404e827504690a5679a871f0e361bec4de42758ad208049dd8253840a07dc34080a5061248148fe829d01a210c49ef8e1d1b6e497211ac001013a02942b481af046a3f2c18491fc846b08d404e423b82a63ae472b8e9d1bfa05ec0dd84af006e370211ac3090745049e09380a283c71c5c4d48371023b446c28b851d1655045633985971f8a32ea04ec71700120274000811503be080408e85c717521a7c43588310476078c11a825306d2295c528936d14a5094e5398a7726da29c211dc6e51e32442208ec205040207dc0ef87170012000408e81e30e3e21ac418823b191e24cc8948697149508ee38f886b106208d61b8836b15d22bcc8948ae6823b497c9208ecd137504568c18009013a00043398569074e1e447bc81150dca1b6436f85c72a2a2ea482e871b0cd2218c21b8234822b04743c881150ce610dc92f82530cb6559a11ac545046904562a285690e3e218c4028817022a1c7c4318817100a15a4117836b047508be574822f15e5094e2b484370322154211ac253046a295c5298a3f148253a45284253902e201408ac371022908ee5268a57149238bc5254235902e20141b58c8f126608be5728e2f15cd078e0f1836b135104f63718a4a813b0004004809c822b0da45358a6d14ee38bc534409d8ad244ec38b93b10a8a413a032c91b1b1d0026000800900ca549409e811480cb15a4339903d1dea1b5c03281150b0a161c4c38fcd01de02749674115a396125c2478e4c801300042b48115001104f61048569014a06bc0eb91cb060247f47e682eb18e904560528681041237948c49204801300242e881150a1629bc289813d06e22ac43928ab4827b142c2a187251669045600081150e3e218c1b888050ce63d0409e86731dea17448848a6f06d229a453c8a6a822b00043398f4122ae1c644318869100a1d6408a813da21604760ee839505d60bcc8bb4115800219cc77a8f41001208242b485d1092e44242478a6f150e464c35a82f50d063f348bb86650f7e3bc40d74009892a00060008009023a04f47c381148427146400b41158612528c285811506d2078e13a823b17c904f611785d1023a0004004850b06e204f42b38f490e1a12c488984db09ba299209ec50b022a1c5c4d4870d2aee164ca51874105ea1a0c46d4115822a0c240f1411d8012142c000811d0612528c0f1813d1be2446c37d89ae83c708248e58d271f9a0d047a5411d801200042858115023a04f6223851d0d4d04762858115118a0dac4a541158412349c1a085850b0e261c7e688d5259d00260f18f870002078c18494a30012047408a871f10c6084c37d880506d22f645ea89e926d2044c5eb86d3046208d208ec1e31f0e08bc00481e30e3e218c434875910c21f3c9878bcb06e221ac418839704261bec18f8347023a0da409e42358cea0b0c472413d97ca248c09e411d8ba20da408e42138ba20da45b241e38012126c11780010012078c38f837110d620c443487592a160da411a8a6c83c700040048f270e3e078c431413d8b3a1ae435a85a5027a3e5a0f1d30f1e89002600490bf0cea08bc000871f10c221ac41880091e9242fc0f18a2f10021f3c4348759072e084c37d825306420d1c14a8a4d1362167435c86b50b4a04f623c813d21d50a56000822f0e3e078c434875910d620c4517836b04a72ba411ac70d2759084e51f836b1595078e0008f270013000439985d1045e1c7c43188690eb2002408a86cf0df62b3444b839710d620c415281e31636)) (q (ReplayFast.packedGroup 6 0x5360798e6505a603b46d8806101ce379c01b808301e2392c0698d4d0aee39b423b814d1ce2104c7b787610ec61f8416d88430ede39a40de81b7037239cc71c8e25069213c680b8e588693041407680f1016a13c486487150692196c72944f1820a02d427e84f507f20eb47ab414d81e2392c0a684e9837a06e4739833589da38920a6c5771cda11dc0798e6505a603b46d8806101ce379c01b808301e2392c06980b9016a353483c877b0eca1dbc7c795cd02a63fec3d990171c0e13a4278814d1cb2135c7948e53066a313a2bbc0f31cca0b4c0768db101ce379c01b808301e2392c069857709d613bc7398ffb08f206f47c74577817a0ed47998f0d01e63994169868301da36c40738de7006e020c0788e4b1ce2059c3de84fb1c4a1f142398e6f089e3bfc26d85370aee171c71c849d0c3e2dac3208fe11c0d1f160dc80d31f1d1ef60768db101e2392c738816701e63994169806101ce379c04180d31ce6166c23c81bd1f311ece7258db11ff605848218e068f5b1c0c973908d0e851eae68b87308f3301a459644c18492017a0c9c193098253ea17ac6750592411c05082f48ebf055c28047498dde3bca39fcc0d06d201a45aa472f9fca4362392cde5240a4b347c146e981b63e62315c9df00122db22e2c2031ee9168e2f283ea8b13402c0c1858380ae022c8058463202a046c09583eb1d12552226dc54929d912f63b98371207d12ee1d8844323160ffe9cf809687bb033424f8dab2a210d4623f87d48653135c627432193a6276ca3a89d685432d143158b4084cf2c044ea81e71685096e043909084170fdc105828704f60a042fc8e611cea21dc75f420b9b8617d42fe8dc104fa36c2071c5c101c655f41f884da81c747641f88b6f0976038c1a8849c81c7476410584bb02122dbc5c0871520a2170437783f1003a00c419485c504ce0f748c283ff23be12741a982a109d2287c1c08e710b06038c12d420b8ce217048ec84bb1c16082c19081090b450ffe0198c7327850d6683f83ff1d5217f4735411581f203ae29c881e81c7129c1898e9907e203ac7748e8306120c54034813912be038c90186db0dd2162413383591f36409c25e40e3a2b2121408a89470e5e038a1f8d1cb1f6e0c241f846e380d20b021c8c71707211b3e7688f1325411aa676885bf0c8a19c4897439187224452316c62d179d194e1b990ee8c5b01a43fe43e5861209241f2435d8c5a1d22161c6531475095658c836917a5090612a824100650886161835c820f088408346a785661b22352d0c100e5156633b85c1213a11ec91d89030ab2476a34ac6eb1e52042c769468d80ce02242378fb08b1f1bc487e8a32831736ec6df85391b5900d610f8f3f28fa1a7c02a805d0546193c324869f003e42d4151864f0d3e00d413c828505061ac4980868d23ee163c6da82cf00b30ac48b4404f8546193c34f805900aa4354ace85ad0d3e013c02e801f05461a543248279216a16cc6e28c4103151a5632982a3843e0a8c15986950cde1b2234fc21f00d20962343c63907a21ad48f385da896b41dc25a91a08b271bbc2c9465b89ea13f479442bfa7ce0afc787463390c6218440b8ee3105916ae06c95ca88a3114447e4597a7da408a2c9c67d1dd9163e6fb8da5081e37d22c3c06100ce36e22c2c47908ee3aba2c1ceb9067e3dd414382851bf63a443d98e5e8ae30a14706456f975e34722aac8550c4d154e016801b04b1154673684751ce50e3e108838e8a6315b47a791c689b7127412487ac87cb396c02f432b87ca495c578411f8abe14c408f855507c2136a087c32b021d151629293f287e33edcaaa84a706060fc463a87008a8718cc3a445218cee193c98d935916fa00ca25dc6770c9e4c6ca978b6f28623b4c84e43e78e2a1bbc33b952f07ce4bbc25d85c32bf10f9e5b78b7e86a308340198b7f07ce2142084c6450b7e4ccc137946b091604241a88e82821309bc2df87130dde1914084946b0d522dfc1da909c8a2f15b428ac59d229e4a321dfc50b077d13761da8b7e897b007401680a70272573a0b4c16909390dfe25383ab074a08141be84ae86a30dfc0a78350869f13a41a743e586ce0da4582425b8ce60f9412d91a1051112be33780d11df211ec4a343f19f6e129c1f88e82894f0dfc54b43dd8652099c79491b5270d0f1e2e38405086a0f741e3449b87a62c6a248c51524f512362468a5506d62bc2246c37114e90c66389826f06310d7e3399109086e0d7a223c08b011a10b62b481b087e3158c25c92f287231a9c28e9348871309bc97f43558e2e44521a3c05904b1082e705838112fa5504741820b01a10c8619492c0863319244aa42f5853e0c02087c4bd021d0b16047808b05890a561c48ac080db0284036423b84de1c54296814b26a23bac28185830b020e445fb422f87a60f44613402b803200aa093c6e91f41002621680a5054a00243588569060e1c5c2e88069061a297448a8e5b23fa08c414e89a3071a12542488499158229bc31d829510c60bd4117807f1b823a4c6fe8e9d05a2049a117c817100a36cc4a881af022204ac0c8921d222a08bc1b3823a85eb1ac435e9063050a35ec6ae8ce119f635b416f8127806e45a2051d3c518ad01ae1f891c901450026190850b063219cc2e8806b001201a41908307024e27ec1b689a684d302942b4915f05ea) (ReplayFast.packedGroup 6 0x4b42e58e0e82bf104c097ca052a2504b62b284410986031ca8b84d71b6239ac01e812d025e39b48fb88650fbe1dac0abd5130346379a097c47d025d04b673595171b6202646a68e4b025a106c8fb8e7508fa41c2096c0db007a031c03a87610ec63e7c3d4886507ae39b400984ef10963892063c153018e392c0968db102ae39c40af81651c0e3e4438a81951eba287c2588dc91f4e04be0979022832b01a40638e4b02ae04b46d8815f1ce205947038f910e2a054c07e8d4d1e2206540cb8e030b5a39cc71c834f1bce00dc06a92cd189e39ac25d8e6f08a251120cac5b10b5a174c25884611b9213fca9391db0d7500d615282a9055e398c01a8e5882af031c72585b3025a054c6a68157032e069471c81951cd64a5c1a78de7025a36c401b80d501323c5c2528e7308f60d220cac0690b66135c99491351e3e19f482f4157818e392c2d98d4d03f2055c7d3902308be42220abc0c71c9604b46d88e0702ae38940e6834f1bce00dc06a847f08fa11ec7368e6f281254d420a8e75066206540d8433188be3a34327849c83f3031c725812d1b62381c0ab8e25069e054c04c81598b660cc40ac81f9093a0414216412d869e031c72581530132402c09695170b663c8400d81f90663189429a41f98b66056478b84a52bba127423d856903625024774415990663d6c3709530825b031c725812d1ce2054c8058e6b013207e42748e072bda0564712956d00fe414c00d801f00d239640a883311e0611f410384fd126a4f0227ec0c702a6402c7358e4b025a13a470395ed013201a48298e591ce201fc8f2833108fa007c263834f1bce353476782872032399477982af13822a32198ce71098e39b42058331161504b60a9812d112a381a096c153201639ac04c8111223213f42b4812d1d1e39ba096ce71069e379c0a9844328be44ac09644fd82a6402c0888e7102b2389488c834f0362512c7ae8a1e869f0d3c23380c71c96069c278cd4d0e610d3e1a780c71c96068c70381a7013235348128db102ca00e473895a11cda127c24e847b0902418c84a8e6f1cee39d473285f521bd0d3e0638e4b0346381c0a985b31ce205947ba8db08653308c148416381fa0ca2063c15301320d3c6d880c71c4a055427e40c78b5639d4278808d069e36c40a98099050a22547ba82871cb2381c6f38e6502c6020c06b9539202e39c4734876d09de13b48188e6d1ce6154473b8067037a031a2d5c15309e2512c0e9808d069e36c404c8629042216ac277899109da39b47358551081a41fc3f490532782208c72c8ecb0baa17e431f45ab82a60d3c6d880991ce2058c27ec8671c0d13c61a78db102a613c40ef8f75035513c61a78db109d3054c04c8866869f077c03881671ff639c4277807103be059c73887c50aa239b40b08e071ff603f406d815300d20ca473591f7007a437483f4349897639ba09cc06902710ac607d8e24845b39bc04482da829b13ec71240d38fca52da05ac78d1c25026607380ed1bce36c41169093029a39dc0768db101e2392c0738de701e6399406980b51a9a1d843b187650fe21dbc1a4834f085239c41588e0709d239cc04c84f11cd6106c73a860b1bc244e41d68e6f088613d6238842a89e3135c78683b51fde016c30b8613255e139c27a40999b62018401b8e6d23ee154420a84d700b616ac73a8e6309e2168c2f284410d3e0a9404c44e99b6210a473880370b5213a473691f7082a016c73a86bd093a110426a80991cb20a9415485e50d3e398a274c42909d639c2214c419083a104c7358e751fde39b21a7c1bd037213a47398e251ce2104c1a74349829a39dc07380f11c960d240de81bb1ce6008c734434f89f639b21a4c0f31cca039c6f380ed1b62053473b822d069e10a41a48e710ece1e9c0788e4b09fa110435e849d0b323fe227ec0f328cd10a647883d98552198c731434f9cde28147368e6f029a39dc0768db101ce379c07982911fde1af43058e6b08520f642e88016869303c472584e901a608b43b387a703d203cc73280f1073e392a158c7630ede0ac481f422d81da36c403080e71bce00dc04180f11c9603cc73280b9016a35340a981671ff605843d98e711c0e03f427784ed1cda154473981bd069241cc3b087650fc20b6c2d5907f07f239a47318e6b075a0d3c116805b00650d260768db101e2392c0b38e711ff6054c0b08e0709de03f48fb84d700d2313a0a6c0ed1b62039c6f3803701e2034c0a683491ce2181c73987bd23ee13f403a87c589da3fea27ec7bd1cda11dc3038e7301e6399416980ed1b6201840738de7010603c472580d30ec213f442181b71c711ef61a48e710c0e196e2758e728c0f0d24738814d01e63994169868301da36c403080e71bce00dc04180f11c96034c23c81bd20f21f943b2860723ee3e3c07680f109de3fea303cdb12a263fec27783591cd90d2606980f301da039c6f380f11c9605347358db1006e10647b783490ec61dbc73280bb18fa025473182a5234113f63b1876f0ec2053473580f31cca0b4c0768db100c2039c6f38037010603c472580d309fa210c0dc8e25012e110c73785778a92526227ec0f301ce379c0788e4b06921d8c3b780bd017202ec05a8d4d08ee11cc7368e6f077a48c42a4844118ea22b454991391e66381c27995070c0e13d60808f5686931d8c3b784f11cc9))) (q (q (ReplayFast.packedGroup 6 0x31c04c8e6501be07ac3d287e52972371c739400d8006379c0d18e4b033a38e40db8053004e02646a68463202a065c6d5800d1b62046c2c18287032a39c473284a11c4a037c23f80fb02ba39ca006ce6d0b32031c6a680db03d61e943d38765001a3964a918fa9082639947388ed7218d003680a84631a9a182415b82bf1cca398c2a8953a800704e471c80351c96000c6d8800d1cd6016c0138d4d02ca39c426b90c708c219c41f54165811a03542cc80c7013205940cb8e6d0826544c3b187670ede1e9c0f594b1037639cc734847f0f7e22047318c7d1cc9065e23e903728fa12820b2c03701aa35342208461012e3c3c3b98e730f4e52c209cc0350126009c2b18ff0806b000c6d8800d1cd6009c0cb8e391c06080c06a80610b32031c2d685b31dfe39cc7388e6f02be251429c8e6d0596226423e82068007009c0068e6b006a1664063819520163cc4712812b1c9656043d287cb000639b41a481648007003473581951c4a031c0138599006a3cc472595810f461dbc3d287cb0f4206e4031900b0256026408d85730106158c0a08003219e025c1528441291e0fac1db91db1cde128423780cf0902210c18d80439cee0b4c732403581ae392c101900a801b003406a80d71b623cc4725400d804e02640068e71027238942d380430792166406380991b6216cc72581b92b02433c3d287a30eca1dbca8987b5012e47dc73a844108fa128481780351cc904e60068e7100860f2401385630b32031c04c8d4d09da39cc2d38db10b66392c0de81eb0f4a1e8c3b2876f2a261ed404b91f71cea110423e8e10801b0f2401381391c4a00340cf81a91b61067e71c850b0086009c2cc80c7083204b478a9513088239bc3b3847b0f4e567c72585ad1f221c54a9e8e031e2613fa006c1391c4a0f240138599018e35340cb8e4b001a39b420583af033e110c73781a91b62551ca898e730ec21d9c78787e10f4e07ac32c80b106b106a62e98028833f010c063812d0eee36c42618028801b065c72581391c4a010c0138599018e003422080970ee61e9c0f581bd09f639ca006c1971c96010c0138599018e067c04b876d0ee61fc43d381eb016206f47399231001a39ba0abc0691c3d04e6013850b0ae6010c0ab87e70ee604e404b8e6d0882067e2218e6f1e2611f401380991a9a13342504157804e16640638f2d0f4e4104ac08e39032e392a09cc3af0816010c2cc80c729720fe4a5b8e73016211dc73785ad1cee392c86782a51c360f64732412daa260354852407985960342026c7e11f3e0fe40098140805303f4026816d0271009e0cf812d005201e47258179004e39ac04c85a71b6235340d48e6d02ae1d843f0907f296e11b47378451093d055e0638156835311f441984a4833f00a404c85a71b62009c7358d4d083647dc16a827280f3077c03c80290132545c6d880db033e38e425d81a9085a1d843f884dd1e2e127425291371ce611f47378e6d088251fa26ecc6520bd10b60138e6b0052545c6d8803d018e35343da842d00e912ee0cf80271cd600a4a8b8db1007a01e406380991bce46fc1a780970ee21d943da95131cea47dc139864720ca44e42b4846a833f009c73580292a2e36c401e80c71a9a067c0ce8de7069e025c3b887650f6a544c216ce7520c609ca1a7c0990882110c9c4908f1dbe39ba03cc029004e39ac09680c71a9a14d478f817b02de392c6d88e2501b600f403c834f00ea1d847cf90411c72067c0ce90951bce399401a885c869f01e4014812d0a6a05ec6d880271cd602646a6841b23ee0b5673a926720c901e60138e6b005204b429a817b1b6200f478f8e4b01b605bc71280c704e601d43b08f9f1fc6212c00980790ba24a14220849c80f301a403c4273804e026478491f680f30cfc5378b1706da527a014c0271cd604b40638e712256287c0148db1007a10641a7806900f244543b08f9f06e20b54555885d14de379c052827285ab031c552814b032e0b521a7c12d225600a47388069222a0db41b88c3715560c24a534029a25604b47388099004e287c0b68f311c9600a478b80691ff900a67388a1f1cd6026473994351e4a53ac2cd903520ca4e9c9768181001232041e98cae804f04b404c80290236009c11bc70b07d5046e0bd8990804f009c7368db1018e118c6f3844f1cde11bc1d9844121261d843f8842a8053009c7368e71005236c408d80c708c6113c6f3815f1cdd046e0138e6d082604b40638099291e0edc737815f296e379c3f381a30f4e392ca5894031ce500a6013805b013201fc0b68507025a01a473880991e2e1ca47fe4027825a016c1da87b9023600a4013817723de49143208e74823704b402d87b9076a353411b811b0bc2040423e8f328237026408d8867025a016c3dc834f0bba0a3a1a7c05b0f720ed41f6867d1a9a04042f5860f0b9108de096805b0f720ed41f6803309ba08542e882370a4246ba11bce590882399411b84631bcd0d2602d87b9011a03fc1da83ed0cfa44fc85a42d582ca3892096c0c7013204b416a8e6b069239bc1d89065093a127ca018e7321ea0d3ca8b91f70a5242bc506434f9ce639b426180c71ce2102c072891d1c950d26096809928d90b56096809900b64e24847849d093e3b7c24082d4866339640638db1051e1b1c73281f9855e14020cac16d201505968208e38825b) (ReplayFast.packedGroup 6 0x3bfc89381f5021a19bc48185c107d507d604c914083df000c7038039018e11ec23e8e6f21a639b208fca0500e904366d8810d1cb2031c04c86b10d8e125435e8e651cee03741698fa90ed21d547d982fb1bce0a948db410d8bca000c204844108c6379c06a80031c0e00e4063917e80b3353472c82af1cca043402c8d4d023d04360018e07007e031c3638287093a36c42208e26809f39641578e650006381c01f80c7021a013c73a86c7050e12746d884410259043672c82af1cca024c15580030132043436386c5092a0a3c0fa854700a20d8c1f5410d85c20a94a38831a809f000c703803f0026396473b804f1cca3534086811f83da1272086c6291a9a01667288e8d2129013e15782d30d6645a2009c0031c0e00fc0098db1050239940278e7705a61acc02c404f802636c41408e6501b2000c703803f01321204086876d012a025c15282a90882398c4cc804f093d043624080131b620a0473280d9201605dc3148083000602646a6811f043e179c2f081ef094a127c290844f07be0414086810b1cde3894375897100c63ccc7348e6d05a20714a8e41ef8902399404c81ef01a2400c0e983591c9507be2cc82ed05e6398c73482a903de080c725421f8902026410f822307d6118427842238132087c805800327d5087e22f849f0abe0faa08fc0131b620a0473280d90006381c01f80c71a9a38e408f82a5049202543b8878909b2130c1f5845f2205047e3f080131b62353408f81ed88be265208fc06904461204805805d02ee18a404c899914b6127c33b823d023e0fb448183b51cde045ea5b8e6c802705dc31480031c0e00fc063809900e20354096951310ba11043b087630ece0a943f08f890f4e538473280131c7203e426c811709860cbc80681ed09023b2c36083bb236206d41cb81fd03d2392a0f6c2b32959004e73282a500ba05dc0018e07018e087c0f68e77295a40dc7368fc7075a004c6a8897a83db031c04c84810d820b9c1dd91b120060e5c2cc81ed1c95087e73282a500ba000c70380c70d3e087c2f385e1073a000c70380f501ee3454712866503a63b2a25ec2831ce912ee1db8e171e2510b63b887cb0273000c70380c709de04e21fccdb11cb2031c9e38e6486f711641bd947d1de10f661ec847b089e065c98b8e4a87b30f641db84831e6644e400180991a9a113caf885c70d2a450424f936508110fce04180031c0e031c04c80f7038e3e4c6ef82cb0f1e400c3b788ad1c950f6622780992b350e761b8811686b338941a4c0031c0e03dc01f80c71c261e3c7968f89097a045a158c0031c0e026422a82651bce1dc43b9876f0106035c3c487cb0f4e0afc25283491c720ac427782d48693035c0018e07057e031c26c84c3208238940ba88328563000c70382b109da0b567098e24856339b403380031c0e031c04c8e730aa206f43bd8ddf059638940e98ede832f39b423d80991a9a0ac416a8db1295e128424f8e73032e379c0258dab014d0b5606d82bb0ece1e9c23d8099093e0afe06385990b5207ac0de8e728577000cae68e068563077c23d80030132127c2d781ac8397000c70380f9018e39c40e590591b6209ce0f88e6a84cb000c703844108aa22b46f3418d81323b7c23d80031c0e1e7c0c682651cca314c1728e1484cb000c70380f9036e1e7c0c7853701323b7c1168e77018e067c73482eb04ca39b41de91790b8e42d2132c1b7010a019c23b89e2845b031c17382f31cca067c73441f1876e014470c41cb8006381c0d480db29621e1c7398e6b09f63bfc7368537082652f20d4c1b70006381c07c8e25035236c406d88a50f0e1e7c735818f0a6e3bfa0d4c1df0006142c0c18e251c0e03e4063900b1cd641640d1d0690f09067e06f8ffe832f11ec2cc80910006381c04c803f032e392c2d981cb20060b2c0cf80a9039239a41758e5d1846398c73282a9012a398c73880030ee21db43f28fc3297239ac1db8eff089e449ca56916d12f639620cfce71010611ec04880030132067c06a80d91b6239947658c53184639dc734873504ca39ac1db8eff089e449ca5683f2833f11d40338fb11bb61f9429b94b91dfe39aa0cbc08308ea019c0018e07018e02640de80d71f3207ac16587a51dbe1f2c0e98ddf1c4906560018e0701f211d4063881f0a6e3bfc735816da97205969bd905882bb026404789371ce6000c70380c71ece120472587bf01be06f471c853903d65424a5a4035806a3e7c0338e650006381c063809910860b4c1668e771cc6023c49b8e73206204e6a5d8e24823738e407dc0f90a72063a01ac099010e02240428e631cde38e417581d51dbd009e06380992a720e7427c8de703e20a948c3822d0f41003601e8f6e8007003473580031bce068c725819d1c7206dc01385630b32031c04c8d4d006a36c401e80db03d61e943b287b500ea39d420c91f720c639c423e84a108ce431a01ac0031bce067471c8053004e02646a6803508fa01fc0b68e2501f6029c6d584a081f703ec2cc8d4d08aa119c7378f0f1ce614e4238881e806b545c0018de700a6009c04c8d4d1cda00d4233807f1e1e05b42834035801a39ac1d795171ce2102c03380031bce068c725819d1c7206dc0428053004e031c04c8d4d014e36ac01a8ed7057646ac7878e591cc639cc0248219297203943f184c30e9600a415840358b32)) (q (ReplayFast.packedGroup 6 0xa042328e590be2138c49c4011805a39bc04481bb05be02a46d883b10006381c2638047018e3ec43bd90e50f121f747dc87a107ae11042218de700960384152819f20b2399400891ab0efa398a054c0610832036c7bd800c812f00bc7388e73005a39bc0018e070132077423f8c511cc6025c7358047098e0ec40548db100c2106406d800d0ec21d8c3b287f10f520f5c2218de7011624dc73b825b1fee06dc0dc85371c72526471240a98006381c0178e71012e39ac2638e73005a39bc0638099015239dc3c989371bce023422180c501f238e2054c003012e39cc0ee809908fe314401781df01522204046808b035502a60168e6f1cc639ac0018e070132353473280a9050a396410c916d0eea1f046f387f72ae6110424f80b1094102a6732802d0d0639c47358e75082e1acc8ee862c812f39cc0ee809908fe3144731802f1ce2077c0168e6f0006025c6d8900b030613ec73683b3015239d40bb8411126e220473b8e670bf239948b586b30d1502a60ee809908fe31447318285050e396473280df0432000c70380990f761dd4358902b1bcd025e73981dd013211fc6288e63005e39c40168e6f0112000c70380c701b6025c20984291cda39dc27d82d92842389204bc0db0006381c01c8e7303ba026423f8c511cc600bc7388f6f0ec61dbc04b8de7012a31f41558e65002612f204bc7631f121d847e180031c0e00e40ee809908fe314473180c70116405449b8351054a39dc165877d053200447ce402f805e39cc0168e6f09d639b423780670112000c70380991a9a11fc2d4849f094a11040548e6b081a025c73a86c70d7a399473b80df05a61dec3b788ad04ba379a054ce7308fe16a404c849f094a00bc2758e6d08be118c6f380a9132205d41ac40a99a9a36c420a90631ce900be0178e72812f06e419a402f89d639b40168e6f0006381c27694b701ca3892016c02d005e02b432d402f8152379c04b8e4b0006381c23d802f1cd6011c01680c7032e11041588db123ee04b2056c0971c9606f40548de70006381c23d80d7005a031c04c84ef027238943c780b50ede1664132849e815302a405640e59e5e384a058cdab01c102b604b8e4b005a02646a6821f032d025e01680971bce11ec22a9316812f00bc0168003012e05f423d85b320464c5c053c8a11065025e6d880d50006381c0178e6b008e00b406385b3012e47dc1a7812c812f000c703802f1cd6011c01695a109d61104739842d012d01ce71587970fd641fa017c3d9005b000c0168de700e6012c056802f1cd6116425d402f815a0ef4241802f1c72029c73981c30006381c07c802d1bce39c406390590f0a1e6c0c78537131502b60538e731ce239b40018e07005e38e407c802d1bce031c0b6837b1cd501ce0538e73005e38e40168de71ce2109404c8d4d1b6201cc06e80db1cca392c23d8455044639b40d38195212a128a053c0a7005a379c054c45d08b613c2053c4850006381c0178e3901f200b46f38e71018e02640568e6b0162029c070801f1b6241643c3843f0f0a02a429b906a816302b4735802d1bce02c472581a701c902c60018e071ce200bc71c80f9018e41643c480b103b606a2072cd4d220502b60168de7013235348db8457220500be072854b005a379c01789a101323b7c072802d1bce00bc73984551ce2024421281991fda392c0de80ad02ca36c406d807282cb0b2c02580e100660a9414e82151f1a398c14b93d9045902b62cd80031c0e031c1d683b7077a39ac73684c7081602b2072c02d1bce00bc739845508f639c40018e07018e48f4789843f033239ac73683ad1c96131c20580e4805f11542a481d709b600bc774402d9ce2000c70380c7007e00b472580d703ea39cc23d81651c72152477f8e6b098e15dc71280f70a7603142cc84411b9e1c34ad84165805a392c0fa8e730006381c73880f9036e06a40ed80b10f1255ec0e58e6b0f463bfc3ce960881631e940c6402d884a0acc73880031c0e031c6a680b102ca39ac2638181055238940168e3903461362016d46522720244016801b0216489a0b2c00303e102c600182731cda39c41768e250006381c07b80c708160b840b28e730162492c78c8e7508ee1af473b42ed9ce2000c70380c7013205c403f80511cd644644a140b19cda0ebc0018e07098e019c01f8083018e026407b82e11ce607440b2924b07fa02c42fc8ddf20ce3b343c787971cc61ea4409821907b63f2429142e1ab463cbca5c42a982e239c40018e07018e02646a6913900fe414c27b80510bda3c8c26f8e6b143e131c5058a2118be114c78841f5884a0acc0018e07007e39c406380991a9a035c0de859b20f607ac22081f10f4a39ac3f294b903ea39b20c0c0031c0e39c46a6809903ea113c73584c708a611041de84831e6644e406384b9055239ccaea8181094a166478892f91c950ace6d880d500e5060673980031c0e39c473584c7253e12543909319143e0604800800918d632bc20c859b1b6205c472542a98a6e000c70380c709f615247128e39037e48e20fac4831e2607d425042238132353422a821f9e26120c77881f5899a127a039ce6f013211ec039849f1a9a1142039ce710006381c6d88039018e01cc2208455089e379c7358419025901ce2cc8e710006381c6d88039018e01cc3b387db03ea45d473541f58006) (q (ReplayFast.packedGroup 6 0xc70380111cd6011c0168e6f018e009c712802f1b62010c2778e6d23ee047a021cdb11cd6001c0ef80031c0e031c73881890b36131c20c8a0f2bda282a017c0271c4a001c2b5802d0006381c01780f91c725024a4c402f804e38940178e650502396405780ab002239ac00381bd005a39bc06380431cc60b6410c8e77195643143d3859903d5010e0138e25005e399416580111cd6001c0168e6f0006381c063808f008639dc16f8e6903b22154736816d1ce238146f38287088639d445690e11309010e0168e6f000e11c476590c503a616640758e38805f026416882cd05a639a47318e77011e40c2013c0af005a39bc0088e6b0762000c7038047000e11c40de8089018e03dc70990670f1e1fcc0138db10692379c01a8e65059a00bc731801305160adc1514035809600b473782811cb2086473191ab088210aa017c02d1cde026416882cd05a639a47318e7702ba12042cc84a4804f3cb43b382ba80271b1c35e80428023004471280031c0e384c3e587a5018e004c05595810b3202641a48de708c6405424e849f061a12040214013800e004471280031c0e03dc0168e6f08e206f40ef8089018e35347c9802501ae036c7328de71b620a1c0258463202a162476b830d18dd00460098db1004e38e404681d3005e39c40088537293100be06d8061005a39bc0038471037a022406380990b3607bc03c86e8802313bc7368011002636c40178e75004e38e40e9808d01b6000c7038039005a39bc0038471037a022406380992b9a3e3c3b0876705961fc43d380d1251e0afc24084411cee127416986c71cc900be20e84151ce213bc73640279b62000c703802d1cde32540034013805a39bc00384710006381c80581751ce2166c00981151c71004e80580511a9a023408280131cda11f41da8f0d1e6600cc7a484f728de26ac4074013800e402c0ba8e710b3600440168e6f08e206f404480c70132019c2088e75050a0a1c72c8e6501be009c7cc8e6905a640c473b4011802239c40098e39011a00bc0e980351c4636c201ac02d1cde001c0018e07018e0264030803901b601d43b087e11f7a0b2c068847d022d00be0018e07018e38940178db10072036c03a87611f3e384a017c0111ce20264028900b06b2379c23185290efe08da009c0111ce2001c0168e6f0006381c29c94bd296a36c43cf900b0f9605d416a4011800e06f40ef80031c0e031c04c8d4d0a16166c0088db100a2402c0c1801303d6035c06f8de71cca118c4b69015050e0c341ee802f093a0414af44013800e06f40168e6f0006381c3d1879d02361e8c3b780130132353423180031c0e001c0de859b002236c480a83dd054a0144285896d0f42077c8058183005a39bc23880c7020a0684017828720c639944cc80df09f211f473480351cd900be045828b1d963b5c8d591f28027077c001850b1c0e001c0de859b002236c480581831bce06ac04681d3005e0a140098e74805f000c703903f1cb2013c6f48ecb1cc9004601c8f6f1f7e3fe2003c1df005a39bc0018e071ce600bc738800708de11cc7368e7700b200446d880391ede1d847cf84fb05a900460ef8e73005e00b4737800708de39b400180111cd613ec04bc0031c0e39c426381df005a39bc0638e25030603dc7ba80b11bcd01667388003013210a46d880111cd6105c73a8de109f6007c0c1807e802320748054007800e39dc0178e71002210a46d880c5012e39a40dd8e7303be00b473780890006026402c8e6b2016060c0ed84fb1d9a39b473182d700ce10443c08e750eaa0a141438e591c6a399202cc0071cee00bc7388011085236c4739840b1cda02b46f384fb06b100460038e77012e39a40dd802f1ce239cc0168e6f0112000c703809900b236c401c80db1ede02d43b1876705a20b5c3b787a71cca3b3400881d71bce38e415a8787202a39aa02cc0071cee025c734802f1ce239cc0ef802d1cde000c7038099018a038402c82d105ae3994766828103ae076c72c8e39030603e4143900b1cea39ac2ea83b12af60f6c3ef878a81c339cc0338e6d00c60532062ce73005e077c00180d701be379c732808b1d96076c90f4059800e39dc04b8e69037600b4737808910861e840638f99033e16648628e64802306ec0018e07018e40fc0cf81e9054a39941cb8e1a800f025c73481bb005e39c473981df005a39bc04480031c0e031c34182df000e39ac0088de7007e035c02c80b51b62402c0c184fb1cda019c1d98faf21ca082c3d0819f1cc902d603080b480b3000c70380111bce035c04b8e6905be06ec0178e711ce600b4737808900b236c403084131f6239b4452814c80b300446f380031c0e035c0038e6b012e39a416f81bb005e39c473981df005a39bc04480c70132014403f818309f639b403384110ef63e6473a876f0b320a1402c903e816b3dec7b74011800e39ac73980991a9a11fc80a846328463c3c24f4007812e39a416f81bb005e39c40168e6f0112000c70380c7098e02a46d88011000e019c73680b1015a379a058c443018900460168e6f011200bc73880971cd206ec16f80a91b62000c7038011081639b40568de701ae110c9ad877a815b00bc73981df000620747ba4011805a39bc044802f1ce2025c73481bb05be02a46d880031c0e131c1e48e730022035c06f8de71cca012c1438ed71cea) (ReplayFast.packedGroup 6 0x6026934300022d3435584c0809b00045a683e5170500060278001042201345a286ab164a3d244eb851d0e3e218c434886b106e1fec3f68831162a1644373856b24362d6a027c04d168a2c0c7a489d70a3a4b5c41a871e809b25ac57782092296294a025c4b303262a0487e895e808f0e1c14a9236808b26c41b589c480874cac4ea4039911212e488488150ad62764948868323d6275494685bd13ad00d60f182010ad202940d78309210e47f2017c4ab0a81007e018801f04b100b603488a71655004e0a9850b2256287a008c207000f15ec48882f30e89000e0178db10022001c725802d1cde02240018e07018e026401a8e6b008639cc23880390836106473a8e7109de11f42d98e25094a03dc0e380130d8e3e4c06e8e648073010c73980031c0e00bc6d880390022031c022861b0271011601a8e6b0022001c72580031c0e031c04c8e712232131c50580450882080c8324045818e000c01a8e071cd639c4263802f005a39bc0218e73076236c401c80071c960f5c3ec87df0fe21dac8c595131c7206646f34043806a39ac0178db10022000c70380c709f613ac27981851ce2137c2638419141500d6022802f0022026423e803520ca043425040359a9a026400880471bce11f402280071c96000c2208461006a38942778043200e012c78884a4809700bc19840359a9a026400880471bce011402580351ce5012e0178db101aa000c7038039018e071c6ef8e210f1d01160178db10022001c725802d1cde000c70380991a9a39d423e80451c4a011c6f380d50096107473884eb2b4239cc2208471038e04e41f9878f1c721e7407d404b8006381c07b8e7502ee00bc6d880c72a261d847cf81412022071c7348e7311020a42023c46300ae01ca022c0111e1a11f473a81770006381c0178db10072001c725802d1cde02240638099039a13ec8078e73059611c40228e690392011c7658e6501ba3e3a023c5c727950116008847d1cea05dc01780070652392a017c011000e392c001802f0b6605f481995a1014e40d2017c01108fa001c72580031a9a00bc786805120160ed4388817100860fb43dc8461159e191473a861f263605dc91294eb03a2391c78c4043a53e47447d3402f8006381c7388e6b098e00b473783b1008e004423e80071c96031c04c8d4d005e05c41018e2520ca40d407b84410ad219e408c846b0f163dfc3ef8e75082e0f5a017c0032232381c7388e6b098e00440168e6f018e026403f956d1eea414c505801f1bce2f0485a8443139a3c8c50c93df004b0dc44e04011800e392c00180991cda004401282ed02e2402c7028158804b35346d8802523ee07b46a680071c9636c401291f71cda104c73884151cea16cc0178de7093a1b0c36390bf0b460fe2017c5b3034e118c831849c804b000c7038039005a39bc73680c714610046008802d1cde39b41d9846f009600b47378e6d1c4a004401783b308de100401280031c0e03dc03380071c96022406380991a9a050c715904120220cfc7398e391cd2023449b85f91cea0a1472c804508561fd43a682150432398c8b38f3f07423fac15c90b6805f00b473783b308de010c3f140259c4a39b40168e6f0006381c0638db10072009401794b6804b00940018e071b62004471280f7005a39bc73683b308de031c20a8e75006a39cc715804b8f1e010e3f9842a806b001c72580991a9a009c8458f18804b000c7038db11c4a00b47378e6d08de031c01a8e6a8023000c7038e25005a39bc736846f018e004473584431bce00946d88035a3ee011c83f802f8fce1fac796876b2c0a377a012c0031c0e03dc0168e6f08de001c72580c7009606647908e391ce206fc2059059009a1e12008ce25088239b40038e4b013200446f380251b6240cc28380278b5a500a012c02d1cde031c012815f1ce1009606a80031c0e03dc0168e6f08de001c7258089018e02642d9849d280639cc09781c7082a3e4c0098e7480233894220802d1cde39b423780071c96000c70380c71a9a06640d38e39037e004473280251b6200e406e80271ce216cc94b849c804f104c03a804d0ec100960d3903312da171424e9063051500460d380571dae4254788849c800f00bc0088e6b000e00b473780031c0e00946f38443115a1dc43b787cb00b204e47364025805e009c0088007037a00b473780031c0e009473680430d1a01e43e5804f23ed00960178027005a39bc0088e6b0762000c7038047000e11c40de8089018e13bc09c8e250f1e3cb403180f70fe602cc3a8802501b6399401a8db080f3009c00381bd005a39bc02180d30d1901ce23e807327aa4192039c467284644ca02cc027005a39bc0038471037a022403380430ef5013e70282d4808700bc0088e6b005a39bc00384710006381c06380d701b6037c6f38db11cca38141438e251cea03dc2068072805f009c0168e6f002239ac0038471037a077c04480031c0e02646a68e71098e02a46d8802f1c72023404b81d32232010c20584171cda39d423e80d1009e423c81a825d1135013e73880111cd600b473780031c0e131c003808908e206f401380a91b624464021840b1cda11f420b8e750b36031c04c8d4d0ac615cc8318287094239949ef80df1f3225e44a482f71181010e0038e710b3615ac0ef914d18c500be07c85392af621bca5a40278156))))) (q (q (q (ReplayFast.packedGroup 6 0x3ec5ba8b4681f703e443486f91d6d03e69168933020a2d1c0598307168203e412485ee81f304149168b4701660c1c07c8b4081c348b45a380b3060e03ec5a040b3968e48b449981171686552c5a48e81168203840594117a45a17cc07780e31681041640a8933020a2dd45a04105963e24cc33a8105161e04563ac87ff107654a41e885b71091043692d8642820b174435882a126562d0a07dce81126503e63a4893281df03bcaa9893281df2d0c108935310d21d647e482310e2e02cc1088933014a2a9ca1f8b4481c3038430140e586d60042070c2111e6a218c40b88050e2e23dc18c80e1166e039403686f109620f1c51940e58e2e45c401640b3968e08440598b4501f62d2479a8863106e24cc0728b4301f203840778b3681f723dc1e240b3963e19bc18c8b4301660f5485f802c81f32c7c5a38f49161e56fc1e892fd168608c4499826f0cea0d12077c805168e00b453c8b0e81c32d1c1088f3510d21d644318b4501c200b40758b1f222a4c3a075d49123d503961088f3510d21d641ae40e18cea4a2a059c8cd168d016638f86ad24ee3d4a008c05917fe004403480e1176e0f944994059816600460348bf915d203bc02c8bff01d62f2431d80e513de03e408880110402457c8a940f986da2edc2568c011e6a0dc44318a6d0af24872072c06915d20044072806915d2454c0348bf900b22ffc07580ef1256452c87781cf06fa2b02072c05917fe2f2428f815300d22fe4075863b01de2ba438f837110c629b441b88050d0203ec18480e504620d14902826f1eea577a072c4b11256494c1e3858e80b303bc0348ae917f22f24072805917fa46e44f794430d0203e411880a5240903e6574863901f220f440586ab01f700b41e9849081f3176c1e99557005901665fc870900b103be0348ae917f22f245ec80ef17fe0f449958bfb045256fc016883d101612448dc89ee81df2fe403480eb01de2ba449583c5002103be0348bf917922f645748c0123520dc40168f8714d903ae5748307002101668f8805881cb2edc070c06906da2ba202cc00917fd00461b68bb6800f15ec05b91cd0aae0f044b488e9239a1c3c00380590022416a02cc57b0aae11ec240842e802300441a0857b0aae038437086d70a9a0f0c992847b00b215ec2ab853d0cb2374c25040e180220d04a8b85570af647340038911090212e42a687370afa258c63a9139087a19649ea905f2a421bbc6648655291e005c069ccef00e7364c2078d8880234734039870f002201cc8be8487219501ce85481cf00b23fa4179838a80b315ec0398fcd0e8a1d1c17380f300b101ce03980d30e7603ba039c0d30af6486c06780bd019a123c193848100e5034e2bd91cd01c2064406983832436039482d819d03e63fb49eb872b0de21c92072c557046a378a070c5570e6e1b6c88140d39f9a0c9c18740c7a222017a062c36d015102d61b480ac816302a4057c371136502b603480a98086274c16e8045808a274c021c0430071011605489d70c9e02b44ec805f04920112056c039015216844eb40a9815227640569287007102b6054865113b102ae01c80ad0df602ac4e140ad8072160438d88690eb204fa053c24b0e3100e601c8229014d00e64ec803913a60b7401c89d3016202a44eb40a7815e02c424e80a713a600e44ec852b014e274c01c89d913b6273405789cb07aa02c44eb94750159029e05380b38ca2498a053c9d9139202bc05880a713ad02be05989cd016a274c4e480af0162275c4ed9293220e1a0c2b5856d2c02273a05ac749008902ce4ec803905ba274a058c9db0162031c062848913a502c605a89cb018e122405980b0818f2764a3e803913a502d605a947d13a502c605889d4818b00e44ec80c70aca0312063c039116e2762062c5d1139a1ccc4e483d3265627548f88320816b00e411489d88167274c01c89d90e0a00e47ad89d88163274c4e489cd07aa56fc41e880b106202c44e8851b20ea167442c84250ad650244e740b193a600e439389d8808700e402189d8815b3c8c4ea4039808a264c33a8889060e084401c89d7101a276c79a8863015a273c66585bd139a272c1ea930f24b6005426740ad860e084401c89d7101a276c79a8863100a50ac1b9898f0ada27244e88a79110e273201cc307111200e41e289da807302c40568637008a3cd433a886310d221ac41b87fb0fda20c44e280b3139e00e44e586e7139102ce79a88611dc6218c40b856d2a664a344c7868313aa0d6c29f90d680733cd44308ee3007102c61838992815b27441f88992815737bc4c940439392010c381862f015602b44e595bf1e8e20dc28582e9015f47944e840ad81561c0c05689d12336555c4e640ad9112153a055d59713ad02a64e480a7815221a43ac80a6815318f499a89a707223c9c79a89da814f272c31e805f0d7202a405389c681530bdc12489b0814f18f444283970d5e0e444e8824b2669026633786a72959025e97588c2811b1bbc930407982de058a03ac91307c6237c3e94073abde1c0402cc6e10bc5015e3a484c0809f015c027805f049228ba02bc04f0e9228ba027cb4d009e2d1402b862d00022cc428983d30e3e218c402930f0cae44945924057a5ae2d32027cb4d25ae0004598850f169a1c7c435883110c620143668b250c5a4c341e984a92bb6195a026c4ab0c65) (ReplayFast.packedGroup 6 0x1b9c2d28093260e077c97d40958ba201a400b83d1119a02dc541408f80320c1c0458009011e2a2c53d8a5f15422a8c37d85190e3621ac4188f4921fe26e2047cf8701170024045802d265a1744537863b0271022e2e88a6f0116143caca408b81160024047836d00b1023e36a863b0032146480d83d10e3e2334431886910d620dc3fd87ed10620f3497e8445089a107c2d2847101ae010404a90e10801022e004830700321c5c61b808b011e309c53e8b73182e224c33a86fb0c76233438e8c3310c621a43fd8115088a282461a408f80120c1c0478c150c7608bc935408f8ba2302c366408b860e1c5c61b8009185200b460d863b24d501660348b1a809701a4915401d8aba0bd45128300803301a400e801906e20dac579401d80b2007418382a5108a24cc025810510d620c443487ed10c61fec41b837104220a941b5864b0dce2b82025c01d060e0dc402c82a5108a24cc025836b15ce15b442285650dee1bc489d8aef0eba2b82025c01d060e01642b2821100324084025405980d2022c152821112663d4c287805881171c5c00c8307054a0dbc61b8069260e2be457a86f70c7649dc38c4019803200760348ade803303942e8830704220064109871e80330c1c1b880692a9600647e488ff0789006603483071cf21a0c1b88717003204b44348759055a1ada00cc80d060d00169dc955522024c040fb808b0e124ee4aaa9101260207dc04580e30cde42fc18a839702a600140478a3b06fe006445c8f21003a0a2a047c28504fe20cc50f8f751f69022e33788ab08663be43c8839518ae468c84784510cd1001688081f7260255549dc866f02a6001445584331df21e441ca815d18ae0bbc94b8e8f0cd10016980837d220207dc33790bf2aaa4ee418a839702a605744198a1f216e44ec7488dfb034a066c0028e85011e31442578693021e2974045415d8de214d450f8d74818303e40774091811e024406080c32ae905660548369012d045e7ee82c8806300c433a85cf053e045a08cc0910659045e3338e3d0cd503a658e836917ad022e2e685c10b9e00cc795901d122a572203fca370159007613d83ab04fe09dc00e912b041207dc51d83a5044a01fc0458177054e3ae446b88c70a3a220a03fc2ef069603a41a88ac120ca141a00ec01d00fe09ec1d580e9074a0bbc0e78edf212d01fe00e811704f6046413683ab01d215a422381f701a23dd403f81b100362e94a3241439a221cc20a0c1a7075504662b9849c803b046400e827b20120eaa08cc27b1d59045e798827b0755042e05d8fde81970f3c24840b197de40a2057c36d01dd02ae04b8707015627cc065810b13f21bf408c850b022e004405789ed0ada20a2057c0b113d227cc05789f50cf253bc04b40cb816227a434189f3012e02bc4fa86791f7627cc05789f5012e1b1c39140b193e602bc4fa81190a16045c008809702821a0c056814313e241d4adf8425107a02c406541438c9a02620a0c1170022042c4fc89f30dfa046428581410ad620a20a0c097015a11044f980af13ea032c212907513e219342ac40cb8232025c29389eb022e004408589f9015a4f94a0489ec815f046428581170022042c4fc80af0d0a032c7bb81df07360dcc1d389e48233025c7a38707012d045e0ae80970a5615ca085c10b0022045c04b410b812e565c0a089f5012e1c0c05786ed0cea3bcc92d90bf13d227b44f580ad09564de41e7850d0ad61324a698740816320c49b540af812e1c1c057936f13e102be05589f30c5e02b2055d32b012f27dc0ac89f1012e18a405589f501321a3c4f98635015902ae4fb809702b227c431889f300d23a04058409782b227c404b814313f204644348759015a057c4fa86b50a861a0c4f987110d9e222c4fb814313f2025c4f48119015a057c4fa88690eb205644f886b50d063b440b180110a8627cc38885c100be1bbc44784b9285a0234701869502160cec12080af0155058e43487590d721464911824a82bf0564a3e89f082bb01a44c94119828627e479a89f6812f05644f889f7023202b431e863513ea025c4f9411982b227c42e0811913d619f40a189f913ee3cd40ae8011009a09d44f6415d82b2164c4f8411982b227c44fb814313f21bdc1f18545096215940818119002202b490988611dc642ec84e89ed0ada1d7432789f482b301a44fb815d028627e4054837113663cd4431815913d219744f589f7028627e40ae8f3510d620c443487ed10c61fec41b888700221b9c0564159932627dc0ae814313f202a41b889b30dee223c2b481590de2012c443913b015a27b40088fd513e905662e8888f04a5050e4fb8069028605644f8415d8c7602b20acc88f13260f14183414d84221c6a0a1c9f700d202a41b8899307ca26ca0a0c069016104fe75a8016815b279c05641398a2649aa097c6fb26cd046e066811a801b1064006402781e2009a096c04f16b1047e10b82608237033c6f14119a166287a08bc52b1e3504361b68c24820b084479a40fb81f630740f9896081f701a44cd40998132394207cc369002103be0708b47245a02cc5a2893307ca2d041838a4f01dd038691680b3168a0b0c49940b381662d0c99580e0816703ec5a080f9245a2d1c059830681f348b449980f910fa43bc1b9873916923c6c28586ed01f220244998675102a42fc08640fb9266)) (q (ReplayFast.packedGroup 6 0x48205ec5690ce60c94331812881170db406440838386015c05e8083011602e40e6c0691049020e05e81d10386268c04180b900d207320e8c1d100d202f4060850f0e1a0254435883110d21d6410880b900d24eb44b541d380d206920e8c0b90095069e28981a6839b0304412821124561b340d2c1a506da427a05ec0bd0386158c890844b01721c5c1229103039a19546bc41cd8ac602e4122912112b502f60e18069017a158c48b93ba817b23a400380bd1479070e05c826a81930dbc52340b98386015c0e182dd0172070c02f80c90e1a1bbc03481cd070219c42e08257077228b20e6c1c30e1a1d0c1d381f7040a0ce20e1c1c3070a55020e1c1c3060e06dc33a90ef0706073436f873d0cca3b7c102914a839b070c33a90ef0236407c1fd41cb96d22bac5f88be713e21bec95f41c380d2554c16083c482631d0c24c8e328173162c034921b060e04c40e181cb16be026e10280b923da19d4187809b022e00720e5c1c323da38cc72687470dc207ec19241c38876238cac341bf860e06de0348b5e826330847d694c905ba017c38686ef00d20ee432f86630ce21a840988337020e52720d8c55d2311011e35e80468357193c51d41a9944e0252090c12100bd069643a8ae2812b02540d28f2704223cd40348f87191d069604a8f87034a01a449941a584221c7c28c8095029b3e1c08ec0690d590256108871f012a04740348890812b053408e823b034a084438f850b01290536034811d029a1be41d441a78a3200b20d2c11d029a1be41088f35034e312c1b681a4834f0474108871f1e6a069c11d8438834b08440349352823b053437c81a9023a052c0d581b100d20e04ac783c5034a0dc446841b18352069a0d5c1a904221c7c79a87172aa64fda08ec1a904221c7c79a8717044201a408e83712aa626a20d4c2110e3e142c2b941a784221c7c79a9356834b08441aa871e83471b643778a10806700cc7cb41a18066328a0cfc03324a1066e0198f6c832f00cc16d41958066278a0c9c0331f1d06460198778831f00cc7c9418d80661d2a0c2c0330f050606019877a82e300cc42f416d80663df205bc0b71ae905965e1865d1789058e75390a71d6105061889281028242dc94d815c82bf0f4424d415980d24b2a09ecbf500d22cf209bc0e50279043e59c836917e104160348bb4817b02ec05e8c5c8203044c369400f8ace003a072c3710d2d038611f8271053e493a06bc069167d02de00a8d1080ab015409b403f82c200fc0de8dd506de3f6a05ac47f0679026685a80ed05f902562b1806927761382044c0b5012d021605a80aa81071a443278098810319cc21884810cc900ce040806901c200ca040c36d006702dc0408033012a020c1838105101a0592041c08301ad02060878095006602dc041899f060e04144d680810789020e034810f0106240404a805711a5020e04280b7012a193ca6c80570106022410881030bf63bfc7869015103653e407240898c9e025402b808107ce0402041c64f012a0224041837500be41f422790151c01043e04a8033021e053438d863d14de0254019810f0e3618f4318881b00d2239c74088bc821f025405b86fb0dee1be440d810f02b201a4aa5890a82b301a446c410f812a1bec1b4890d06d202dc04a86f910361bdcaa58940810b025405b8085060e01a408788f910024582087c095016e0214183810f012a015c75d408580d200cc04a8105010a058a080c033012a02dc18a85fb1042090a042cc21016d00ce43188170ff602dc04a8085011200cc1838159054a232403480d702be42fc8b1836902010596034816392160da44a0415982b201a44578369116905661b880691cf9040647790e911e500ce04a80b702c600cc043c3f1003100ce05b8163010e218c0b18095042200cc7c38369012a205c3fd80850112020c49190e9124e157408080110892143c0ac892082030da40448085102e43a4493809527ae001c36d86d9128229fc32e89208067218c0b18837006602541088817010202140448f8711de43a4479816527ae001c36d86d9121656942be8a7f061e23ac8f08abd020105960448085102e23bc87488f30aba1fec04a808301de112428788eb02b3448c052843707924342080c0950e2e0562019c095042202040428089010653748568f61047e08c441385d9103616dc0198e43033a37e2019c7130de604048b78032810f17440428083010e22d41b488af29ba42b47b0869f1bda067471d416381c6035a0afc74921e2248206bc06901ad043e1b4892e812b02540874139822600b209bc4552265043e0348ec711c203861b388dc81af24bc1b488f8816f24641b4806911c1025604a80b703e63b149f74095812a0384087893b012a0384087836901ad043e03491b9021e04dc09c912b06d2149c4914139a256149c4774137826e04e440a88ea827344ac2858089010a3d0c1e788e6826f022404290e91032201c9b483691119043e4798369124d038604a8997130644ac28581f30a4e46e4070802d113a044c7aa4095812a02da072c089010637fc6f540b780d202dc48240d780d2241205bc3691275025637680691d8a496a047c08b0de2159c8818307026e023c183808b14b2174437d8095203629ba04ac56b060e174404a8a6f0ace18ec1e885190e36218c434886b106e1fec3f68831089a) (q (ReplayFast.packedGroup 6 0x36046d080dd05a200ec0e48017003e3674051810d1e1a364a00fc0551ad233bc0058d4b05a216cc69b801f227213bc6cc8d2508e205c200fcd3719de002c6a5803b1b26007c06140a3882611d40c8405d893a002c02a86ef0dda1cac02e82c901ce118c00b84a50caa11f4069405d80ba1b5c00687450dde1b64376872b2ace083422780170caa1a8c069407780aa037406a8cf880bb1104006800b00aa1bbc376846d08fa005c32a80bf19de35a46a58d811b4200dc06c82af00c20b440e48870801b3c6402a80ad1ad233bc0058d4b01ba360402e8d89014634dc061800d0ed21d54075828c801b01dc00684eb01e503ae02a8d691b0238d414d91811ab5030e0dd80551ad20b4406e8d9300e601dc0c8876908ee11bc3aa8da31b3238d43318d5a815b1bbc3768654814703ac672804919b5017637786ed1e1a19540058d4b1b02364c78c801f99de00ec02a8d6905a234dc0dd801f08de36644bb95391a11007e67780551ad203740c88193082602b2005c00b19c235bc02e801f04f235e450980c2803f002c6b78ce100c201546ae80dd0dde1bc43798003059e0a4480385a3029e005c92e8d710882113c0908413003e35cc01b8d75054a11bc3a7850110e234c40f08872801733840058d790836005a005cce1007a04740a386ef0dda09e4001814f08fa005c32a84191aea17cc67080551aba03746bd86d70dba13ac27787411aee0e2468e8479038e002c0cd821b1ada01ac0518d56828f047402a8397075603c46ae8ce11af6051c6bc814f08fa005c2528419123d053e37786d90dae1bb4afe414781ba1cbc0a3411d823a33846b8814d881e005a08ec0550dde1bb409f82910c32047209fc6ef0dda15fa090cd6f08c633ea039c071019a01ca086c41d08323622079cd8508363672075c03d0076350205fc0bf202a034c066c0cd1b2a339a066c40d082a339205fcd091a02105466b40ad8e5a1cac3798cef1a6e36740b0815b0f5601e469240558dae1b7402a80bf06a6033405f80eb0db21b5c0568ce100520a1c31140ad80aa02b41d080cd029602fc07586d90dae043427780f30c45043669886ed1aea059c04440f3815a01541be80cd029e02fc07586d909de4b6c35f814c819b02fc02a86d70dba0d5a05fc05504de03aa035c13f1a39015605680eb0dde1bc4079831302ca015413e8ce11af205dc05f8ff3019a10148d780172a2207f420d806b1add033602a827d1af2059467080c39ae2105400b40bf8dae1cac42b4055815a0c0c0758055018603340904055815a261c07980ad017e043405f8165015a0c4c1818055035616640fe8d79050634f467083a71a6242ac2b741ab8dda057202ac0f32bba03ac056862902ca0c240fe872d0de21cac379828f231201540ff4165815a0c4c07980eb0db21b5c376827b050e188c6bc840702ee3a0c0b2886702ba3dd4a38416582ee043608695dc81e70c54056c6f3015a0c3464240ad82ca03ac37786d90dda02b48aa8615035609f40798ecb024242f496d9495009a40ba0d5c0ad01d618548aa86d90dae03cc7659427063502b60b280eb015a255c0d581cf03aa0d94a8841ab85fe415c15e8392815b0bfc18580eb0356558c2ca8177015a0a0c6bc41ab82ca35b437786ed0de201345b68925002e0fac1e98d6e82cb05940a780eb0dba0e220b2c6d70dba059417282e306a505960b280eb0e5a1b7437886f30c9209bc31093a727760c5a0b2c0eb04de053639686ef0de21cac0798121018600ac25041218db21b5c765855481d71bbc37680eb0caa048209fcce102b634c2090c0eb0dde1bb408eccc91af10436396852d041d03ae0868287061a1bbc379831501d6307c6bc40eb81d60c54376873f061a000c6bc85f71c3635ea014c6f1005213bc05b410d8d8e03ac18680170dde1bc4379828f1af2338400f841b082a42d492e8e9e81f7016c3dc40eb84f609f400b8ce11af2106c20a8d6f1e1a35c2056c72b058e4552026c62b1ad900be1289488802f005c995802f121e00bc0f98a98805f00bc07580691632043401780eb03e60952017c1210c5a013400b86ed015a00bc89581f30a1603ec92d8517161903ee08e802f0ca6005c895850b015a1bf402686ed06d2496c9328bc6815b02b408e80170dda01a49eb80ee815b02b408e80172a060db460d40ad815a005c08e8b7501f502b600b912b024214ac08e813f015a315209fc953002d02b631681f30166005c895850b2372149c056802d02264642090c017023a01a416192d281d704fc00b404d81d60134034910c809b0cbc02640eb83e6013200bc069002e013633a86ac802f00bc00b8563023a048489080fb07e20c1a017c06925a5005e03492d3023a04840eb811d029a005c0d5862d00d2048418381a9012a00bc34d8390805f21a43ac8863102e20140908637029a0474026836902ca2f145e6802f01d62f1a026c8690eb2048431b814d00d2005c37b80ef16162c4c55685c7161201340758b0c83570a9403480170e6604840d580fb060e084404a81d110c6070c1b480ef16161b34584401783b2174400b806904a9076609080690d5a075e02b80fa83a315a40908095042219bc7a08ef50e62074418894a302b9074654d8a8d152229fc0268a8e8387059457041298ad244441f1824f047a21ec5bf412197a201a452240c9849e) (ReplayFast.packedGroup 6 0x2b0c2d4929d092500f637786f110fd00de00b80370146005c01d80730de2004c00580550dda35846c185a901ba1af429a8d8b09da054c16984771a3e3e546948d1f00aa358400586bd1b160b4c22086b1007a35040b88fa51a66066467f403d80161af40a98013007a33fc0cc819d02fd00f6220872d0dde1cac37980930a0211ac1528dcf0a92154c09240378882004c02a86ef0dda1bc437980371b1e358c2d484630a6a34040a98501054a0abc45f8d42806f002c24a86f10dde1cac396802b002e105401b846300261bb437885350dde404c396803d28aa4fa201ec46300ee113c37686f10a6a054c00984ed0dde1cac396802b0882002c29b858d15820b2c01e92951a0500f603b815300c211bc94787f50fee1d940c290930d4a33cc0bc81b919e900de22080130016015436b86db1aca367424a844f08c603746cb8d05006e00f42828f050a6e0ffc947403d80161af46cf801308fe1b5c37686f1010604c40238743220a19246a985fd0e7d00ee87680648027004c6988d77007a338400586ef0de2005c01d805b092a0fac6b7840f09de35c202dc017037a01546ae80dd00c21cb437786ed0de21cac0ae816f09de052418281431ae2103c6b783eb089e11040908ac11ae622b416591ad0ed900ee00b801319c21cb437786ed0de235d42da8419082605746b78d7101f60622009c00b19c200f401d80551aba1bbc37888111aea005c20c8413083a35bc6b8801f07d6401c2208495024234f400981f8807701541d586ef0dda1bc400b803b02ba12542d983eb00b635d201dc05507561cb4395803b02e6050c00a8d74807b1b5c36d8503002e338402e841b007a002c6bb80550dda1bc468e8d5d1af2071c35e8d7b05a611e4033815312ce01aa033c0551aba03740c9405d89a6338402a872d0dde1bc43958d1d1aba35bc4b283b507d6497467d91c9088234f40a182af0ebd016e20c8d6e807f084404a87ef084500ee02a816b0755002e0058629007d003637786ed1992186402086d90e5603546c6400b801a002c02a86ef0dda005c01d80670caa17cc02d8cdf19d6336c02e8ce50816339c23e860b0c2233c466e955b0ea61ebc66b87f301ce3bc425080cf19d1017666d8ceb00aa337c00b872d0dde1bb4378872b07d6118c220802b0592335c02e82af09aa123c24b89c10ee2467c3d880d12ab60bbc66e405b801600ec00b80bb015a351c20c8d411426016c4c440ad8dde1bb4005803b00ce015432a85f30176184430580d3015a284c4b2805b002a02fc68740ad802e00ec37786ed0016019c32a85f30176182c30880d308321b6439580c3015a0356778866481a711f402a8d651b3e354c08f87530f5e34143f980e71de225942508d971b0a033e22095728177005c06980d51ae9019e6778d4b1b3a007c06a403b8016015437786ed2bbe033c05d80670ad6003467080410016015406c83ab051234f46988d5d217235ec51182ef0076036c0de82d30b0a36a4035819281b301546b48d4b1a6e4c146d184ef05a611e40b88d24819f02ec006800b00aa12045bb905c8177019c2b5800b00aa1bbc36b86ed0e820a4c5bb865480cf0034670800b0dda1bc437980d90176019c04180cf08fe11a42d48535094a26dc04f9308819f005c02a86ef0dae1bb43788da11a921d046b38655027e18342f98d911aaa103c3a98d872622341a05dc00d0016015437786ed0176033c17582ef094a0a342d486551a92359c6aa8d590be6211a06cc00b00aa0a4c511828880cf010402a83ab1aee07741c940418dda1bc42d980eb02e614d2006cce1001a00fe00580550525003601f8041001a002c02a806701b203ac0bf90b900f103ae0788f190b66129423e84d281b31bb437880d90b663c7a06cc0552172015400b807902a62ddc051805501d6358c06c8d8281d701540758d5f1a5e35ac68d847705be05c2075c0611f521d8406c8d7d1a66362c23b819681b31bbc37883eb08c63ea43b1876f0076405c67e90cd19e901e637686f10a6a16a426940678dde1bb400b803f008200342f980550e5a1bc437980790a6a16cc2778067265203f49c681af292e288c06c840f015a358206cc0551ac635fc69a95391a01019e02084ef002e019c051c40f1ae1019e02086ed0de201e429a85b300ce35ba03cc017007e00ec020800d001601540a9817302de42e45bb80671ae2103c6be8d611b1634cc0dd81a080cf1bbc37883eb08c6226a01fc041001a002c02a86ef0de21bcc69d8d4b1a7e0b4400b80671a86103c6a083eb089e118c6a28cf708de028c68c80791a1600fc0a981731c1206ec696403f8dda1bc429a84ed0b66352401f8d2c8147015469d82d10dde1bcc0e2825f1c125644685406780aa34ec06e86ed0de2184469c84ef1a321e540ad815312ce34b2020c0a30016005c0698d75002e002c02a86ef0de2035466f8ce319ce0b44033840b19ca0fac2278463088233a466b846f0082036415788710376072466c8f1919d9035600b80550dde1bb4378872b0832104c6c18d6307d6118c22082c91a020abc28081531381034e66d8d430826351a061c05519be10646b040a38146003205fcd0d0ea63772056cd4f0ea633fa051c055001642e202ec0170de2069c119401f8e5a1cac00b810d1426016c00a87aa801b002c02a800d00ba02b46778d691a96)))) (q (q (ReplayFast.packedGroup 6 0x10c02383bf131d011e014803d011e010400c8007071a010c2928e9a8087002c9ee837127ae298a020c0170052006402583d30a26023c01e8007008218ec00483eb155a30bc003838d03823a5a020c6f70df62dea01ec017005218ec00c800f007a020c025851314f2202c4359213232e2dea01ec029011e005c00c8717007a04d409981230256002402080430ba614943fc89e11912418468a85cd0e2219b4ae940438a3e26d2020c00b00524f5c047403d805247440474029839a00660f9830700322d7a00fcf5913b9006600f8bcb060e0c2400c80351cb64b540148369002202940f98f5910d620c421385a5001e077c7c381b08033005c00f8bcb01720c1c1cb80191746330c4d28ca70df6146438e8863100a00f40a993b119a218f4125403d994e005c51c80cb1f0e32e200cc00b003e2f2c18386f7007a19ec9d8925b25aa003c00c8a2b257e3e1c016403d9796127201bc59d0b4a07940de816c8057227c50d824b145500a605c830712b1007e00581f3002e007c0df93d7060e2d3456b86fb00524a9c184886b106202cc2d281df075500a647d851f0a32144c05480ef07ea2cb200fc1f3060e21e400b81f3060e007c0778315005202e400c8b50803f005c0f9830715ae007c24a8b208053147c28c80a923c203ba00fc00b0cf60c54a51925b0152003c28f8ee110c620147c3935f16590066005867b084e496c007c00f00320412007c00f0052110400f849c801f479400740298052003c2b4885b03e604da014c1f301d1007e8f8800e80330db40ac401380d2010a007c013001e01a49658afa80274b14007c0690032043c09e8307003e003c5e58fb70e76129c741848f0e01003e09e801900d2003c0728012801f01a400780ef00d2007c09e8307012a21ac41888690fda218c3fd88370422006405c80d7005600a458e402b861201a47c38253014a080404e94ce801f007c09e8307012a218c41b8211003201a401582310472091c1b4921d002204440078bd722be3e1c1008252801f1b342ed8be30792003a015c309027a0c1c04a886b106221a43f688630ff620dc10880b901ae396c1b4801117ae00a63738016803f01a447a83691251006609e83e500d204da00ac3d3002d004e5258019167100360348b508017005c00680130016015437786f11af6357416980151ae210442058d791ade007c14283eb0d6234f42208fa50241005600580ed0056005c006801508fa35bc20b8d79050a34f4005800d082e35e413f8003042e054c28580130db21b5c39586db0052347428181451ada0774628866680570034285800b112a02da006c01300160154395800d00561b241428d7502ea09fc6bd800309de00dc2fe8d7080570034005872d1aea05d47ba9517008206ca006cd75001a004c00580550e5600ac364803b81da553a015c03b001a002c39686dd003e545ca57807902a605f413f9101274e00f437886ef00a2002c395872d0056004c07681ad016a0b2c02380b101ea35ec68e8d732b5634c2023c38d0dde1bb4026403d88aa06ca00fc013003d00ee275800d807a012401d800b008e060c00980550e561b2437786d90dae1bb46bc8cc90c3a003430f403d80260154395803b0d92002c39686ef0dda35d46bc8d1d2a2e010403f814302aa34c201dc00b007a00ec04c84d28077002c1428049007634f2024c00b02f635d201dc00b0076011e0be8d748077002c03d80470076054c13f801700a2004c396872b1af634746bb8d6f0286000c69882d300c6071c23c804901ee085c06f8195030206343c483ca808f002c39680471e4206ca028c0551ab9011e37786ed007a1954358801300aa367c6b28d231b363414169847900c6071c3e1403d8be6002c142801300aa09fc01b807b1aea34f46bd8d1d1aee35740018f2108f2071c0cf8d30806f002c02a8f751a7a3574001875319f5007e00586d70dda09fc0d140138026002c00f8d79004f03b424091e8803f004c376815d002e002c39686ef0de21cac00f8d71082210346ba8d6f2a2e40cc0ba83eb028634c468e84410242384c86d88ac803f004c376815d002e002c396872b091600546b784171aea545c275817d02ea03b40a18d771a62347424f8e1308821e3c3f9876f115a33ec22a8d73076213d200ac00b0dde1bc456340138902002c076801300aa357437786ed09420054142813f0caa34f46b8827f0be6000c3a9955b19f604843db8ef1075e1facab28d72802b1bc4377872b0e5a002c0768481002612840158441002e166436c86d70dda35e466480151ade0484028900b1426054c6b8862308220bc46ba80d12a2e01040da81430bfe34c200ac6ed00261bbc6bc8cc9001603b400b8055081a105c6b88d750c3214b49e040138dde1bb437886bd092a005c6bc83eb1ade1a3c10e400b802600dc00b8ce1083232d40054013806e142c37886ed0026005c6708413008e287c00a8027030d005601b801719c2107436b850b0de21b6c0098413008e141400f847f002a106402a803d1a26343c2318f0b200e52fc2f980bf131900f601b801719c2004c209804708321b5c28586f10dda1b6c28286f3222a0dc4555803d1429011e27d8d70807b01543958053246900de01b8ce080771bbc3789310806f004c01b84eb1ae900de00b80130ad61bbc37686f1006e0fac066803b007a) (ReplayFast.packedGroup 6 0x21ac41880450b4a16745af842703be15ac184800f003a08e417a40458006073201cc069000601445af4037810600dc9d88069000a00e201bc069000600dca3e8aea806f01a4001836715fe015c1b58a42805f1c5c04b83690089006687f8036801326ec007400380123e1c001400980121744000400980ca084402480590012006455e80670155006600c806503a5006602c804900ca00241088083005e2f745f0801904621bdc8ce8016803302544318003215a0062017c0030cea1b34026801080130024024805900d2025443180030e2e0da40968019979603049088016801300241b38083009201641088065185e2af40338a068013012402c821100ca002455e806702ad00260418049000619d4048806506ce000c61681a91856069438985c7064600bc00c80e100110166035806517aa0da402c406b812a21a43ac8211009201a47b4800324561ad435c82d30d060e5c03588630ff60a9433a90d7084a1124971844480d701a45f4804900d2020c7b481a927f50126035809510c6201400b8049001e29e402540498092000a035c01700060254431821100ca01a40358231098a057c1b48c8280d70c4433d82c927622f2c0a040658066000a009c09510c23b8c108838f1ec649a43418064800709ac0018069000a01ac9d8801280d7011c038836904d60c1c03583f10422299c467801080e312dc00140478ad2011a001c06b000601a4a86403f8a9a003a001c03f000609ac05c806b060e06a41b48a76800709ac183809510d21d6410886b50d0601ac35c82d3007e2e14135830707e201ac04a88690fda084419f83970e2609bc2e394df0006189c13183f7002e1ec43e382f901ba108421183c907a60f4428588410a32383c550403f84d60c1c03480b900d60254434875904220cfc1cb8a5703522944389826f00060fc42e389330d6a1ae434186890c4e098c1fb87b1002e1f1c28c82f901ba00fa035c26b010e0c1a033c49d029614b466a807d0941019645d800e80c70f3c00b4061980e0da403040498cf60122030c069169d00963408561004901767528ea10a7238fa02dd3e5002d01568838016806f167435a86b908f20b4c01b40538a22044c298400b80161142028c00b27ad0126005925a808f002c81e404380163c72019c00b1de500b600582268053002c794402580161cc200cc00b0dd5002600586e5024d001e01080090032001c0be91bc800f001c004802100321c7c43487ed00e2005c21191bd02ea05ec2b881110502054c0c18277000600ec1428ebd1c62395c7498475037a03dc06f82cf031d006602080090462000400b802500323ae42f28dc5005200cc088802d0b2640ba019c00b00423c440c4402d80161c7c43180432c0e012a014c0170002002475c85e51b8a36f423e802102a6001c24e84a50882039c6fd83710a010066012802102a601040048231000e0064014886310d2218443587cd0eb21f3c41880490b0e0144016836d009600cc18f8047027605cc89e812e806700cc5c840518016431a024c0250092013600593d480930fdc020800701060064014886b106221a441f88630f9a00840048231000200b427784e7008e1b4418e831f011a2e445ca8601171d011e199811121ee05fa00cc0250042002411880070002005c023871f10c620140218111009201341e484c9003212a4007849d08be113c5d2854d20463e02026c0170bd2058c2e185bf2169012600080090bbe011c38f886b1062008403480f90b4a002c08881df02fe041ca0540478a5a0082012c67100010086020800900d2000438b80170042269c12480248043010404180090462001c03480010e2e005c010863d008e04b2010c041001208c40348001004209247a9808300921bdc37d8a6080930da438b8101012d011e5d58249183204041b889be804301040418009000e01a40008717002e04b438f88630ff609240268021008e295c5948add079e113437d9164808f008438b800700d204b438f88630ff6000400b805100921a0c3428ed116461094023404980d2001c0244051800219c42e08009000e010404189730969008638b800700d204b438f88690eb201040418001002e2b4c59a86fb0042150c34186a9165d01360008069001201041248f530ad200042c98069008200240008717000e04b438f886b106221a43ac80ef22f61ad40ef868323123bc476840498e2e04b43ab871e808f0f3c222404389961b4a020c041000e127400091d90ba60f841f480430a4a3242021c001001217944654041800201d400385450c8a0f8c46f87d3010219f409484351b6e100caee80bd2acd00f66478b8326622bb2004c009001e000402f885107921704063874906ea01a400b80191ea500a60418f3511461c6a00cc5130eb60fba004c0010b82031c0418e5100be1d24003843724822e9c11584b90016497c302835e800f51f4000c069000200640148017000e002c04793d70b761bec004808b15f218ec8b940018052002400c800700023e1c9814001802e00a431d8041007a3cd4431883710c21f3c43487590ff61bdc00c8007011e158c1e888cd2a52176c2db86d100160db489d8001109219d48c9844d0b760e643a98342808300a4793808e807b00647c39306800f00a40478019007a001c0349401002e00a431d803d011e010400c8009000e)) (q (ReplayFast.packedGroup 6 0x1dc285806900b6127402a805f0a29003601b800d00f201bc02c800f00ee01a424e95dd002e00ac03d95c9204613940168289005200646d3807700ea021200cc033068d005e02c803b004e4122001c045006e01a42b48002801b00641b68017003200dc03b806916a2003403a80a8801b00342dc803500ee142c0348045166a00542eb883921fd005e00c800f006e00f4018805900f218a41b680770a1601a40778b53169602a401f8b2f002a448c41580170b4900c600c800f006100f600c800f00d20d8402280690032003c01b869d00d21f4403c862900d2054c03b850b002a0db4077807f0b4a448c4154019801e00dc034807100fa006424e803315d90066022802f00ee01d4285806900ba006402880410086044c012401980d2011400c805306d200f200cc02f00d20054040801900a9020601785b900f218a403b850b02260dc401295c3009600cc035405d805e01740308063002a006693a810b0d06020a001c081014a09a48c48002802700640094017802e0054891839f2419007e00f8150800347c4000401d803a0ea2041c01d0f5a0002040c01d0b2d01fe00e826680fb3d6c000407b803a413203cd287000101de895800080eb14bc00040738a560002038c707000101be381800080db007461e406b803a30b2033c01d1889019600e8c3a80c700744ff4061803a280a02ec01d140d016e00e8b0080ab00745814053803a2bfa028c01d160d013e00e8a00809b0074624404b803a2a12024c01d187d010e00e8c4c80830074623403f8a66000201ec01d177100e600a9474806f4794000403580d20074621402f803a012a015c0010e06046c9914025802a1342011c651000100869318000803b007402380370939007e8dc8000803b4ec40008045225600dc41940198ada0092009c0010e0e15ac2b68509005644e401f4011827203ba007d32b00010016002805c800f53cc0004005831605340274001808a01a40208001002600cc01c4001800200e4197803300810006002805100aa2f2c1b480110032008400e80010e923a04454801f0092028400b80430a2a00ac012856b007e001c026400180aa0144184800129460222000c00100aa0da400e800f003e0f540288bcb00420044029851124f600ac40488050ffe20ac222859d084a15ac01e400f80aa0da400c8051065e094c1848e5b048e1a0405281170ad2080401a915f07460d94a6d80ff1f0600bc08c800f1b6e008c01f4055865e010201cc03900a22f2c02c849c809f3abc72085391d55004e0348012808b01a4114805a808715b40319376806f01a48f28036807b009401f403980d2010201bcbcb008100c60348360800b01a400240178a1a005a017c5371dd1003e25f800e8057157400740258972003a002c005009d004e00980050259004e0098037000200f40078025007201145e580ef0ada3cf433a80310092005c31c802f27ca0454341802b105e435c036859d0a163162012c03d001e00dc0008013004a03bc2b6805b00aa00aa01ec03d0072156c021403d807a1104030804500ca1a0caac8675053a435c74c843b179615749f18dcf0135018601c80370002004c024868500c1019601b800100c300bc00b4037802600dc0028045025a2f2c74080491f0e44545e580ef1f0e00f428a856b28123fb445480a1009b44c48ad4037801e19fc0098037009a03ba02fc56b0ada002202dcf87008100de3a4803900b63e1c015402f8c72004c35a884f0ff60f44343823100be00bc01b830912ea3faa017c377005d017e31c8fd70d96213202bc70900ad0166acb8056805b00b4126405780d20016002804480a301a40224005a76207cc002808880030004030404f800201ba024c0010e7d0116000832a80830004246403d8002241a01cc001164d00de0008b04805f0004578402b80022cca010c0011825007e0008bde803b00045f64019800224f2009c00116b900363178016800f3fb400740038d02029472d809f061a05a2000c00300ae00041354003808a00060018001000e06da000c0b90002003404a88690eb2001ca3e810900d200f2006c0070dc500060208000800f3e1c000c00700ae0114000800700d20c240068681058a094a006c0030002004c1a68397003a007c1088095001a00ac51a400d803e004c00e800d000600041a68007054a0254435883110d21d641088003002224b400c8c04803f004c001808300020d3400f886b106201a438b80c1004215d42ce400d86d20032010c001001a01a40018369039500760008069000a00ba009cbcb000d00060038057001a0db41b4801d02a6001c041800300420c246f293b104020e8c1b98001042230240088c05125a1bdc009850f014e2f6a010c00d06da0da40018bb8803b0034001836917ce015c003c0390e2e00745558021000e012419f800d25ea4ec40278c188043012419f8020803b0dc40064007806e012437d800d0e3a007419f8863100a001c08183c910b21bd4007404f802e18f40034049801a198400e80e3133900e6357801d801a000c34c400d80d2020c00e800d00ae323a00ec00d00ae01a47a9801d0d5e003201bc513002d00760068069006e03bc00e800f007215ac33885c101920c0411e89bb00bd00e6034804f01de1bdc3ae8016803b143c213400d810601a40018799001a00e4077850f1eb2) (q (ReplayFast.packedGroup 3 0x5d403995dd1e02006c00f40038006001e0118020800701dc03a8045005e000c038807d001a003c003804f00c600e4030400780d20314001c03700d2000c057800700060034038807d008a003c03b850b00d2079c009859f1056201400a8515171e2e7c0088ad8802b01dc285806917222b6c5d08011802a49ea003c003001a003c03b850b0dfe0de400381e700264542003c00300d200dc057400380e201f401b8045001e01dc2858069005e000c0368065002200940244003808a00bc01b800d00e201f400780770a16005c08980130032001c026806706e216e402595c3000601aa00cc0770a1601a428a801c802f) (ReplayFast.packedGroup 1 0x1b8001008e015c24e4001800201dc003800300ea512c27684ef00e60114006800f02a2404c24e800900160012007c07700e65772006c00300ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33586 : (runProg 6 (evenMask 217) (s33586,get4 s33586 0) p33586).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h64 h78 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33586 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3677,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u78 Z796 78),Z4833,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1791 u43 43),(R Z5571 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2634,Z7025,Z2634,Z2634⟩⟩,⟨⟨Z194,Z3895,Z194,Z194⟩,⟨(R u84 Z1008 84),Z5241,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5691 u100 100),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z2818 126),Z7641,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4303,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,Z5347,Z1210,Z1210⟩,⟨(R u107 Z2237 107),Z6074,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u57 Z3033 57)⟩,⟨⟨Z594,Z4587,Z594,Z594⟩,⟨Z1586,(R Z5446 u100 100),Z1586,Z1586⟩,⟨(R u107 Z2433 107),Z6594,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3753,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4862,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1841 u40 40),(R Z5595 u100 100),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2662,Z7170,Z2662,Z2662⟩⟩,⟨⟨(R u78 Z290 78),Z4026,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u117 Z1062 117),Z5261,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u104 (R Z2079 u100 100) 104),Z5736,(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u117 Z2862 117),(R (R Z7742 u28 28) u92 92),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4379 u93 93),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1248 57),Z5367,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u43 43),Z6206,(R Z2264 u43 43),(R Z2264 u43 43)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u78 Z687 78),Z4684,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1640,Z5496,Z1640,Z1640⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6702,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R Z5194 u93 93),Z897,Z897⟩,⟨Z1924,Z5636,Z1924,Z1924⟩,⟨Z2693,(R (R Z7355 u28 28) u92 92),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z325 71),Z4213,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),Z5300,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z5841,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u104 Z2914 104),Z7774,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4419 u93 93),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1358,Z5397,Z1358,Z1358⟩,⟨(R (R Z2320 u46 46) u61 61),Z6370,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u7 Z719 7),Z4782,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1701 65),(R Z5520 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6846 u28 28) u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3858,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z5221,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 Z1962 104),(R Z5664 u100 100),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u117 Z2758 117),(R (R Z7529 u28 28) u92 92),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4263,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R (R Z5328 u93 93) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,(R (R Z5990 u28 28) u92 92),Z2187,Z2187⟩,(R u121 Z2956 121)⟩,⟨⟨Z557,(R Z4492 u100 100),Z557,Z557⟩,⟨Z1461,(R (R Z5419 u93 93) u100 100),Z1461,Z1461⟩,⟨(R u126 Z2388 126),Z6502,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3351⟩,⟨⟨Z764,(R Z4801 u100 100),Z764,Z764⟩,⟨Z1746,(R Z5541 u93 93),Z1746,Z1746⟩,⟨Z2596,(R (R Z6936 u28 28) u92 92),Z2596,Z2596⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3712,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z800 78),(R Z4838 u100 100),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1814 u100 100),(R Z5576 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2644,(R (R Z7129 u28 28) u92 92),Z2644,Z2644⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3988,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5246,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u71 Z2021 71),(R Z5696 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2834,Z7665,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z428 65),Z4309,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1219 84),(R Z5352 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2241 107),Z6094,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z598 u92 92),Z4640,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1598,(R Z5452 u100 100),Z1598,Z1598⟩,⟨(R u107 Z2438 107),Z6622,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3758,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4867,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z5601,Z1893,Z1893⟩,⟨Z2666,(R (R Z7249 u28 28) u92 92),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z304 7),Z4040,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,Z5267,Z1079,Z1079⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨(R u117 Z2866 117),(R (R Z7747 u28 28) u92 92),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4392 u93 93),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u121 Z1276 121),Z5372,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2272 107),Z6262,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u78 Z696 78),Z4700,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5502,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u104 Z2485 104),Z6741,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z5198,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5644,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u84 Z2699 84),Z7393,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z329 71),Z4231,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1128 u94 94),Z5311,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5854,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2926 u128 128),Z7801,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u107 Z526 107),Z4429,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1379,Z5402,Z1379,Z1379⟩,⟨Z2336,Z6390,Z2336,Z2336⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z725 7),(R Z4787 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1712,(R (R Z5525 u93 93) u100 100),Z1712,Z1712⟩,⟨(R u121 Z2547 121),Z6860,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3862,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R Z5225 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1969,(R Z5669 u100 100),Z1969,Z1969⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7588 u28 28) u92 92),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4268 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),(R Z5333 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2219 107),Z6006,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z569 u28 28),(R Z4506 u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5425 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6526,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3357⟩,⟨⟨(R Z779 u14 14),(R Z4815 u93 93),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1758,(R Z5546 u93 93),Z1758,Z1758⟩,⟨Z2607,Z6964,Z2607,Z2607⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z804,(R Z4843 u100 100),Z804,Z804⟩,⟨Z1826,(R Z5585 u93 93),Z1826,Z1826⟩,⟨Z2649,Z7148,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4000,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5251 u100 100),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u104 Z2059 104),(R Z5705 u100 100),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u117 Z2853 117),(R (R Z7693 u28 28) u92 92),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z440,(R Z4322 u100 100),Z440,Z440⟩,⟨Z1223,(R Z5357 u100 100),Z1223,Z1223⟩,⟨Z2255,(R (R Z6130 u28 28) u92 92),Z2255,Z2255⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u78 Z629 78),Z4662,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1603 u93 93),Z5470,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2443,Z6642,Z2443,Z2443⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,Z4887,Z864,Z864⟩,⟨(R u117 Z1900 117),Z5610,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2671,(R (R Z7255 u28 28) u92 92),Z2671,Z2671⟩⟩,⟨⟨(R u7 Z315 7),Z4192,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1090 30),Z5274,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5773,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z2878,(R (R Z7752 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z483 78),(R Z4400 u93 93),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u30 Z1305 30),Z5379,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2281,(R (R Z6310 u28 28) u92 92),Z2281,Z2281⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4768,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R u1 Z1666 1),(R Z5510 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2495 104),(R (R Z6808 u28 28) u92 92),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3828,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z5203,Z907,Z907⟩,⟨(R u104 Z1952 104),(R Z5653 u100 100),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u84 Z2707 84),(R (R Z7446 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z333 71),Z4236,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1137 7),Z5316,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5861,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z2946 57),Z7814,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z540,Z4450,Z540,Z540⟩,⟨(R Z1388 u92 92),Z5407,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2345 u125 125),Z6422,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3323⟩,⟨⟨(R u71 Z740 71),Z4792,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1724,(R (R Z5530 u93 93) u100 100),Z1724,Z1724⟩,⟨Z2560,Z6867,Z2560,Z2560⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,⟨Z958,(R Z5230 u93 93),Z958,Z958⟩,⟨(R u7 Z1992 7),(R Z5681 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7593 u28 28) u92 92),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4276,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1174 71),(R Z5338 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2225 107),Z6026,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z577,Z4568,Z577,Z577⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5432,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2411,(R (R Z6542 u28 28) u92 92),Z2411,Z2411⟩,Z3375⟩,⟨⟨Z783,(R Z4820 u93 93),Z783,Z783⟩,⟨(R Z1762 u100 100),(R Z5560 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2612,(R (R Z6982 u28 28) u92 92),Z2612,Z2612⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3737,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),Z4849,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5590 u100 100),Z1833,Z1833⟩,⟨Z2658,Z7155,Z2658,Z2658⟩⟩,⟨⟨Z270,Z4020,Z270,Z270⟩,⟨(R Z1047 u53 53),(R Z5256 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u104 Z2072 104),Z5712,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2857,(R (R Z7734 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨(R Z462 u14 14),(R Z4371 u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1228,(R Z5362 u100 100),Z1228,Z1228⟩,⟨Z2259,Z6178,Z2259,Z2259⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u78 Z680 78),Z4670,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u30 Z1608 30),Z5491,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2454,Z6666,Z2454,Z2454⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3778,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),Z4893,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u117 Z1909 117),Z5616,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2678,(R (R Z7322 u28 28) u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u71 Z320 71),Z4204,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1112,Z5289,Z1112,Z1112⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5778,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R Z7764 u28 28) u92 92),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩⟩,⟨⟨Z490,(R Z4412 u93 93),Z490,Z490⟩,⟨(R (R Z1337 u92 92) u94 94),Z5391,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2310,Z6350,Z2310,Z2310⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4773,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1694 65),(R Z5515 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,(R Z5208 u93 93),Z915,Z915⟩,⟨Z1957,(R Z5658 u100 100),Z1957,Z1957⟩,⟨(R u117 Z2748 117),(R (R Z7491 u28 28) u92 92),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4255,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z5322,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,Z5970,Z2180,Z2180⟩,⟨(R u121 Z2951 121),Z7828,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z550,(R Z4474 u100 100),Z550,Z550⟩,⟨(R Z1392 u92 92),Z5415,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2380 126),Z6482,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3335⟩,⟨⟨(R u71 Z748 71),Z4797,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R Z5535 u93 93),Z1735,Z1735⟩,⟨(R (R Z2582 u54 54) u58 58),Z6880,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3632⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3882,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1000 84),(R Z5235 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1997 7),(R Z5686 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2812 126),Z7605,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4291,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z5342,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2232 107),Z6058,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u57 Z3020 57)⟩,⟨⟨Z585,Z4577,Z585,Z585⟩,⟨Z1560,Z5441,Z1560,Z1560⟩,⟨Z2429,(R (R Z6562 u28 28) u92 92),Z2429,Z2429⟩,Z3382⟩,⟨⟨(R u78 Z788 78),(R Z4825 u93 93),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1787 u43 43),(R Z5566 u93 93),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2623,(R (R Z6995 u28 28) u92 92),Z2623,Z2623⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z797 78),Z4835,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u107 Z1802 107),(R Z5572 u93 93),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2635,(R (R Z7043 u28 28) u92 92),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3984,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1009 84),Z5242,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2016 71),(R Z5692 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2825,(R (R Z7643 u28 28) u92 92),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),Z4304,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z5349,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2238 107),Z6078,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u121 Z3045 121)⟩,⟨⟨(R Z595 u92 92),Z4623,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1588,(R Z5447 u100 100),Z1588,Z1588⟩,⟨(R u107 Z2434 107),Z6602,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4863,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1843 u40 40),(R Z5596 u100 100),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2663,(R (R Z7192 u28 28) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u78 Z291 78),Z4028,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1070 u93 93),Z5262,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z2080 104),Z5738,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u117 Z2863 117),(R (R Z7744 u28 28) u92 92),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4383 u93 93),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u121 Z1265 121),Z5368,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2266 u43 43),Z6218,(R Z2266 u43 43),(R Z2266 u43 43)⟩,(R (R Z3119 u92 92) u128 128)⟩,⟨⟨(R u78 Z689 78),Z4686,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5498,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6710,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,Z5195,Z899,Z899⟩,⟨Z1931,Z5637,Z1931,Z1931⟩,⟨Z2694,(R (R Z7356 u28 28) u92 92),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z326 71),Z4216,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),Z5301,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨(R u104 Z2916 104),Z7792,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4420 u93 93),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1363 u28 28),Z5398,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,Z6374,Z2323,Z2323⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u7 Z720 7),Z4784,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1703 65),(R (R Z5521 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3859,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R Z5222 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 Z1963 104),(R Z5665 u100 100),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u117 Z2761 117),(R (R Z7568 u28 28) u92 92),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4264,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R Z5329 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,Z5994,Z2188,Z2188⟩,(R u121 Z2957 121)⟩,⟨⟨Z559,(R Z4494 u100 100),Z559,Z559⟩,⟨Z1464,(R Z5420 u93 93),Z1464,Z1464⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6506,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3352⟩,⟨⟨Z765,Z4812,Z765,Z765⟩,⟨Z1755,(R Z5543 u93 93),Z1755,Z1755⟩,⟨Z2598,(R (R Z6949 u28 28) u92 92),Z2598,Z2598⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3713,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z801,(R Z4839 u100 100),Z801,Z801⟩,⟨Z1820,(R Z5578 u93 93),Z1820,Z1820⟩,⟨Z2645,(R (R Z7130 u28 28) u92 92),Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3993 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5247 u100 100),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u71 Z2022 71),(R Z5697 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2848 u53 53),Z7683,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4311,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),(R Z5353 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,(R u121 Z3055 121)⟩,⟨⟨Z599,Z4650,Z599,Z599⟩,⟨(R Z1600 u93 93),(R Z5453 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2439 107),Z6626,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3759,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4883,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),Z5603,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2667,(R (R Z7250 u28 28) u92 92),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z305 7),Z4042,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,Z5270,Z1082,Z1082⟩,⟨(R u57 Z2089 57),Z5769,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2868,(R (R Z7748 u28 28) u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z479 78),(R Z4396 u93 93),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u121 Z1277 121),Z5375,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2274 107),Z6286,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u126 Z3204 126)⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4702,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5507,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2487,(R (R Z6754 u28 28) u92 92),Z2487,Z2487⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3824,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z5200,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5646,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u84 Z2701 84),(R (R Z7413 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z330 71),Z4232,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R Z5313 u93 93),Z1129,Z1129⟩,⟨(R (R Z2159 u46 46) u58 58),Z5855,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z2939 57),Z7806,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u107 Z529 107),Z4432,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1384,Z5403,Z1384,Z1384⟩,⟨Z2339,Z6394,Z2339,Z2339⟩,Z3319⟩,⟨⟨(R u71 Z733 71),Z4788,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1714,(R (R Z5526 u93 93) u100 100),Z1714,Z1714⟩,⟨(R u121 Z2548 121),Z6861,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3863,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R Z5227 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1975,(R Z5670 u100 100),Z1975,Z1975⟩,⟨(R (R u117 Z2770 117) u125 125),(R (R Z7589 u28 28) u92 92),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4271,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5334 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2220 107),Z6014,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z573,(R Z4510 u100 100),Z573,Z573⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5428 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2401,Z6530,Z2401,Z2401⟩,Z3359⟩,⟨⟨(R Z780 u14 14),(R Z4816 u93 93),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1759 u100 100),(R Z5548 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2608,Z6965,Z2608,Z2608⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z809,(R Z4846 u100 100),Z809,Z809⟩,⟨Z1827,(R Z5586 u93 93),Z1827,Z1827⟩,⟨Z2651,Z7149,Z2651,Z2651⟩⟩,⟨⟨Z247,(R Z4002 u100 100),Z247,Z247⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5252 u100 100),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u104 Z2064 104),(R Z5706 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u117 Z2854 117),(R (R Z7695 u28 28) u92 92),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z456,(R Z4324 u100 100),Z456,Z456⟩,⟨(R u84 Z1225 84),(R Z5358 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2256,Z6138,Z2256,Z2256⟩,(R u121 Z3059 121)⟩,⟨⟨(R u78 Z632 78),Z4664,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1604,Z5471,Z1604,Z1604⟩,⟨(R u107 Z2444 107),Z6646,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3763,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z882,Z4888,Z882,Z882⟩,⟨Z1902,Z5612,Z1902,Z1902⟩,⟨Z2672,Z7270,Z2672,Z2672⟩⟩,⟨⟨(R u7 Z317 7),Z4196,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z5275,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z5774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2885,(R (R Z7753 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z484 78),(R Z4403 u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5380,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2284,Z6318,Z2284,Z2284⟩,Z3211⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z4770 u93 93),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R u1 Z1672 1),(R Z5511 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2498 104),Z6814,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z5205,Z908,Z908⟩,⟨(R u104 Z1953 104),(R Z5655 u100 100),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u84 Z2710 84),(R (R Z7449 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z334,Z4243,Z334,Z334⟩,⟨(R u7 Z1139 7),Z5317,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2173,Z5862,Z2173,Z2173⟩,⟨(R u57 Z2947 57),Z7815,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,Z4452,Z546,Z546⟩,⟨(R Z1389 u92 92),Z5409,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2346 u125 125),Z6434,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3325⟩,⟨⟨(R u71 Z742 71),Z4793,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1726,(R (R Z5531 u93 93) u100 100),Z1726,Z1726⟩,⟨Z2570,Z6870,Z2570,Z2570⟩,Z3579⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3875,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z969,(R Z5232 u93 93),Z969,Z969⟩,⟨(R u7 Z1993 7),(R Z5682 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z7594 u28 28) u92 92),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4283,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1175 71),(R Z5339 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2226 107),Z6034,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z579,Z4570,Z579,Z579⟩,⟨Z1553,Z5433,Z1553,Z1553⟩,⟨(R Z2423 u43 43),(R (R Z6546 u28 28) u92 92),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3376⟩,⟨⟨(R Z784 u14 14),(R Z4821 u93 93),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1763,(R Z5563 u93 93),Z1763,Z1763⟩,⟨Z2613,Z6990,Z2613,Z2613⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3738,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4853,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R Z5591 u100 100),Z1834,Z1834⟩,⟨Z2659,Z7156,Z2659,Z2659⟩⟩,⟨⟨(R u78 Z287 78),Z4022,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1049 u53 53),(R Z5257 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z2076 104),Z5714,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2858,(R (R Z7737 u28 28) u92 92),Z2858,Z2858⟩⟩,⟨⟨(R u78 Z467 78),(R Z4372 u93 93),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1232,Z5363,Z1232,Z1232⟩,⟨Z2260,Z6190,Z2260,Z2260⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z682 78),Z4674,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u30 Z1609 30),Z5492,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2461,Z6690,Z2461,Z2461⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3780,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),Z4901,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u117 Z1911 117),Z5632,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2680,(R (R Z7333 u28 28) u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z321 71),(R Z4206 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,Z5295,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5786,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z2908,(R (R Z7765 u28 28) u92 92),Z2908,Z2908⟩⟩,⟨⟨Z493,(R Z4415 u93 93),Z493,Z493⟩,⟨(R Z1339 u94 94),Z5394,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6358,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4774,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1695 65),(R Z5516 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3835,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5209,Z917,Z917⟩,⟨Z1959,(R Z5660 u100 100),Z1959,Z1959⟩,⟨(R u117 Z2749 117),Z7510,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4256,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),Z5324,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z5974,Z2183,Z2183⟩,⟨(R u121 Z2952 121),Z7830,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z551,(R Z4476 u100 100),Z551,Z551⟩,⟨(R u30 Z1450 30),Z5416,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2382 126),Z6486,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3337⟩,⟨⟨(R u71 Z749 71),Z4798,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,(R Z5536 u93 93),Z1736,Z1736⟩,⟨(R (R Z2586 u54 54) u58 58),Z6881,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3633⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3883,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),Z5236,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5687 u100 100),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 Z2813 126),Z7608,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4292,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5344,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2233 107),(R (R Z6062 u28 28) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u57 Z3022 57)⟩,⟨⟨Z587,Z4580,Z587,Z587⟩,⟨Z1566,Z5442,Z1566,Z1566⟩,⟨Z2430,(R (R Z6566 u28 28) u92 92),Z2430,Z2430⟩,Z3384⟩,⟨⟨Z791,(R Z4826 u100 100),Z791,Z791⟩,⟨Z1788,(R Z5567 u93 93),Z1788,Z1788⟩,⟨Z2630,(R (R Z6997 u28 28) u92 92),Z2630,Z2630⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z798 78),Z4836,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u107 Z1805 107),(R Z5574 u93 93),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2640,(R (R Z7072 u28 28) u92 92),Z2640,Z2640⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3985,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1012 84),Z5244,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2018 71),(R Z5693 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,(R (R Z7648 u28 28) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z424 65),Z4307,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),Z5350,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2239 107),Z6086,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z596 u92 92),Z4628,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1589,(R Z5448 u100 100),Z1589,Z1589⟩,⟨Z2435,Z6614,Z2435,Z2435⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4865,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z5597 u100 100),Z1871,Z1871⟩,⟨Z2664,(R (R Z7217 u28 28) u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u78 Z293 78),Z4030,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1076,Z5265,Z1076,Z1076⟩,⟨(R u104 (R Z2081 u100 100) 104),Z5741,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u117 Z2864 117),(R (R Z7745 u28 28) u92 92),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z476,(R Z4384 u93 93),Z476,Z476⟩,⟨(R u121 Z1270 121),Z5370,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2269 107),Z6226,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨(R u78 Z691 78),Z4689,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5500,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6721 u28 28) u92 92),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R Z5196 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5640,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u84 Z2696 84),(R (R Z7358 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z327 71),Z4224,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1126 u94 94),Z5306,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2140,Z5850,Z2140,Z2140⟩,⟨(R u104 Z2920 104),Z7799,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4422 u100 100),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1364 u28 28),Z5400,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2332,Z6378,Z2332,Z2332⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u7 Z722 7),(R Z4785 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1704 65),(R (R Z5522 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2542 121),Z6856,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3860,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R Z5223 u93 93) u100 100),Z943,Z943⟩,⟨(R u104 Z1965 104),(R Z5666 u100 100),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R u117 Z2766 117) u125 125),(R (R Z7578 u28 28) u92 92),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4266 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5330 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2216 107),Z5998,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u121 Z2961 121)⟩,⟨⟨Z561,(R Z4496 u100 100),Z561,Z561⟩,⟨(R Z1473 u61 61),(R Z5421 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u126 Z2391 126),Z6518,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3353⟩,⟨⟨Z776,(R Z4813 u93 93),Z776,Z776⟩,⟨Z1756,(R Z5544 u93 93),Z1756,Z1756⟩,⟨Z2602,Z6957,Z2602,Z2602⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3725,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z802,(R Z4841 u100 100),Z802,Z802⟩,⟨Z1821,(R Z5579 u93 93),Z1821,Z1821⟩,⟨Z2646,(R (R Z7135 u28 28) u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3995 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1019 84),(R Z5248 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2023 71),(R Z5699 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2851 u53 53),(R (R Z7689 u28 28) u92 92),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4315 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1221 84),(R Z5355 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2253,Z6118,Z2253,Z2253⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R Z620 u14 14),Z4652,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1601 u93 93),Z5466,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u107 Z2440 107),Z6630,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4884,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u53 53),Z5605,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2668,(R (R Z7253 u28 28) u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z306 7),Z4046,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1087 30),Z5271,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2091 57),Z5771,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2869,(R (R Z7750 u28 28) u92 92),Z2869,Z2869⟩⟩,⟨⟨Z480,(R Z4397 u93 93),Z480,Z480⟩,⟨(R Z1282 u93 93),Z5376,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u107 Z2275 107),Z6294,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4727,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1659,Z5508,Z1659,Z1659⟩,⟨(R u104 Z2489 104),(R (R Z6769 u28 28) u92 92),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3826,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),Z5201,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5651,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2703,(R (R Z7434 u28 28) u92 92),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z331 71),Z4234,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),Z5314,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2160 u58 58),Z5856,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z2940 57),Z7812,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u107 Z535 107),Z4444,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1385,Z5405,Z1385,Z1385⟩,⟨(R Z2342 u125 125),(R (R Z6410 u28 28) u92 92),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3321⟩,⟨⟨(R u71 Z736 71),Z4789,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1715,(R (R Z5527 u93 93) u100 100),Z1715,Z1715⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6865,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3864,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),(R Z5228 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,(R Z5671 u100 100),Z1977,Z1977⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7590 u28 28) u92 92),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4273,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1171 71),(R Z5335 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2222 107),Z6018,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z574,Z4535,Z574,Z574⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5429 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2404,(R (R Z6534 u28 28) u92 92),Z2404,Z2404⟩,Z3372⟩,⟨⟨(R Z781 u14 14),(R Z4818 u93 93),(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R Z1760 u100 100),(R Z5549 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2610,(R (R Z6972 u28 28) u92 92),Z2610,Z2610⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z4847 u100 100),Z811,Z811⟩,⟨Z1828,(R Z5587 u100 100),Z1828,Z1828⟩,⟨Z2655,Z7150,Z2655,Z2655⟩⟩,⟨⟨(R Z268 u14 14),Z4010,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1023,(R Z5253 u100 100),Z1023,Z1023⟩,⟨(R u104 Z2070 104),(R Z5707 u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2855 117),Z7729,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z460,Z4332,Z460,Z460⟩,⟨(R u84 Z1226 84),(R Z5360 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2257,Z6142,Z2257,Z2257⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z651 u93 93),Z4666,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1605 u93 93),Z5472,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2446 107),Z6650,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3428⟩⟩,⟨⟨⟨Z35,Z3775,Z35,Z35⟩,⟨(R Z885 u20 20),Z4891,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1903 117),Z5614,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2674,Z7275,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),(R Z4199 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z5276,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z5776,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R Z7755 u28 28) u92 92),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4404 u93 93),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1322,Z5381,Z1322,Z1322⟩,⟨(R Z2294 u100 100),Z6322,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3231⟩,⟨⟨Z705,Z4771,Z705,Z705⟩,⟨(R u65 Z1689 65),(R Z5513 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u128 128),(R (R Z6829 u28 28) u92 92),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z5206,Z909,Z909⟩,⟨(R u104 Z1954 104),(R Z5656 u100 100),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2713 u100 100),(R (R Z7450 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u7 Z335 7),Z4244,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5320,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,Z5866,Z2175,Z2175⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7817,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z547,Z4460,Z547,Z547⟩,⟨(R Z1390 u92 92),Z5410,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2347 u125 125),Z6438,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3326⟩,⟨⟨(R u71 Z745 71),Z4794,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1729,(R Z5532 u93 93),Z1729,Z1729⟩,⟨Z2576,Z6878,Z2576,Z2576⟩,Z3591⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,⟨(R u84 Z997 84),(R Z5233 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1995 7),(R Z5684 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R (R Z7595 u28 28) u92 92),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z387,Z4284,Z387,Z387⟩,⟨Z1182,(R Z5340 u100 100),Z1182,Z1182⟩,⟨(R u107 Z2228 107),Z6042,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3018⟩,⟨⟨Z581,Z4571,Z581,Z581⟩,⟨Z1554,Z5437,Z1554,Z1554⟩,⟨(R Z2426 u43 43),(R (R Z6554 u28 28) u92 92),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3378⟩,⟨⟨(R u78 Z785 78),(R Z4823 u93 93),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1764 u100 100),(R Z5564 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2619,(R (R Z6993 u28 28) u92 92),Z2619,Z2619⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4857,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1838,(R Z5592 u100 100),Z1838,Z1838⟩,⟨Z2660,Z7167,Z2660,Z2660⟩⟩,⟨⟨(R u78 Z288 78),Z4023,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u117 Z1053 117),Z5258,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5715,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z2859,(R (R Z7739 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨Z469,(R (R Z4374 u93 93) u100 100),Z469,Z469⟩,⟨Z1235,Z5365,Z1235,Z1235⟩,⟨Z2261,(R (R Z6194 u28 28) u92 92),Z2261,Z2261⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z683 78),Z4676,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1614,Z5493,Z1614,Z1614⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6694,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3782,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z4903,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u117 Z1914 117),Z5633,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2683,(R (R Z7353 u28 28) u92 92),Z2683,Z2683⟩⟩,⟨⟨(R u71 Z322 71),(R Z4207 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,Z5296,Z1118,Z1118⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5787,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u104 Z2910 104),(R (R Z7766 u28 28) u92 92),(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z499,(R Z4416 u93 93),Z499,Z499⟩,⟨(R (R Z1340 u92 92) u94 94),Z5395,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6362 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3255⟩,⟨⟨(R u7 Z714 7),Z4777,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1698 65),(R Z5518 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2516 57),(R (R Z6844 u28 28) u92 92),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,(R Z5210 u100 100),Z928,Z928⟩,⟨Z1960,(R Z5661 u100 100),Z1960,Z1960⟩,⟨(R u117 Z2755 117),Z7520,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4259 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),Z5326,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,Z5978,Z2185,Z2185⟩,(R u121 Z2953 121)⟩,⟨⟨Z553,(R Z4482 u100 100),Z553,Z553⟩,⟨(R u30 Z1453 30),Z5417,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6494 u28 28) u92 92),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3339⟩,⟨⟨(R u71 Z751 71),(R Z4799 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1743,(R Z5539 u93 93),Z1743,Z1743⟩,⟨Z2589,(R (R Z6891 u28 28) u92 92),Z2589,Z2589⟩,Z3635⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3884,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1003 84),Z5237,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5688 u100 100),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z2815 126),Z7616,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4295,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),Z5345,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2234 107),Z6066,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u57 Z3029 57)⟩,⟨⟨Z590,Z4582,Z590,Z590⟩,⟨Z1584,(R Z5443 u100 100),Z1584,Z1584⟩,⟨Z2431,Z6570,Z2431,Z2431⟩,Z3385⟩,⟨⟨Z794,Z4828,Z794,Z794⟩,⟨(R Z1789 u43 43),(R Z5569 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2632,(R (R Z6999 u28 28) u92 92),Z2632,Z2632⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3710,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u78 Z799 78),Z4837,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u107 Z1808 107),(R Z5575 u93 93),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2642,(R (R Z7097 u28 28) u92 92),Z2642,Z2642⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3987,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1015 84),Z5245,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2019 71),(R Z5695 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2833,(R (R Z7650 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z427 65),Z4308,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1217,Z5351,Z1217,Z1217⟩,⟨(R u107 Z2240 107),Z6090,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z597 u92 92),Z4631,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1597,(R Z5451 u100 100),Z1597,Z1597⟩,⟨Z2437,Z6618,Z2437,Z2437⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4866,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,Z5598,Z1873,Z1873⟩,⟨Z2665,Z7220,Z2665,Z2665⟩⟩,⟨⟨Z296,Z4032,Z296,Z296⟩,⟨Z1077,Z5266,Z1077,Z1077⟩,⟨(R u104 (R Z2082 u100 100) 104),Z5742,(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u117 Z2865 117),(R (R Z7746 u28 28) u92 92),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4391 u93 93),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u121 Z1271 121),Z5371,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2271 107),(R (R Z6254 u28 28) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3121 u92 92)⟩,⟨⟨(R u78 Z693 78),Z4692,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5501,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u104 Z2482 104),(R (R Z6738 u28 28) u92 92),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z5197,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1947 u40 40) u54 54),Z5642,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨Z2697,Z7375,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z328 71),Z4228,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1127 u94 94),Z5310,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,Z5852,Z2151,Z2151⟩,⟨(R u104 Z2923 104),Z7800,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4424 u100 100),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1365 u28 28),Z5401,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2334,Z6386,Z2334,Z2334⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4786,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1706,(R (R Z5524 u93 93) u100 100),Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6859,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3861,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R Z5224 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u104 Z1966 104),(R Z5667 u100 100),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7587,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4267 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1165 71),(R Z5332 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2217 107),Z6002,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u121 Z2962 121)⟩,⟨⟨Z564,(R Z4504 u100 100),Z564,Z564⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5424 u93 93),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6522,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3355⟩,⟨⟨Z777,(R (R Z4814 u93 93) u100 100),Z777,Z777⟩,⟨Z1757,(R Z5545 u93 93),Z1757,Z1757⟩,⟨Z2605,(R (R Z6961 u28 28) u92 92),Z2605,Z2605⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z803,(R Z4842 u100 100),Z803,Z803⟩,⟨Z1822,(R Z5584 u93 93),Z1822,Z1822⟩,⟨Z2647,Z7145,Z2647,Z2647⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3996 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5250 u100 100),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u104 Z2058 104),(R Z5700 u100 100),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u117 Z2852 117),(R (R Z7690 u28 28) u92 92),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z436,(R Z4316 u93 93),Z436,Z436⟩,⟨Z1222,(R Z5356 u100 100),Z1222,Z1222⟩,⟨Z2254,Z6126,Z2254,Z2254⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z621 u14 14),Z4654,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1602 u93 93),Z5468,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2441,Z6638,Z2441,Z2441⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,Z4886,Z859,Z859⟩,⟨Z1899,Z5607,Z1899,Z1899⟩,⟨Z2669,(R (R Z7254 u28 28) u92 92),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z312 7),Z4191,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,Z5272,Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z5772,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2876,(R (R Z7751 u28 28) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z481,(R Z4399 u93 93),Z481,Z481⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨(R u107 Z2278 107),Z6306,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4728,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u1 Z1663 1),(R (R Z5509 u93 93) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u104 Z2491 104),(R (R Z6783 u28 28) u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3827,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z5202,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u104 Z1951 104),Z5652,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u84 Z2705 84),(R (R Z7445 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z332 71),Z4235,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R Z5315 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5860,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z2945 57),Z7813,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u107 Z538 107),Z4448,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1386,Z5406,Z1386,Z1386⟩,⟨(R Z2344 u125 125),Z6418,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3322⟩,⟨⟨(R u71 Z739 71),Z4791,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1723,(R (R Z5529 u93 93) u100 100),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6866,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3866,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R Z5229 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1990 7),(R Z5680 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R (R Z7591 u28 28) u92 92),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4275,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5337 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2224 107),Z6022,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z576,Z4562,Z576,Z576⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5431 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2409,(R (R Z6538 u28 28) u92 92),Z2409,Z2409⟩,Z3373⟩,⟨⟨(R Z782 u14 14),(R Z4819 u93 93),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1761 u100 100),(R Z5550 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2611,Z6980,Z2611,Z2611⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4848 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R Z5588 u100 100),Z1832,Z1832⟩,⟨Z2656,Z7154,Z2656,Z2656⟩⟩,⟨⟨(R Z269 u14 14),Z4011,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1046 u53 53),(R Z5255 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u104 Z2071 104),Z5710,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2856,(R (R Z7733 u28 28) u92 92),Z2856,Z2856⟩⟩,⟨⟨(R Z461 u14 14),Z4344,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u84 Z1227 84),(R Z5361 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2258,Z6162,Z2258,Z2258⟩,Z3071⟩,⟨⟨(R u78 Z679 78),Z4667,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1606,Z5485,Z1606,Z1606⟩,⟨Z2451,Z6658,Z2451,Z2451⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3776,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z4892,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u117 Z1905 117),Z5615,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2677,Z7288,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z319 71),(R Z4200 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z5286,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z5777,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7757 u28 28) u92 92),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z486,(R Z4410 u93 93),Z486,Z486⟩,⟨(R (R Z1336 u92 92) u94 94),Z5390,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2295,Z6342,Z2295,Z2295⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z707 7),(R Z4772 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1692 65),(R Z5514 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R (R Z6840 u28 28) u92 92),Z2507,Z2507⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3831,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z5207,Z910,Z910⟩,⟨Z1955,(R Z5657 u100 100),Z1955,Z1955⟩,⟨(R u117 Z2746 117),(R (R Z7451 u28 28) u92 92),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z336 7),Z4248,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5321,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z5954,Z2177,Z2177⟩,⟨(R u121 Z2949 121),Z7827,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z548,Z4464,Z548,Z548⟩,⟨(R Z1391 u92 92),Z5411,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2377 126),(R (R Z6454 u28 28) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3333⟩,⟨⟨(R u71 Z746 71),Z4796,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R Z5534 u93 93),Z1734,Z1734⟩,⟨(R (R Z2581 u54 54) u58 58),Z6879,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R Z5234 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1996 7),(R Z5685 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z2809 126),(R (R Z7596 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4288,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1197,Z5341,Z1197,Z1197⟩,⟨(R u107 Z2230 107),Z6046,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u57 Z3019 57)⟩,⟨⟨Z583,Z4572,Z583,Z583⟩,⟨Z1557,Z5438,Z1557,Z1557⟩,⟨(R u107 Z2428 107),(R (R Z6558 u28 28) u92 92),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3380⟩,⟨⟨(R u78 Z787 78),(R Z4824 u93 93),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1765,(R Z5565 u93 93),Z1765,Z1765⟩,⟨Z2620,(R (R Z6994 u28 28) u92 92),Z2620,Z2620⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3752,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4861,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1839 u40 40),(R Z5593 u100 100),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2661,Z7168,Z2661,Z2661⟩⟩,⟨⟨Z289,Z4025,Z289,Z289⟩,⟨(R u117 Z1056 117),Z5260,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 (R Z2078 u100 100) 104),Z5732,(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z2860,(R (R Z7741 u28 28) u92 92),Z2860,Z2860⟩⟩,⟨⟨Z470,(R (R Z4376 u93 93) u100 100),Z470,Z470⟩,⟨(R u57 Z1239 57),Z5366,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2262,Z6202,Z2262,Z2262⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u78 Z685 78),Z4683,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u30 Z1620 30),Z5494,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6698,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3784,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z895,Z5193,Z895,Z895⟩,⟨Z1919,Z5635,Z1919,Z1919⟩,⟨(R Z2690 u20 20),(R (R Z7354 u28 28) u92 92),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4208 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,Z5298,Z1121,Z1121⟩,⟨(R u121 Z2126 121),Z5788,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2911,(R (R Z7768 u28 28) u92 92),Z2911,Z2911⟩⟩,⟨⟨Z514,(R Z4417 u93 93),Z514,Z514⟩,⟨Z1341,Z5396,Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z6366,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3257⟩,⟨⟨(R u7 Z716 7),Z4781,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1700 65),(R Z5519 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨(R Z938 u20 20),Z5211,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1961 104),(R Z5662 u100 100),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u117 Z2757 117),(R (R Z7527 u28 28) u92 92),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4260 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),(R Z5327 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,Z5986,Z2186,Z2186⟩,(R u121 Z2955 121)⟩,⟨⟨Z555,(R Z4486 u100 100),Z555,Z555⟩,⟨(R u30 Z1455 30),(R Z5418 u93 93),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 Z2386 126),Z6498,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3341⟩,⟨⟨Z758,Z4800,Z758,Z758⟩,⟨Z1744,(R Z5540 u93 93),Z1744,Z1744⟩,⟨Z2590,(R (R Z6907 u28 28) u92 92),Z2590,Z2590⟩,Z3641⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3885,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u84 Z1006 84),Z5240,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5690 u100 100),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z2816 126),Z7628,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4296,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),Z5346,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2236 107),Z6070,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z593 u92 92),Z4585,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1585,(R Z5444 u100 100),Z1585,Z1585⟩,⟨(R u107 Z2432 107),Z6574,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3386⟩,⟨⟨(R u78 Z795 78),Z4832,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R Z1790 u43 43),(R Z5570 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2633,Z7016,Z2633,Z2633⟩,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33586 ok33586)
