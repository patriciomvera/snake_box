import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s39986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 1044953867785797688) (lf 57349)) (node (lf 14966579351) (lf 8043735265026314502172) (lf 14966579351) (lf 14966579351)) (node (lf 105015911309487) (lf 1080969471202197568) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913148743045081579550) (lf 8781532961585907662860) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 106507) (lf 3391851) (lf 106507) (lf 106507)) (node (lf 7046832167) (lf 116559775957036) (lf 7046832167) (lf 7046832167)) (node (lf 98531217821732469624815622) (lf 117661971955796) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454227529) (lf 8560081966206000955414) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10805715085) (lf 1053941277911760948) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 8043744285419708792884) (lf 11879702699) (lf 11879702699)) (node (lf 114912724033677) (lf 693629113164054536) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507124957392) (lf 7231916398394055458848) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14563942549) (lf 16644104312) (lf 14563942549) (lf 14563942549)) (node (lf 65424633159703) (lf 9150449853951027707962) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544182333624451366932) (lf 5534689831825006821388) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3211535) (lf 891803990382542886) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335429) (lf 3195211) (lf 8560226107782356140102) (lf 1335429)) (node (lf 2617548835) (lf 128653330300956) (lf 2617548835) (lf 2617548835)) (node (lf 4362543137) (lf 1035944469373550664) (lf 4362543137) (lf 4362543137)) (node (lf 7181459491) (lf 6272613642368306118676) (lf 7181459491) (lf 7181459491))) (node (node (lf 112711552868493) (lf 3408249) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 57729796874311) (lf 126458199326806) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 6051252716781923729434) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013707411) (lf 12483387450) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446957) (lf 8634112153373526245428) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 8560027915313891016712) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7231871364596804927524) (lf 8121147495) (lf 8121147495))) (node (node (lf 120407060603027) (lf 7527046286976412385308) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362543159) (lf 9150548933142830039098) (lf 4362543159) (lf 4362543159)) (node (lf 52232641372183) (lf 8781316788803793485836) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162395) (lf 8191291208715307974694) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 29140078338083) (lf 9150395803058917769260) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161600707) (lf 15704342600) (lf 14161600707) (lf 14161600707)) (node (lf 61029942616103) (lf 7674593213570546450452) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647179) (lf 819740903148535836) (lf 647179) (lf 647179)) (node (lf 8633913990596238000266) (lf 9150404814656219037748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754491495030974873608) (lf 16107044964) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 61030076833871) (lf 7674593216869081333786) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12147925139) (lf 1116998270033264704) (lf 12147925139) (lf 12147925139)) (node (lf 1466419) (lf 9150449851752004452406) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220432) (lf 792708304966385672) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040845503) (lf 882795691481956388) (lf 16040845503) (lf 16040845503))) (node (node (lf 1279039888305635348) (lf 7084369465202851627036) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12550824107) (lf 12885491776) (lf 12550824107) (lf 12550824107)) (node (lf 972895731106496662) (lf 6125039685380314759180) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260711) (lf 7231979457584931782704) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (node (lf 6912663591) (lf 105564659515436) (lf 6912663591) (lf 6912663591)) (node (lf 97926681115943859833552900) (lf 8634031101774372962380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143297191) (lf 8560226080294565445652) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 11543863340) (lf 1433759) (lf 1433759)) (node (lf 11879686309) (lf 963869282075738164) (lf 11879686309) (lf 11879686309)) (node (lf 8634004080183119200394) (lf 5903588682303826657288) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943823) (lf 891797393312776218) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546408279781031942) (lf 1035944471588290644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (node (lf 6107586579) (lf 1071931485487300616) (lf 6107586579) (lf 6107586579)) (node (lf 3318163) (lf 8781695104366632828964) (lf 3318163) (lf 3318163))) (node (node (lf 4228128799) (lf 918820090991411228) (lf 4228128799) (lf 4228128799)) (node (lf 1417373) (lf 8855392024062220468288) (lf 1417373) (lf 1417373)) (node (lf 1794139) (lf 7453250294686092181516) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 909834881834975288) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548869) (lf 3227973) (lf 8560181067388035842110) (lf 548869)) (node (lf 10625612834976808796176) (lf 8634031075386093895708) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819325087) (lf 954875276826345544) (lf 12819325087) (lf 12819325087)) (node (lf 122610245099679) (lf 8559964871516177481748) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 3825606693) (lf 9150539918246993887276) (lf 3825606693) (lf 3825606693)) (node (lf 127008023044291) (lf 128657088397396) (lf 127008023044291) (lf 127008023044291)) (node (lf 7047258185) (lf 1044917583901818902) (lf 7047258185) (lf 7047258185))) (node (node (lf 11879456905) (lf 100064618414134) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 119858847760436) (lf 11745452199) (lf 11745452199)) (node (lf 112713499443340) (lf 6493974564656153624584) (lf 112713499443340) (lf 112713499443340)) (node (lf 132506722107568) (lf 855771894291824672) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 972865490509791368) (lf 126453166162020) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 105015642841255) (lf 12482838586) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 6124985642184786214924) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 999890383050047526) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597575) (lf 3375437) (lf 8781695132953935151192) (lf 1597575)) (node (lf 11476967587) (lf 1053928081826021404) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 981902372551442504) (lf 106115691323553) (lf 106115691323553)) (node (lf 15772442819) (lf 7231844334202947633172) (lf 15772442819) (lf 15772442819))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 8634112148975479734316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729259986953) (lf 9150666042126304673878) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164155175485482) (lf 7010483408616565243930) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 14161207443) (lf 1080966172666970123) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 7527109351664846848054) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040730831) (lf 747672308692598792) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 8560036937906308562980) (lf 7986798647) (lf 7986798647))) (node (node (lf 120409073868947) (lf 8486276978811053899804) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639541) (lf 126456320278586) (lf 8120639541) (lf 8120639541)) (node (lf 122610110882003) (lf 8559964867118130970636) (lf 122610110882003) (lf 122610110882003)) (node (lf 3293467) (lf 855777391849963562) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 55528894341157) (lf 7896026213243641315372) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 128649974808648) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 765693304271880212) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590002182) (lf 864776894657298443) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 864790089333997620) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033081294923) (lf 136354877866086) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503521126143666798638) (lf 7231889373497756303386) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 14295474325) (lf 116553870278667) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 100062269603894) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579089) (lf 7674638242969750470664) (lf 132505178579089) (lf 132505178579089)) (node (lf 15973728446) (lf 972867685371543588) (lf 15973728446) (lf 15973728446))) (node (node (lf 88521223397517) (lf 100066027552796) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 1080969471201968192) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603593) (lf 7231844329804901122060) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522857) (lf 7674728336952530599984) (lf 3522857) (lf 3522857)))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 8855301941074556616748) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561924366530) (lf 117661435084876) (lf 116561924366530) (lf 116561924366530)) (node (lf 1071984270166769830) (lf 7010456384819777716246) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1187857) (lf 1116987274916986924) (lf 1187857) (lf 1187857)) (node (lf 792728653582860428) (lf 1035926877187407924) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 5903624711100845686792) (lf 1679437) (lf 1679437)) (node (lf 8855513644349823500462) (lf 1044919782925074458) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429708439) (lf 119853479051275) (lf 14429708439) (lf 14429708439)) (node (lf 1387139475112755220) (lf 119858981978166) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14295916691) (lf 7969876220142187741192) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 7674611237864660615206) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 85768618442780) (lf 6375596059) (lf 6375596059)) (node (lf 34638576148527) (lf 8855401031261475225664) (lf 34638576148527) (lf 34638576148527)) (node (lf 1558297154224209946) (lf 7674638245168773726220) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359031) (lf 909835981346619448) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548875) (lf 3211591) (lf 8560181070686570725444) (lf 548875)) (node (lf 1297071879269613584) (lf 117658213859356) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 1581121) (lf 1035940071326974024) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 6493947549655459119124) (lf 14967038111) (lf 14967038111))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 7046897701) (lf 8486484153190006341676) (lf 7046897701) (lf 7046897701)) (node (lf 1035945575395639430) (lf 1053958868151599188) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 7305793441184017317910) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 9150566944242804670516) (lf 16040452263) (lf 16040452263)) (node (lf 5436465223) (lf 7674566185375712411656) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 1044923081459957792) (lf 811091) (lf 811091))) (node (node (lf 118757994430600) (lf 131950724382820) (lf 118757994430600) (lf 118757994430600)) (node (lf 104465887019174) (lf 1080966172667084858) (lf 104465887019174) (lf 104465887019174)) (node (lf 972894631594852500) (lf 7010429357724455305228) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3277077) (lf 8560145025396877279270) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 12013854883) (lf 9150638988642703196188) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 14630469704) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 738671706507608084) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 7527046286980775231620) (lf 3178881) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96218878664867) (lf 7527091336166825705524) (lf 96218878664867) (lf 96218878664867)) (node (lf 57730333745221) (lf 136354072559706) (lf 57730333745221) (lf 57730333745221)) (node (lf 129207851638955) (lf 6125057707475405668378) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1220629) (lf 954868683179196480) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 7527136373262611120182) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972615) (lf 7453232278088559411208) (lf 14966972615) (lf 14966972615)) (node (lf 8121032793) (lf 792723698129174564) (lf 8121032793) (lf 8121032793))) (node (node (lf 8043618171440365453450) (lf 7084360458003596869660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 34638576050203) (lf 1116994970223149114) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610110881943) (lf 693631312187310092) (lf 122610110881943) (lf 122610110881943)) (node (lf 3490077) (lf 8560172049193664806954) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3227993) (lf 11074084997) (lf 11074084997)) (node (lf 98967120789636) (lf 8855256905078282829868) (lf 98967120789636) (lf 98967120789636)) (node (lf 46734412161093) (lf 1080990361923141704) (lf 46734412161093) (lf 46734412161093)) (node (lf 128108608643271) (lf 8560081965106489327636) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433745) (lf 954848892238331932) (lf 1433745) (lf 1433745)) (node (lf 1351104630041640972) (lf 8043645206227906461748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 99740291233317385788735498) (lf 1080990361923141732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 7969759136447480545306) (lf 16175194347) (lf 16175194347))) (node (node (lf 117110136283269) (lf 589835) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170915) (lf 112162400469046) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360118928) (lf 855758700152291336) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 925761) (lf 7305793448880598712356) (lf 925761) (lf 925761))) (node (node (lf 10537361549) (lf 9150404801462079504412) (lf 10537361549) (lf 10537361549)) (node (lf 1532085) (lf 918839883811356736) (lf 1532085) (lf 1532085)) (node (lf 1549287205854937160) (lf 738667308461096972) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3309867) (lf 7674755358550294872112) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3457381) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 11543314476) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 954875284410613892) (lf 13691027532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 738672806019235862) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 98965106786356) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 112162266251316) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 7305577260705321746440) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211025) (lf 6125057710773940551712) (lf 7584211025) (lf 7584211025))) (node (node (lf 7896026205551422750854) (lf 15436144742) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12148056213) (lf 131953610063926) (lf 12148056213) (lf 12148056213)) (node (lf 14698569923) (lf 7969885227341442498568) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 7305703377987562766374) (lf 3260681) (lf 3260681))) (node (node (lf 10805829787) (lf 1116978477548503068) (lf 10805829787) (lf 10805829787)) (node (lf 11732412989545260630046) (lf 8855419045659984740416) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245001371) (lf 882782497342423052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 1044943972181000248) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 8560262135479863541828) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 119857237147676) (lf 12953329821) (lf 12953329821)) (node (lf 4362592305) (lf 963886874261880904) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 7305604288900155785236) (lf 7181475939) (lf 7181475939))) (node (node (lf 81000834017446539126980612) (lf 3506547) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7046832137) (lf 11543543852) (lf 7046832137) (lf 7046832137)) (node (lf 48933166964805) (lf 119861129461846) (lf 48933166964805) (lf 48933166964805)) (node (lf 16644907238) (lf 8560199059796312801302) (lf 16644907238) (lf 16644907238))) (node (node (lf 1812111379) (lf 100062269456395) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 131953475846196) (lf 62126769446959) (lf 62126769446959)) (node (lf 6375989323) (lf 7231862342004387381256) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7674728328156437577760) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 6715389547731715719196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 855784546461073558) (lf 116560715481146) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232775721031) (lf 7674512144379207122956) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227927) (lf 7969876236634862157862) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 8338730055520019054755) (lf 7822230229749414133804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 1080983764853276744) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727093284) (lf 6494001592850987663380) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385041) (lf 117656804573195) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 100067638165556) (lf 129205167055019) (lf 129205167055019)) (node (lf 48933703852041) (lf 9150639022727563657306) (lf 48933703852041) (lf 48933703852041)) (node (lf 129207784521898) (lf 8560027925209495666714) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10182836931262867980292) (lf 12886007872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080961229026328720) (lf 105565330604086) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 8781397851398063046664) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712007896) (lf 7969786163542802956324) (lf 16712007896) (lf 16712007896))) (node (node (lf 18143888236557) (lf 810733701544968220) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414162721943142426) (lf 918839882200711232) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 118211661586583) (lf 7453178237092054122508) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277089) (lf 936845484885475376) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 3154436131) (lf 864785691287486508) (lf 3154436131) (lf 3154436131)) (node (lf 55530505150469) (lf 1117024657037197384) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108608413863) (lf 1044916484390191124) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695883) (lf 810742500255236140) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 8633941016587685855284) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 9150639029324633423974) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175194287) (lf 7231916395095520575514) (lf 16175194287) (lf 16175194287))) (node (node (lf 10256632915856606773254) (lf 136348770959432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 116560447045686) (lf 12282388627) (lf 12282388627)) (node (lf 5839167571) (lf 936823494652919816) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 8560181053094384680996) (lf 3195139) (lf 3195139))) (node (node (lf 720662262378037388) (lf 7822284264148849655836) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581229) (lf 8043735284817523802176) (lf 1581229) (lf 1581229)) (node (lf 14564384981) (lf 7453232280287582666764) (lf 14564384981) (lf 14564384981)) (node (lf 3457325) (lf 936853181466918968) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740205138888510980100) (lf 3408231) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2617548809) (lf 7822338316140471222316) (lf 2617548809) (lf 2617548809)) (node (lf 47834058006599) (lf 136353133035596) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 747680005273993238) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 3288604689) (lf 12080021515) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 116560312827956) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920055308) (lf 7674521149379438624776) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507192074449) (lf 6494001599448057430048) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805764233) (lf 15704612970) (lf 10805764233) (lf 10805764233)) (node (lf 34638441930775) (lf 864793387868880954) (lf 34638441930775) (lf 34638441930775)) (node (lf 46734814781461) (lf 8781587002582412951560) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 918820092602056732) (lf 10671579287) (lf 10671579287)) (node (lf 106115691372703) (lf 131954281152576) (lf 106115691372703) (lf 106115691372703)) (node (lf 122060489179290) (lf 1044912086343680012) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162431) (lf 972891874627551288) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 90117) (lf 3547567) (lf 1044957166320730168) (lf 90117)) (node (lf 14966841503) (lf 116558702215196) (lf 14966841503) (lf 14966841503)) (node (lf 105015911309471) (lf 1116998268758032448) (lf 105015911309471) (lf 105015911309471)) (node (lf 1576312102422429726) (lf 8560262104693537964044) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 221195) (lf 3441003) (lf 221195) (lf 221195)) (node (lf 3825524745) (lf 954857685714108460) (lf 3825524745) (lf 3825524745)) (node (lf 98531217821735768226848774) (lf 8855419056655101018196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7584161893) (lf 882787994900561942) (lf 7584161893) (lf 7584161893))) (node (node (lf 11879456909) (lf 1080962874132037643) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 117659824472116) (lf 11879702695) (lf 11879702695)) (node (lf 114362968260804) (lf 7674539163777948139528) (lf 114362968260804) (lf 114362968260804)) (node (lf 132507124957360) (lf 7305703374689027883040) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14563844233) (lf 16643981323) (lf 14563844233) (lf 14563844233)) (node (lf 93696104730989123407855654) (lf 918836583665827898) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1531270608053633044) (lf 5682263784414951669772) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244303) (lf 909818389160460326) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597573) (lf 3244363) (lf 8560262136579375169606) (lf 1597573)) (node (lf 2885984291) (lf 131951865233436) (lf 2885984291) (lf 2885984291)) (node (lf 4362477601) (lf 1053958868151468104) (lf 4362477601) (lf 4362477601)) (node (lf 15772475619) (lf 6493974571253223391252) (lf 15772475619) (lf 15772475619))) (node (node (lf 112710479093893) (lf 3449251) (lf 112710479093893) (lf 112710479093893)) (node (lf 32438747504683) (lf 1035922479141126188) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 128657222615126) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098570) (lf 6125039693076896153626) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161191059) (lf 102261292744715) (lf 14161191059) (lf 14161191059)) (node (lf 7583834161) (lf 9150639001836842729524) (lf 7583834161) (lf 7583834161)) (node (lf 14027448523) (lf 8781388844198808289288) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 7305658340891777351716) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073885339) (lf 7822194192156302082076) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524816023607) (lf 119859250413626) (lf 66524816023607) (lf 66524816023607)) (node (lf 65426780905495) (lf 5682272791614206427148) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195163) (lf 792726996664057898) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409392645) (lf 3473749) (lf 1409392645) (lf 1409392645)) (node (lf 3557138469) (lf 819749695013699628) (lf 3557138469) (lf 3557138469)) (node (lf 15235342531) (lf 16107044936) (lf 15235342531) (lf 15235342531)) (node (lf 57731273252903) (lf 8560036929110215540756) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385055) (lf 819740903416971292) (lf 385055) (lf 385055)) (node (lf 8633913991695749628042) (lf 837768491569725492) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527523827993837576) (lf 16643981412) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 61030076833839) (lf 6494019610548032061466) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295408787) (lf 112155286896647) (lf 14295408787) (lf 14295408787)) (node (lf 3691421747) (lf 954863182198407222) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226540187664) (lf 7231916385199915925512) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1949918) (lf 891802890870915108) (lf 1949918) (lf 1949918))) (node (node (lf 1279039888305635340) (lf 7527091322972686172188) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12550824091) (lf 105559827742784) (lf 12550824091) (lf 12550824091)) (node (lf 999917878962077846) (lf 6272613637970259607564) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3309863) (lf 7305766433879904206896) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (node (lf 30239724199971) (lf 864785693166534700) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926681115943860034904068) (lf 8855392030659290234956) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1071984270166999238) (lf 8560262109091584475156) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1695903) (lf 94567328940076) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 981883680853655604) (lf 97318390243469) (lf 97318390243469)) (node (lf 8634058124478226456714) (lf 6051162634893771505672) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943791) (lf 909811792090693658) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 14362402902) (lf 12282159251) (lf 12282159251)) (node (lf 1387139475112869924) (lf 963870382527004726) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430150867) (lf 7674701293364533772296) (lf 14430150867) (lf 14430150867)) (node (lf 3326211) (lf 6494019617145101828134) (lf 3326211) (lf 3326211))) (node (node (lf 6375612447) (lf 954848888547246108) (lf 6375612447) (lf 6375612447)) (node (lf 864793395117523100) (lf 9150539929242110165056) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 52232909840411) (lf 7969759128750899150860) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 936856480001851448) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155655) (lf 3260741) (lf 8560262132181328658494) (lf 155655)) (node (lf 1297054836638056464) (lf 8855392004271011168284) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819292335) (lf 981896874993221704) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 6051225691885624573972) (lf 14967070927) (lf 14967070927))) (node (node (lf 1269899) (lf 3309935) (lf 1269899) (lf 1269899)) (node (lf 3288637449) (lf 117659287601196) (lf 3288637449) (lf 3288637449)) (node (lf 127008023109831) (lf 131955623329876) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121098345) (lf 7674701301061115166742) (lf 8121098345) (lf 8121098345))) (node (node (lf 14026940553) (lf 954863185621057590) (lf 14026940553) (lf 14026940553)) (node (lf 12819226795) (lf 981883681524891700) (lf 12819226795) (lf 12819226795)) (node (lf 114362968211596) (lf 720650710928326664) (lf 114362968211596) (lf 114362968211596)) (node (lf 974947) (lf 882793492458700832) (lf 974947) (lf 974947))) (node (node (lf 118757994446996) (lf 128649974808587) (lf 118757994446996) (lf 118757994446996)) (node (lf 105015642841239) (lf 102261292859450) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311307415701) (lf 6272559594774731063308) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178773) (lf 1044926379994841126) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204363) (lf 3440973) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1116978477548732444) (lf 12013838499) (lf 12013838499)) (node (lf 12953460897) (lf 14362001480) (lf 12953460897) (lf 12953460897)) (node (lf 15772442787) (lf 7305631310497920057364) (lf 15772442787) (lf 15772442787))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 9150620983040286703660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933703852101) (lf 14630551642) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411962059) (lf 7231844337501482516506) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 12013756563) (lf 1116994971498381370) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 102266795671606) (lf 132504104607919) (lf 132504104607919)) (node (lf 13893198023) (lf 7010510420318724866056) (lf 13893198023) (lf 13893198023)) (node (lf 7986667575) (lf 765702100364902436) (lf 7986667575) (lf 7986667575))) (node (node (lf 6862900449933387776138) (lf 8633850931400998748188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705081) (lf 128655343566906) (lf 8120705081) (lf 8120705081)) (node (lf 119311441748167) (lf 6051225687487578062860) (lf 119311441748167) (lf 119311441748167)) (node (lf 3326235) (lf 936842186350592042) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 810742502000967812) (lf 100067101294636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530236715075) (lf 131948912345160) (lf 55530236715075) (lf 55530236715075)) (node (lf 108203214782563847118798886) (lf 792714902036152340) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187979) (lf 864776899690758172) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 7527136372163099492404) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 131957099724906) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503521126143398363182) (lf 7305676349792728727578) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12147925125) (lf 116557561364552) (lf 12147925125) (lf 12147925125)) (node (lf 3959873587) (lf 1080963973643829302) (lf 3959873587) (lf 3959873587)) (node (lf 131955422773452) (lf 7969786148149640167432) (lf 131955422773452) (lf 131955422773452)) (node (lf 15973728446) (lf 999889283538419748) (lf 15973728446) (lf 15973728446))) (node (node (lf 10805813403) (lf 819740900799725596) (lf 10805813403) (lf 10805813403)) (node (lf 105015911211163) (lf 1116998268757803072) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 7305631306099873546252) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162411) (lf 7969876242132420296752) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122439) (lf 3375461) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 9150449846254446313516) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 954875284410613892) (lf 9150548943038434689100) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1071983720075411622) (lf 8191048005539336503318) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1140957193) (lf 819754097288069172) (lf 1140957193) (lf 1140957193)) (node (lf 1433647) (lf 1053941275965325364) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 6051198663690790535176) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 1071941381091950618) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 1106020) (lf 14429905047) (lf 14429905047)) (node (lf 12148170917) (lf 9150566945342316298294) (lf 12148170917) (lf 12148170917)) (node (lf 14698602707) (lf 8191237149027105013768) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 792724797640802342) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 1035913683047874588) (lf 4228112407) (lf 4228112407)) (node (lf 96111964126363120197550110) (lf 9150548936441364922432) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1558295504352788506) (lf 7969786150348663422988) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408183) (lf 936857579513495608) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 8560199085085080240196) (lf 286739)) (node (lf 10805829789) (lf 963856088875843612) (lf 10805829789) (lf 10805829789)) (node (lf 35738356228145) (lf 1053954470104891464) (lf 35738356228145) (lf 35738356228145)) (node (lf 1004422578034032798) (lf 693635710233821204) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 42334217805837) (lf 3359091) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046733833) (lf 8634058105779951190060) (lf 7046733833) (lf 7046733833)) (node (lf 1035945575865442438) (lf 1117009263874310228) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136355549880550) (lf 7674728322658879438870) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7674638256168252833928) (lf 12214255627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040583343) (lf 12080414772) (lf 16040583343) (lf 16040583343)) (node (lf 6376005711) (lf 6125057697579801018376) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 7231979448788838760480) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 136348770959460) (lf 1269787) (lf 1269787)) (node (lf 104465887019158) (lf 1116994970222919738) (lf 104465887019158) (lf 104465887019158)) (node (lf 117112082825364) (lf 7231790286609372577804) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326229) (lf 7305793449980110340134) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 15235080355) (lf 9150666010240467468316) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 119853479051336) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 7674584206371291693076) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 139275) (lf 85771235328007) (lf 139275) (lf 139275)) (node (lf 129204361732267) (lf 7822239241346715402292) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933166948361) (lf 1080983764853358682) (lf 48933166948361) (lf 48933166948361)) (node (lf 130857656139978) (lf 6272631660065350516762) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 29139004465171) (lf 954868679756480523) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607889) (lf 7822284278442500816950) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714439) (lf 7674593206973476683784) (lf 16040714439) (lf 16040714439)) (node (lf 8121032761) (lf 7231916400593078714404) (lf 8121032761) (lf 8121032761))) (node (node (lf 8043618172539877081226) (lf 810733699665920028) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 32439015923739) (lf 9150620990736868098106) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441649815) (lf 7010456379322219577356) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178785) (lf 882802288551723056) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 13221568645) (lf 13221568645)) (node (lf 810742502000967812) (lf 9150404810258172526636) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 55530505183301) (lf 1117019159478976584) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643239) (lf 8781442893991406600212) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695889) (lf 10469212171) (lf 1695889) (lf 1695889)) (node (lf 1351106279510409228) (lf 105565196386356) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416455883) (lf 1117019159478976612) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194343) (lf 8191120065332397817882) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822230220957683957892) (lf 1138760) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 918834386253217846) (lf 12148170899) (lf 12148170899)) (node (lf 131955422773392) (lf 882780298319167496) (lf 131955422773392) (lf 131955422773392)) (node (lf 211114286514240) (lf 7674728330355460833316) (lf 211114286514240) (lf 211114286514240))) (node (node (lf 88521223348365) (lf 8486340029205837201436) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532077) (lf 8486421113790339317824) (lf 1532077) (lf 1532077)) (node (lf 12691900403601495457864) (lf 7969732107153134878732) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3326251) (lf 8781695110963702595632) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3506533) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1053936877918814252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 116561924366468) (lf 126457528238156) (lf 116561924366468) (lf 116561924366468)) (node (lf 57731273498697) (lf 7231862349700968775702) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 2214731785) (lf 981883680853491723) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 8486421107193269551156) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920104516) (lf 675614714654539784) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 62129856716849) (lf 6493992592248802672672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805764245) (lf 15435874315) (lf 10805764245) (lf 10805764245)) (node (lf 99517749035156) (lf 136351656640566) (lf 99517749035156) (lf 99517749035156)) (node (lf 14698569875) (lf 8560181037701221892104) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 7453277330577507614758) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 7822338307344378200092) (lf 10805829783) (lf 10805829783)) (node (lf 106115691405495) (lf 12885721152) (lf 106115691405495) (lf 106115691405495)) (node (lf 120410684874907) (lf 891789696731381772) (lf 120410684874907) (lf 120410684874907)) (node (lf 3473723) (lf 1071965570347876408) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 8560289157077627813956) (lf 1106053)) (node (lf 12953329809) (lf 8855419025868775440412) (lf 12953329809) (lf 12953329809)) (node (lf 4362592289) (lf 981901273039798344) (lf 4362592289) (lf 4362592289)) (node (lf 6778806307) (lf 7674539170375017906196) (lf 6778806307) (lf 6778806307))) (node (node (lf 81000834017453136196747268) (lf 3539315) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7046897673) (lf 126455380754476) (lf 7046897673) (lf 7046897673)) (node (lf 57729259987013) (lf 8486484176279750525014) (lf 57729259987013) (lf 57729259987013)) (node (lf 136355549880550) (lf 8191291199919214952470) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1812127763) (lf 1116992772475125814) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 136351522422836) (lf 4362477613) (lf 4362477613)) (node (lf 7449731147) (lf 7305649318299359805448) (lf 7449731147) (lf 7449731147)) (node (lf 1859763) (lf 7674737335355692335136) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957988797898440714) (lf 6862963500321660567580) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 35737953558581) (lf 9150539925943575281722) (lf 35737953558581) (lf 35737953558581)) (node (lf 52232775720983) (lf 7969660049559096819724) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277079) (lf 8560172046994641551398) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 1351717) (lf 8043591158634331406380) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1117012562409111624) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 747678905762365460) (lf 1892455) (lf 1892455))) (node (node (lf 647185) (lf 1138695) (lf 647185) (lf 647185)) (node (lf 6862972516324592599178) (lf 819754094939258932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729796874249) (lf 9150666044325327929434) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071985919098699946) (lf 6272640667264605274138) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182981046450943836164) (lf 12885426187) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8855301943827497320592) (lf 864791190724673590) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 44535388905489) (lf 6494019600652427411464) (lf 44535388905489) (lf 44535388905489)) (node (lf 2040040) (lf 8560081973902582349860) (lf 2040040) (lf 2040040))) (node (node (lf 15944730714125) (lf 8486313007608072929308) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325107) (lf 954868679756546112) (lf 12819325107) (lf 12819325107)) (node (lf 122609976533143) (lf 7674539165976971395084) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326241) (lf 972874282441310256) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074183301) (lf 3473755) (lf 11074183301) (lf 11074183301)) (node (lf 3691307043) (lf 7527136367765052981292) (lf 3691307043) (lf 3691307043)) (node (lf 97926090784102505085681668) (lf 8043735291414593568844) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 7305793440084505690132) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1302663) (lf 819749699509993516) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 9150449850652492824628) (lf 11611234469) (lf 11611234469)) (node (lf 129207314784459) (lf 9150666050922397696102) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040943847) (lf 7453277323980437848090) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256777031044682629126) (lf 13691347020) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 954863183272247350) (lf 12550824099) (lf 12550824099)) (node (lf 6107603027) (lf 972852292208754696) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 8560199067492894195748) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 105563585773596) (lf 1302559) (lf 1302559)) (node (lf 1581213) (lf 116561118134336) (lf 1581213) (lf 1581213)) (node (lf 16711885015) (lf 7674593209172499939340) (lf 16711885015) (lf 16711885015)) (node (lf 3522861) (lf 972881979022753848) (lf 3522861) (lf 3522861)))) (node (node (node (lf 9731907717) (lf 3424615) (lf 9731907717) (lf 9731907717)) (node (lf 7046750245) (lf 112161729380396) (lf 7046750245) (lf 7046750245)) (node (lf 56630687899719) (lf 1035940071327170636) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 7674593214670058078230) (lf 8121032807) (lf 8121032807))) (node (node (lf 5436088337) (lf 12080734260) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 954862083760619572) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 7969669054559328321544) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 747685502832132128) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563942551) (lf 16107233392) (lf 14563942551) (lf 14563942551)) (node (lf 31339772698647) (lf 7896071256936496496698) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972254741) (lf 8191327221019652587528) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 8781442903887011250214) (lf 3260685) (lf 3260685))) (node (node (lf 12819095707) (lf 8486421093999130017820) (lf 12819095707) (lf 12819095707)) (node (lf 12953575607) (lf 136352327729216) (lf 12953575607) (lf 12953575607)) (node (lf 120410617757850) (lf 7453367388276404027404) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244351) (lf 999913472794427448) (lf 3244351) (lf 3244351)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 1071984262045827128) (lf 155653)) (node (lf 1318945) (lf 954848889621086236) (lf 1318945) (lf 1318945)) (node (lf 12819325111) (lf 8634112159970596012096) (lf 12819325111) (lf 12819325111)) (node (lf 1576312102153994270) (lf 5682272796012252938260) (lf 1576312102153994270) (lf 1576312102153994270))) (node (node (lf 352267) (lf 3457387) (lf 352267) (lf 352267)) (node (lf 7046897703) (lf 8486457131592242069548) (lf 7046897703) (lf 7046897703)) (node (lf 98531217821735768159698950) (lf 14227898452) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 891795194289520662) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940557) (lf 1116991672963498036) (lf 14026940557) (lf 14026940557)) (node (lf 12819243183) (lf 8634040095779488186420) (lf 12819243183) (lf 12819243183)) (node (lf 936861435992506508) (lf 6051252706886319079432) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507124760752) (lf 7674638256163890004000) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14563942537) (lf 16644137080) (lf 14563942537) (lf 14563942537)) (node (lf 93696104730989123407855638) (lf 954865381221662778) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1531272257522401300) (lf 5903624713299868942348) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3260687) (lf 936839987327336486) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204359) (lf 3293515) (lf 8560262138778398425162) (lf 1204359)) (node (lf 2886000675) (lf 136349911810076) (lf 2886000675) (lf 2886000675)) (node (lf 12953575601) (lf 1080980466318344264) (lf 12953575601) (lf 12953575601)) (node (lf 15504007363) (lf 720657307998093332) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 3473785) (lf 112711552835717) (lf 112711552835717)) (node (lf 58826892337187) (lf 1080958476085919788) (lf 58826892337187) (lf 58826892337187)) (node (lf 57730333745223) (lf 131955757547606) (lf 57730333745223) (lf 57730333745223)) (node (lf 1630363545429098538) (lf 6272613645666841002010) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10403111059) (lf 102263910334522) (lf 10403111059) (lf 10403111059)) (node (lf 7583703057) (lf 9150666023434607001652) (lf 7583703057) (lf 7583703057)) (node (lf 14027448519) (lf 6272640657369000624136) (lf 14027448519) (lf 14027448519)) (node (lf 8121147447) (lf 7453232293481722200100) (lf 8121147447) (lf 8121147447))) (node (node (lf 120407194820755) (lf 94568469331996) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639543) (lf 9150566947541339553850) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151174) (lf 6272568601973985820684) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244315) (lf 7969786166841337839658) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 6778363941) (lf 7527091331768779194412) (lf 6778363941) (lf 6778363941)) (node (lf 14161633475) (lf 16643981384) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780423) (lf 8781397857995132813332) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647199) (lf 837755296490422279) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485861384) (lf 128658296356966) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13503521126143666995278) (lf 765696602806763546) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 117110136283283) (lf 116553870278663) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 981884780365283382) (lf 3959857203) (lf 3959857203)) (node (lf 12396716465226405969936) (lf 7305703361494888349704) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1949886) (lf 909817289648832548) (lf 1949886) (lf 1949886))) (node (node (lf 1279038238836817932) (lf 7822239228152575868956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12550758555) (lf 1035933474257174592) (lf 12550758555) (lf 12550758555)) (node (lf 999917328870719638) (lf 720652909951582220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3408169) (lf 7674701315354766327856) (lf 3408169) (lf 3408169)))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 8486367059599694495788) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 9150539935839179931724) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071984270166999206) (lf 8781695095570539806740) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1695919) (lf 1053936879865249836) (lf 1695919) (lf 1695919)) (node (lf 11879686285) (lf 12080185396) (lf 11879686285) (lf 11879686285)) (node (lf 8634058123378647646346) (lf 630578718380752904) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040911055) (lf 936833390257569818) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 14362435670) (lf 14429642899) (lf 14429642899)) (node (lf 1387139475112869908) (lf 8486466144289054965814) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14698586323) (lf 7305793433487435923464) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 765703199876530214) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 981870486714122268) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 117660629778496) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 8560054939110678544396) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3506485) (lf 1044942872669356088) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 155659) (lf 3342661) (lf 7674737355146901635140) (lf 155659)) (node (lf 1297071879269629980) (lf 9150539909450900865052) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12819292319) (lf 13690830920) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 6125012668180596998164) (lf 14967070879) (lf 14967070879))) (node (node (lf 1400971) (lf 3342703) (lf 1400971) (lf 1400971)) (node (lf 7046832165) (lf 9150548925446248644652) (lf 7046832165) (lf 7046832165)) (node (lf 963883583311200390) (lf 136353669906516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584161865) (lf 8191210135125922136086) (lf 7584161865) (lf 7584161865))) (node (node (lf 11879587985) (lf 963870384875814966) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 8486484157588052852788) (lf 16040452267) (lf 16040452267)) (node (lf 1695823) (lf 7231844327605877866504) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 891800691847659552) (lf 974931) (lf 974931))) (node (node (lf 118757323341960) (lf 128652189450340) (lf 118757323341960) (lf 118757323341960)) (node (lf 100617327796375) (lf 1035930175722291258) (lf 100617327796375) (lf 100617327796375)) (node (lf 118761551708356) (lf 6493920523659648335884) (lf 118761551708356) (lf 118761551708356)) (node (lf 3195157) (lf 1071947978161717286) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335435) (lf 3457357) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 8634112140179386712092) (lf 15235063971) (lf 15235063971)) (node (lf 106115624206496) (lf 1080981565829988424) (lf 106115624206496) (lf 106115624206496)) (node (lf 1053968771877191842) (lf 7674566191972782178324) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 7527046280383705464964) (lf 3416479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 8855491092258906521644) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 57729796874309) (lf 128657491050586) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407411962027) (lf 7305631313796454940698) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14161240211) (lf 105562176553024) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 8855274924974350483510) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972619) (lf 7231871349203642138632) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 7969759141945038684196) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 8855211860285916020764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 131953878499386) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 6125012663782550487052) (lf 119311441748119) (lf 119311441748119)) (node (lf 3375389) (lf 972870983906426922) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9463472261) (lf 3178841) (lf 9463472261) (lf 9463472261)) (node (lf 98967590576290) (lf 819749696892747820) (lf 98967590576290) (lf 98967590576290)) (node (lf 46734412128323) (lf 136347495727176) (lf 46734412128323) (lf 46734412128323)) (node (lf 108203214755541699262988326) (lf 7231916391796985692180) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1187975) (lf 85770967253020) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 136355146301546) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13503516619794991923246) (lf 7453250302382673575962) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295408773) (lf 119856096297032) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 1116992771199664182) (lf 12282405043) (lf 12282405043)) (node (lf 114912791199888) (lf 8560081958509419560968) (lf 114912791199888) (lf 114912791199888)) (node (lf 991345) (lf 1044925280483213348) (lf 991345) (lf 991345))) (node (node (lf 86322065875085) (lf 8486322014807327686684) (lf 86322065875085) (lf 86322065875085)) (node (lf 855786745484361882) (lf 7822338327135587500096) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 66526426882121) (lf 7674566187574735667212) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195179) (lf 8560172052492199690288) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 3391845) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 918828887084433452) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 112163408068740) (lf 8486484170782192386124) (lf 112163408068740) (lf 112163408068740)) (node (lf 1908841) (lf 8559982887014198624278) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 819754097556504628) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1080962874132201524) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 666607515399782408) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 8191210137324945391642) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 819211) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170901) (lf 12214632502) (lf 12148170901) (lf 12148170901)) (node (lf 14430134467) (lf 8560172030501967134728) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 7010555472807673069606) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 1053928081825792028) (lf 6375596055) (lf 6375596055)) (node (lf 11732417495893935505438) (lf 119859653066816) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066955) (lf 8560081960708442816524) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359035) (lf 972886377069330488) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3260743) (lf 7969930296323065118788) (lf 548883)) (node (lf 12953329823) (lf 8634040082585348653084) (lf 12953329823) (lf 12953329823)) (node (lf 35738356228129) (lf 1080976068271767624) (lf 35738356228129) (lf 35738356228129)) (node (lf 1859683) (lf 7010456383720266088468) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 3391859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825606665) (lf 8855419034664868462636) (lf 3825606665) (lf 3825606665)) (node (lf 8486466157489704943750) (lf 8634112170965712289876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355549880550) (lf 8560172038198548529174) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1204243) (lf 12214951990) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 126455917625396) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 6493992579054663139336) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 7305766425083811184672) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 1117021359777448042) (lf 50031738724379) (lf 50031738724379)) (node (lf 100617260679318) (lf 112162668904506) (lf 100617260679318) (lf 100617260679318)) (node (lf 118761551593620) (lf 7305577262904345001996) (lf 118761551593620) (lf 118761551593620)) (node (lf 3162391) (lf 7453367402570055188518) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 12013887651) (lf 6715425585324827770924) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1035947767908483144) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 8560027921910960783380) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 139271) (lf 100064618266635) (lf 139271) (lf 139271)) (node (lf 129204227498147) (lf 7896026217641687826484) (lf 129204227498147) (lf 129204227498147)) (node (lf 57729259970569) (lf 1117012562409193562) (lf 57729259970569) (lf 57729259970569)) (node (lf 130857656139946) (lf 738675005042491418) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 29139004465157) (lf 981890277923356683) (lf 29139004465157) (lf 29139004465157)) (node (lf 864788446912544912) (lf 7896071254737473241142) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040845519) (lf 7969741112153366380552) (lf 16040845519) (lf 16040845519)) (node (lf 8120901689) (lf 7305703376888051138596) (lf 8120901689) (lf 8120901689))) (node (node (lf 1286173) (lf 7822230220953321111580) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 9150639005135377612858) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122609976631495) (lf 7231817308207136849932) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211553) (lf 891809487940681776) (lf 3211553) (lf 3211553)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 10000375941) (lf 10000375941)) (node (lf 98967590576260) (lf 102266124582956) (lf 98967590576260) (lf 98967590576260)) (node (lf 55531042054213) (lf 1080992560946430024) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777095) (lf 891794094777892884) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1302667) (lf 10470121500) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 864790091213045812) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 1080992560946430052) (lf 129206509478091) (lf 129206509478091)) (node (lf 132507192058031) (lf 8560054946807259938842) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 126452897726536) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 9150503894947532996662) (lf 12550856883) (lf 12550856883)) (node (lf 131955422757008) (lf 891787497708126216) (lf 131955422757008) (lf 131955422757008)) (node (lf 3162371) (lf 8560172045895129923620) (lf 3162371) (lf 3162371))) (node (node (lf 10805813389) (lf 864776895194464284) (lf 10805813389) (lf 10805813389)) (node (lf 1532061) (lf 8633995066380284166208) (lf 1532061) (lf 1532061)) (node (lf 1549304248486494280) (lf 8560027917512914272268) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3375405) (lf 882809985133166648) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4899020805) (lf 3539301) (lf 4899020805) (lf 4899020805)) (node (lf 3288653861) (lf 1080958476085690412) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 128656551526476) (lf 1630279) (lf 1630279)) (node (lf 7047274597) (lf 7674584207470803320854) (lf 7047274597) (lf 7047274597))) (node (node (lf 3288473609) (lf 981883684142137396) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 8633995059783214399540) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104460) (lf 7231799291609604079624) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 62129454063665) (lf 738678303577374752) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10134659209) (lf 15704580202) (lf 10134659209) (lf 10134659209)) (node (lf 1499191) (lf 1035927976699265078) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 7969930263337716285448) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3178765) (lf 7674638259462424887334) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 7896125283639350624284) (lf 12819112095) (lf 12819112095)) (node (lf 106115691405487) (lf 126456722931776) (lf 106115691405487) (lf 106115691405487)) (node (lf 122060489244874) (lf 909804095509299212) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506491) (lf 936859778536783928) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3490121) (lf 8781695121958818873412) (lf 1138821)) (node (lf 864779649745649808) (lf 10469802012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35737953509409) (lf 14227767368) (lf 35737953509409) (lf 35737953509409)) (node (lf 7181492323) (lf 6051252713483388846100) (lf 7181492323) (lf 7181492323))) (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 10920940896786848202788) (lf 128654404042796) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 40136939708425) (lf 8855419057754612645974) (lf 40136939708425) (lf 40136939708425)) (node (lf 16644964585) (lf 8560226081394077073430) (lf 16644964585) (lf 16644964585))) (node (node (lf 10134659219) (lf 102263910105146) (lf 10134659219) (lf 10134659219)) (node (lf 3288702993) (lf 1053941275965554740) (lf 3288702993) (lf 3288702993)) (node (lf 6375989319) (lf 7453223270889304653832) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 6494001601647080685604) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 7084324429206577840156) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3825655861) (lf 8043744288718243676218) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 8191020978444014092300) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293463) (lf 7674737338654227218470) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 3557072931) (lf 98967589650476) (lf 3557072931) (lf 3557072931)) (node (lf 15235326147) (lf 819272) (lf 15235326147) (lf 15235326147)) (node (lf 65428391796839) (lf 7231871355800711905300) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 253963) (lf 810733704162213916) (lf 253963) (lf 253963)) (node (lf 8633859947400709554314) (lf 8486322028001467220020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 15435874404) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 747682204297248794) (lf 1957999) (lf 1957999))) (node (node (lf 10182981059645083369476) (lf 12886040640) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1080969475564880016) (lf 8486367065097252634678) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12396576851988690042896) (lf 765686707202113544) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040024) (lf 8781442902787499622436) (lf 2040024) (lf 2040024))) (node (node (lf 18143888187405) (lf 8633886960198017777692) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325099) (lf 963875879145504832) (lf 12819325099) (lf 12819325099)) (node (lf 999917878962176198) (lf 8781343810401557757964) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211559) (lf 1044931877552980016) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3490139) (lf 13221666949) (lf 13221666949)) (node (lf 3691372583) (lf 7822284272944942678060) (lf 3691372583) (lf 3691372583)) (node (lf 97926681079912863791333380) (lf 116561923440716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 7674755343157132083220) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433735) (lf 837764098019508268) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 918833285130944564) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314768067) (lf 5460866824533992112136) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 7674638252865355120666) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777044238822162438) (lf 14228185172) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12550824083) (lf 8634031089679745056822) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 999873890375630856) (lf 6107619411) (lf 6107619411)) (node (lf 3260675) (lf 8560226089090658467876) (lf 3260675) (lf 3260675))) (node (node (lf 2214846491) (lf 864776897073512476) (lf 2214846491) (lf 2214846491)) (node (lf 1482925) (lf 954868680830386240) (lf 1482925) (lf 1482925)) (node (lf 16711885013) (lf 765688906225369100) (lf 16711885013) (lf 16711885013)) (node (lf 3375413) (lf 1044939574134423608) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79174032212100) (lf 3457383) (lf 79174032212100) (lf 79174032212100)) (node (lf 3825606695) (lf 8486421102795223040044) (lf 3825606695) (lf 3825606695)) (node (lf 98530627489893313900199942) (lf 9150621000632472748108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 8560036930209727168534) (lf 7047274569) (lf 7047274569))) (node (node (lf 5436219409) (lf 98962757812235) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 8486457135990288580660) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 5903651732698609958920) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507191877809) (lf 7674593220167616217120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563860617) (lf 16107044875) (lf 14563860617) (lf 14563860617)) (node (lf 34638307680279) (lf 8043645209526441345082) (lf 34638307680279) (lf 34638307680279)) (node (lf 1531272257522516036) (lf 8560262102494514708488) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3326221) (lf 855775192826708006) (lf 3326221) (lf 3326221))) (node (node (lf 14966579355) (lf 8633995046589074866204) (lf 14966579355) (lf 14966579355)) (node (lf 12953575599) (lf 1035933474257403968) (lf 12953575599) (lf 12953575599)) (node (lf 999919527894007962) (lf 7674728317161321299980) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277119) (lf 1044949469739221048) (lf 3277119) (lf 3277119)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 8560172060188781084734) (lf 286725)) (node (lf 35736342749213) (lf 8486457122796149047324) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325103) (lf 9150620994035402981440) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 6124994653782087483412) (lf 14967070935) (lf 14967070935))) (node (node (lf 614411) (lf 3506539) (lf 614411) (lf 614411)) (node (lf 7046750217) (lf 8634031084182186917932) (lf 7046750217) (lf 7046750217)) (node (lf 127007486173379) (lf 126458065109076) (lf 127007486173379) (lf 127007486173379)) (node (lf 8121032805) (lf 936831191234314262) (lf 8121032805) (lf 8121032805))) (node (node (lf 10805715081) (lf 864791193341919286) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 9150548929844295155764) (lf 16040468655) (lf 16040468655)) (node (lf 114362968260748) (lf 6125039683181291503624) (lf 114362968260748) (lf 114362968260748)) (node (lf 1085498367650955440) (lf 8560081971703559094304) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 87970997764232) (lf 126452897726564) (lf 87970997764232) (lf 87970997764232)) (node (lf 93696104703966975552176150) (lf 981886979388538938) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307530437) (lf 6051198665889813790732) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293455) (lf 972868784883171366) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335431) (lf 3342667) (lf 8560262142076933308496) (lf 1335431)) (node (lf 11208532131) (lf 1035913683048103964) (lf 11208532131) (lf 11208532131)) (node (lf 12953575585) (lf 1117009263874179144) (lf 12953575585) (lf 12953575585)) (node (lf 15504007331) (lf 7010483405318030360596) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552966797) (lf 3539321) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 1116987273641754668) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166964745) (lf 136353804124246) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 720660606532976666) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 1053944574500093963) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 837769591081353270) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966989007) (lf 6494001586253917896712) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 7674593222366639472676) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073901723) (lf 774704904525938716) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362543157) (lf 12483067962) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038939215052822) (lf 7231799293808627335180) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3277083) (lf 8560081977201117233194) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 6778429477) (lf 7822239236948668891180) (lf 6778429477) (lf 6778429477)) (node (lf 15235375299) (lf 126450683117640) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 6494019607249497178132) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 864776894657298439) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 9150422829054728552500) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 131956831289446) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 7010528444612839030810) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147990677) (lf 116557292929096) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 12214403126) (lf 3557187619) (lf 3557187619)) (node (lf 132505178595533) (lf 7453277314084833198088) (lf 132505178595533) (lf 132505178595533)) (node (lf 1818814) (lf 936838887815708708) (lf 1818814) (lf 1818814))) (node (node (lf 88521223397525) (lf 7896026204447548293148) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 1053947873035092032) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777753) (lf 7010483400919983849484) (lf 1777753) (lf 1777753)) (node (lf 3457321) (lf 7305793455477668479024) (lf 3457321) (lf 3457321)))) (node (node (node (lf 319495) (lf 3342687) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 8633941012189639344172) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289221) (lf 8043744298613848326220) (lf 117111747289221) (lf 117111747289221)) (node (lf 1044962122311188646) (lf 5903651740395191353366) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 7600842271574581133446) (lf 1053936880133685292) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11611185293) (lf 98962757976116) (lf 11611185293) (lf 11611185293)) (node (lf 8634058124478159274122) (lf 5682263782215928414216) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 972862187813404698) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282224791) (lf 14630871130) (lf 12282224791) (lf 12282224791)) (node (lf 1387137825643986964) (lf 9150548930943806783542) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14295916739) (lf 7674728314962298044424) (lf 14295916739) (lf 14295916739)) (node (lf 3482023) (lf 7231889380094826070054) (lf 3482023) (lf 3482023))) (node (node (lf 4228112411) (lf 10469572636) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244535) (lf 8486466149786613104704) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275482) (lf 792710503989641228) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522869) (lf 1071964470836232248) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286731) (lf 3162439) (lf 7969885260326791331908) (lf 286731)) (node (lf 1297071879269629968) (lf 8043744272225569259548) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 7084410014100092207262) (lf 112156897542216) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967038159) (lf 6272586620770541846548) (lf 14967038159) (lf 14967038159))) (node (node (lf 1663115) (lf 3457393) (lf 1663115) (lf 1663115)) (node (lf 3825508361) (lf 119858310889516) (lf 3825508361) (lf 3825508361)) (node (lf 1035941177349128326) (lf 1035944469373681748) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121032777) (lf 8560145016600784257046) (lf 8121032777) (lf 8121032777))) (node (node (lf 14027071633) (lf 981884780365135883) (lf 14027071633) (lf 14027071633)) (node (lf 12819226791) (lf 8855419039062914973748) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 7305631303900850290696) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 936836688792453152) (lf 974899) (lf 974899))) (node (node (lf 118757994446984) (lf 131948912345099) (lf 118757994446984) (lf 118757994446984)) (node (lf 105015642742935) (lf 1053944574500208698) (lf 105015642742935) (lf 105015642742935)) (node (lf 118761551708308) (lf 666609714423037964) (lf 118761551708308) (lf 118761551708308)) (node (lf 3227925) (lf 7674701309857208188966) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597579) (lf 3490125) (lf 1597579) (lf 1597579)) (node (lf 11476983971) (lf 8855491083462813499420) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 1117010363385823304) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 6125057704176870785044) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 7527046286980976582794) (lf 3383707) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 9150666019036560490540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535120437257) (lf 131956025983066) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411765419) (lf 7674566195271317061658) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7748434236364146507923) (lf 105562444988480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 9150422830154240180278) (lf 132504104607917) (lf 132504104607917)) (node (lf 16040714443) (lf 7305658325498614562824) (lf 16040714443) (lf 16040714443)) (node (lf 8121147481) (lf 8560054952304818077732) (lf 8121147481) (lf 8121147481))) (node (node (lf 8043618172539944263818) (lf 9150359765465805717532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576115739) (lf 136351925076026) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610110881991) (lf 6272586616372495335436) (lf 122610110881991) (lf 122610110881991)) (node (lf 3440925) (lf 1044928579018096682) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3211609) (lf 10000343173) (lf 10000343173)) (node (lf 94569074278532) (lf 8633895976193365557292) (lf 94569074278532) (lf 94569074278532)) (node (lf 55530505150531) (lf 1053968763756265544) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407277777123) (lf 7453277320681902964756) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302673) (lf 85771235688476) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 7896071253637961613364) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090855) (lf 7674611231267590848538) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295670933) (lf 1105992) (lf 14295670933) (lf 14295670933)) (node (lf 12550840499) (lf 7822338321638029361206) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823360118928) (lf 8781442887394336833544) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991297) (lf 1071946878650089508) (lf 991297) (lf 991297))) (node (node (lf 10537361557) (lf 8633895967397272535068) (lf 10537361557) (lf 10537361557)) (node (lf 1581243) (lf 112163071557696) (lf 1581243) (lf 1581243)) (node (lf 66526426865737) (lf 6125057699778824273932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244331) (lf 7674737344151785357360) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 3424613) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 954857684640268332) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 116561454579844) (lf 9150566957436944203852) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454243941) (lf 8560009908611962896406) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 864790088797028363) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1116991671688036404) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 7231790284410349322248) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856913457) (lf 8560172040397571784730) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782145171) (lf 1138788) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 128655075131446) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 7674737322161552801800) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 7231916401692590342182) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 1080949679992668188) (lf 6375858207) (lf 6375858207)) (node (lf 11732417495893667069982) (lf 8486484164185122619456) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066907) (lf 855760899175546892) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 999907975236206648) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3293511) (lf 8560226106682844512324) (lf 548899)) (node (lf 10805813393) (lf 8855401011470265925660) (lf 10805813393) (lf 10805813393)) (node (lf 35738356162593) (lf 1117004865827602504) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 7231817312605183361044) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000833945388945089052676) (lf 3424627) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7046897713) (lf 9150566939844758159404) (lf 7046897713) (lf 7046897713)) (node (lf 44535120453701) (lf 9150621005030519259220) (lf 44535120453701) (lf 44535120453701)) (node (lf 16108036326) (lf 7674737329858134196246) (lf 16108036326) (lf 16108036326))) (node (node (lf 1543675923) (lf 100064618643510) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 128654940913716) (lf 4362477615) (lf 4362477615)) (node (lf 5302214727) (lf 738665109437841416) (lf 5302214727) (lf 5302214727)) (node (lf 1666396739890462770) (lf 7305793446681575456800) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85231410240267290920763402) (lf 6641602571436743295004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104465886920854) (lf 9150503897146556252218) (lf 104465886920854) (lf 104465886920854)) (node (lf 1761367) (lf 7453151215494289850380) (lf 1761367) (lf 1761367)) (node (lf 3211543) (lf 7674728331454972461094) (lf 3211543) (lf 3211543)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 7527082324569524437036) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 1053962166686400584) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 6272640663966070390804) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 253969) (lf 112159246352395) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 8043600170231632674868) (lf 129205167038635) (lf 129205167038635)) (node (lf 57730333810761) (lf 8634112174264247173210) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857655943338) (lf 7453223280784909303834) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801187861) (lf 12885426183) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880044) (lf 8043645207327418089526) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1712209) (lf 8560036922513145774088) (lf 1712209) (lf 1712209)) (node (lf 13872496543862660726840) (lf 7453277329477995986980) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 18143888236565) (lf 98966515908636) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 9150666026733141884986) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976631447) (lf 7305604284502109274124) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244321) (lf 909823886718599216) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 9150422824656682041388) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1117021358502264904) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777063) (lf 936830091722686484) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433739) (lf 1116978478823964700) (lf 1433739) (lf 1433739)) (node (lf 11879686315) (lf 8486367063997741006900) (lf 11879686315) (lf 11879686315)) (node (lf 120410282221763) (lf 1117024657037197412) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194319) (lf 8781415875692177211418) (lf 16175194319) (lf 16175194319))) (node (node (lf 47830836371475) (lf 128652189450312) (lf 47830836371475) (lf 47830836371475)) (node (lf 12282388643) (lf 8043735279319965663286) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 909801896486043656) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 7674737337554715590692) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 7527136358968959959068) (lf 10537312397) (lf 10537312397)) (node (lf 1581237) (lf 9150503900445091135552) (lf 1581237) (lf 1581237)) (node (lf 136903762043093) (lf 747674507715854348) (lf 136903762043093) (lf 136903762043093)) (node (lf 3440941) (lf 891817184522125368) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4899086345) (lf 3359079) (lf 4899086345) (lf 4899086345)) (node (lf 3825524773) (lf 1116987273641525292) (lf 3825524773) (lf 3825524773)) (node (lf 47833655337027) (lf 131955086458956) (lf 47833655337027) (lf 47833655337027)) (node (lf 7584161895) (lf 8560027923010472411158) (lf 7584161895) (lf 7584161895))) (node (node (lf 5435957257) (lf 12080701492) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 9150503893848021368884) (lf 4228243499) (lf 4228243499)) (node (lf 1495237412451287052) (lf 7305586267904576503816) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 13577312605488242360368) (lf 8560027928508030550048) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14563860629) (lf 15704342539) (lf 14563860629) (lf 14563860629)) (node (lf 34638441930791) (lf 9150639002936354357302) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 8560226073697495678984) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 112160655638556) (lf 14966595743) (lf 14966595743)) (node (lf 12953575611) (lf 128655746220096) (lf 12953575611) (lf 12953575611)) (node (lf 122060489244826) (lf 936825693676175372) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522875) (lf 1044946171204288568) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7969930297422576746566) (lf 1204357)) (node (lf 1335331) (lf 126454307012636) (lf 1335331) (lf 1335331)) (node (lf 4362543153) (lf 116554944118856) (lf 4362543153) (lf 4362543153)) (node (lf 6913024035) (lf 6125039689778361270292) (lf 6913024035) (lf 6913024035))) (node (node (lf 112710479126669) (lf 3375481) (lf 112710479126669) (lf 112710479126669)) (node (lf 10920940896786177097736) (lf 131952938975276) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 48933703852103) (lf 14362116182) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925227) (lf 8560289131788860375062) (lf 1925227) (lf 1925227))) (node (node (lf 10403094675) (lf 981886979388424203) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 1116991671688265780) (lf 7583703085) (lf 7583703085)) (node (lf 7449731143) (lf 7674584199774221926408) (lf 7449731143) (lf 7449731143)) (node (lf 15168323762) (lf 747687701855387684) (lf 15168323762) (lf 15168323762))) (node (node (lf 120407194837147) (lf 774704902646890524) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136309) (lf 117660227125306) (lf 66524279136309) (lf 66524279136309)) (node (lf 47834326425623) (lf 8559955859918876213260) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326231) (lf 8560181054193896308774) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 6778298403) (lf 8633886968994110799916) (lf 6778298403) (lf 6778298403)) (node (lf 13624729795) (lf 15435874376) (lf 13624729795) (lf 13624729795)) (node (lf 61029942616135) (lf 7453232284685629177876) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385035) (lf 819740897712504839) (lf 385035) (lf 385035)) (node (lf 8633913991695816810634) (lf 8633895980591412068404) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99135754527527676485877828) (lf 15704342628) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856929895) (lf 7453232287984164061210) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182981059645553156100) (lf 105562445217856) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1080969475564863632) (lf 8633941017687197483062) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 101553901283135817486237712) (lf 7674611221371986198536) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712007896) (lf 855774093315080228) (lf 16712007896) (lf 16712007896))) (node (node (lf 10477894764999764770828) (lf 9150395794262824747036) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12819325083) (lf 981890277923422272) (lf 12819325083) (lf 12819325083)) (node (lf 999917878962176150) (lf 6051252709085342334988) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227943) (lf 1071953475719856176) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3162463) (lf 13221798021) (lf 13221798021)) (node (lf 6912598055) (lf 7896071249239915102252) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115941660810297348) (lf 8486457149184428113996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127008828350631) (lf 8781559987581718446100) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695879) (lf 11543085067) (lf 1695879) (lf 1695879)) (node (lf 11611234445) (lf 954862082686779444) (lf 11611234445) (lf 11611234445)) (node (lf 8043708269824413548682) (lf 5682227753418909384712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994799) (lf 855768595756941338) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10256777044239291965446) (lf 14228217940) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 6863008549520194945170) (lf 8043744286519220420662) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586627) (lf 1044909887320424456) (lf 6107586627) (lf 6107586627)) (node (lf 3285391) (lf 8560262117887677497380) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 8633941003393546321948) (lf 2214846487) (lf 2214846487)) (node (lf 1482909) (lf 8634031095177303195712) (lf 1482909) (lf 1482909)) (node (lf 136354006221012) (lf 7231889365801174908940) (lf 136354006221012) (lf 136354006221012)) (node (lf 3391797) (lf 891820483057057848) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1138699) (lf 3359083) (lf 1138699) (lf 1138699)) (node (lf 3288653833) (lf 9150503889449974857772) (lf 3288653833) (lf 3288653833)) (node (lf 98531217785703672605851654) (lf 9150639015030982262860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 7674638250666331865110) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940489) (lf 98965375451188) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 8634031088580233429044) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 6051225685288554807304) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789224625) (lf 792721499105919008) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805747849) (lf 16107266160) (lf 10805747849) (lf 10805747849)) (node (lf 34638307581975) (lf 105565599039546) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531272257522515988) (lf 8781695088973470040072) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162383) (lf 882796790993584166) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 7896161312436369653788) (lf 12819095703) (lf 12819095703)) (node (lf 12953575583) (lf 1053947873035321408) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 7969876222341210996748) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 1071971067906097208) (lf 3309887) (lf 3309887)))))))
set_option maxRecDepth 524288 in
private def p39986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1236038848ca0e710fc83951b380a241628d8c10b220546be1899128a35b020c08c81b7032d46ae3148036a3530b448d3c7e30fb322443ec5137a26e08228d2c04d01fe415a24ac07109291d263688748a347043c2a747ff90ca1ffa8d0c27d23411efe3df889d0ff546861418d46904f2004413519f8eea1e8645487a0a33b020407782cd008a02520acc11702b1466e04581fd231546663a8820ea32f07cc0735195844e093a3e6c7cd055d40fe046903ea32714c43354785809a01f2064c78501914646084918f804e008403e518d82221494073518b8222462629380e6a30f444404c479191121e428c2c6f30a7d460e20b8208a303021488f517f901e1daa886c063010e44348af517d8f4620428acc64922a7225443c4813a26e083a3c1c43522a51dfe0648783113a204c3bf88a90ed6128c8ac9160a2f704448bb5179902220864558820a2ef023418080e689c7023c27151758662039a8b8c06322e1438606490e102b545ce064877f0f0622a444e876b102645c603c800908f945be081916c89cf023c2735055a0aa150a8b6c06f0606039a8b5c4af0a79459e0f3808322cd45a60319158a2cf046c1bf911ea2cb034c19e5163807602628afc50f00c610d48af516180c6457e251847ea2bb20c429f515b8a92039a8acc00900f11e263c480c8a2af018c0ad515582ce0e4a8a9c6a109a145461f38208a29f1dbc41a48ad8efe032244ac8ad112a1c5a8a6c6ff0679452e0318041096a01e23fec8890ff9452637f8338a28f1e643d250f38032032487987588fa321943e850f7811a43da8a2c0e50aa5202644e88089033200440c51438df60cf2863d0c72255444688880c88f031e0406450f58762032487a8196a0a703242a190530efd45061838700a27f00f403180f3036e01e43c68138a27b040c19a513b80c603ac04a807922731dbc3bc42a987620aa286ec06f21b91fbe45687eea26f1e643db5135907620043be513382060b8c19a51198112040c17191188ecb1d9441d5131860609aa3e3c7e311221f1a86ec30321b91e1e3c380c8907f22b441f512f868a0d92896c345076d44ae1a283628f1b1e34455876ca25314a4073510f81fe443a893c195223b0d1488e47cd819243cc3e647cb91521f2a892c2250c8e0992891c89d0f7d44863db876f913a1dba88fc065019243840b0511d86c642dc1db47ed915e1fb23bbc8ab0eed446e31990718e2e41c4435511980ae02a288bc8ab0f9944560ee81b92227032404b91118efe22a43ba510f81120134054510d90321d9606487650f11442e3c180c8a21322744095107886a1684242510580ca1d7a881c05120ad44060328158a1ff023c87ec52301cd43ee87080c88ebf1d7c0644799913a1e62870c799113a1e0a3afc75f0f091e5645487948f4f0324870876a8f3722243d3475f8ebe1e6c0ac50f983ca05623d1c8ab0f4543de11482c2901f22a440750f58f4643ce4558780a1e30824877c0c921c21eca0d7c08b035d43b606783348eaf03243bf875721d71ecc10547c18f3622243e050e98f2a22a43b550e7841204e4872c7b521c722ac3c65071915e224a12ac08d04a91f0e04790708ec31d843e14881915a220212ac30b057d0936126802104a906ce045812503654386454877ea1bf01bc18790dd844e09aa447c06f061e089c13647678ece223a86dc023006a092a86cc0532091435e13e864aa1ab022c0d950d38da61d12868c16b06ae0e4a85bd0b70fd9433e2eb873ca19b08c4119871ea19705ac1ca50c9813e142a0e0c1950381431e45087df915a1f7a862c10f0439430e393847b0b4943061158036a17f0c8c55250bd80ae093a3f4c8af0fd142ee2b185d9217305242c750b7915e1f7285ac55b0afd42ce1a182610705225e44b8716a163152438248419146210242bc857115e1eb23b4c76910ae1792857c5e7076e42b642e88690fe942ae45788568e731a4439c50a9821a0cd2853c195077142962f390a38e2e21644518896a143169441e8849915e212284fd0990e3d42763d787e191461f8284dc3330656039a84cc031006618b284bc237061a0af284ac30b0575424e18482bc8aab156c2b0845b0032201445487548a97152c0698554a1231724847c5590af9423600f803308d5422e11482db057542262dd85b5025d414621f9050a10f023c295843f09cd42168428d75094235c2842d0811aee12946b750838a6208042dd86128ff322a43fc5081896e127c6b9507f8b82419a000c009000a0004288849f0b3a11f40ad907d902a41ee444879aa0f3123c83bc6510e3d41d606c80df006d08ae115822d0e3d41ce038852b091941c629684e6a0df1c04384830720db14d4073506b8e3216fa834c52720cf07dc30950658a1e1502831c033087610f40a9836f0e3d217e454885ea0c3033406d821ca0bf149c2a9505d867a416e070821ca0b301ac084807ca0af01ac03e5055901e414e4548830a0a3023c29584dea08b023c21c9044a09f1494826c071086e123a825c5250aa54126035810b00f9411e0358525091d411627d852309bd410e292848ca08316dc2d4818aa07f0c3415f503d845e0aea436c8ad10d940ee26585eaa07304b40d650379916172c65250358ace15a401b503386960f9c1da50318aba1792817cbe50b9a2f02816c26107420a72815c53918f1) (ReplayFast.packedGroup 6 0x18fc23f52bf81ca034c8c7d18f04d94af60fc812502e14aee2d792b98a62124a954c52b255143ee0ef90fb02bd4ade0fd83cb0616103a95ac30306710cfe08180ac866f0cfc0688336a567185c31952b190ee21aa88dc61722354abe2b585f6a55b047c0d552ab8aca1632954c43f091d4a9e318847390d2220a234c469004611ca952c10501594a8e02c84ff087211aa950c7e706c54a7e2b2858ea53b20fc43686310e2215f294dc5650b254a662b18590a52f158c2c75295869a0dca3eac87f0fa94a4e85b912ea523136c2fa528f834617da946c5650be945d61949174a5171b640735289826e07123d6c7ed0f594a1e15b86b4a50b0cbc3825283868a0ee2940c087010a49fe30c86a6a4fb156c2f5527b810e146c40f5279811204040735277803e092a8ffc4370919454e8a9864a9ddb08248ff80949d1b01640554e6b87620fc2734ce6903ca3a32734ce6b1cd207b47764e6b83d6079c0f78e6a9d1b07a40f38e8ca4eb07dc0879188a4e701942d088a920fa0582938c04300ca03b4936815924df1e543ba526d837a0252935c6230d6549a617884170f0e1ffc1f5526781de13bc0238098a4cb03bc27780472101498e020849d08fe49868bf80789f9712742538fcaa4bf0134055525d860e1bf429486e8a4b715ac2fa525983f204940d552578bde40e292ac3792201494e04a91ff04154946095834f0355493e084924d80a6415a925c1eb06fe4402924c1710b620642923c4370b7647a2922c1ab035e04b42fa52438b2e18128d5c62b2355490632d871ea47f18b438f523d8886110438f50f5810a0bdc87a47cd810a0bdc1d887cc8fef1fdc1da523b90c6181291cd10d08d548de292848e90b321ec42c85e4a46b1b5c3a15233860a0cd2918c305021a10a419a522f86c204e28a6c111229948b6289881ea45710dc2d99042a45301b40ff80e6a44f00ec25784f100f244e689c8096a44b1b843a150eb8f2a43aa911c01d20ad488636886b6a43f013c82b521d8ffe0fba90dc3070df60ce290cc3b107d9465e0369196a3b7476c03c521785f2442a90ac0e50a99484e1838744a4231bfc2a9520f8406103a906c3b103ce065a905c3050406462a904c20320d9481e31186b8a40b10c423e411d823a05c2901c05f08d546be0ff806d235d4806105809723ff1ddc3da51fd8b1647ee886846ea3f30dec87c51f787161c7a836c31320d947b629891eca3eb025409c91f38f1e1de28f8c1b9041547be8a7853ca3db16ec24951eb886e16bc8f4c5310919479e3d08198a3b7476c3b851e589d215328f1d1c9027144563b7878f0f32445403c51e1868a0ed28efc6eb0d2d47762788096a3b71ee410551d982b61f0413251d782b641ec3ae51d58a02474e292854ca3a310dc23551cf806a11b28e6c22b049d472e88e8138a3931e543c551c78b4205828aec81f22b91fde3fb8716a38b15ec09d51c38a6241328e0c15b228e06628dfc5970c2546f61158252a31b14cc8265187820208728b5c7630fb9459e20783130e85458e125822d0d71458602b810105ce455e0ea80a8a27f10dc236513b820a14040565125886e11ba88ac13b0b92056a886c43d08761c7a883c7e90fb94216087854ca10302048c3455f81da44522aac55f0aa941e60389078a0c70174831505d8a2e4432154c085055122c607b916a915f144c2a14783810e1e0a456c2fb22cd22ae03491249153146488348a3823244fa44ec0812275226e33690849133043482e415983be05623c2c06b0f0901f6038807c912f01c48c6489183be455a446c51122c1222e0409162911312e4840407980c601e20cbc083032d026604080988137020404d42ab810a0aaa0ccc08303310676041819c890301a4240447f80d211fa04ac0810129133e04384ce88fb01a423e448580d21212241c06909050996033826482c301940b0415b80ca056a0aec06502b9057e032815e899b021c26640978102025a157c085055d134604384d0855b0214156419b8106066a43dc8a3112d21be451887a90d3228c437475b913a1d6a428c89d10a11e3e44e878e903f22a4456475591521d52401c8a9103d1fde40187f68fcf200c3f347db90061f6a3e4c8030f912176434885c908b21a4422482f90d220ba40ec86910391ec643487b0910b2244442487d912221f2416c891105921c644888708ec722bc3b1487f915e21fa43bc8af10ed2006400888c90cf200443348559002215241dc80110752036400880c90cb219444548639112218a429c88910a51ee644487b88eb322ac3ac48079156201a3a9c8b10ea51c5e44d87169127226438b476391261c5a00cc76300311d763ae80188eb71d6c00c47598eb200623aac755003146ee1d881e705ee0faa87cc11b00ca43e28d6c1dd235944c60379130a12f023484b5093811a424a84ac08d2129422e046908aa373017c82b504380e2410a8dbc10b209546d6087905e89bf023c26f40b1811202c2056c089015909ae037826a89c3023c27044e5811e1392139c06f04e509be037826e84db01bc136427180de09c2161c08d05850aee04682ba857b023415e42bf811a0afa81ec08d20790b0604682c0891f01c4247417180da05c2055c089015502a604480a8815f02240575039811640e20d6c08b035906ae04581aa8363022c0d8449180e21242249c0710925)) (q (ReplayFast.packedGroup 6 0x41429bdc2f504c9470602e846ca2c707ac0b0432583ca046c0db91c0863b01a432380870d42089418e82ab0fa6445c4008781064a1b1a18ec31f063a458c3635379839e4ab29bbc52f0d56111c2705375910a1a8a9b9c88510b5221e43f87dc90bb1c8439187250e1a1c2c3a6874f26ea221c42e8b71194a2fe49b185ff0c0e32bc2f383db144606549b95375998e2dc45fc83fb0e8a1af436d8ccb0d4a0f6454f82a726e70f3c5d6537180de09b401680e6a14b0d2c0ca90a4a6df186430e8c7a8387215c0e1536d8da61d0a9b5c5630e3d4da634b873ea6cf11549b2c6190c61399e386870f1ccd4d8e1fd8746a6c315ac2fa92a90b894d7e0fa92d0a6bb19cc30b863126b713cc9acc82f10e54a9e30c92a70d454d5e30c886b10fe1a8a9aac24526a70c6c1694fe79fce358424e8ff2a6a334a47bf849d1f014d3e34b873aa69b3d947c186a11f194d2e30c93498c664a869508874a68f177439e534587b20a8a7bdcfaf1bf20b247de42a38546248248ac6a11ef50a8e48a82a313094d0e1f290d29c930f943a24dfd9f2e3a4c1bd8fe29b4f3d04739837b1e4125fe122863891771bec39d444388861712151c3db0e7a17744af838511c2245420888d50a760a8a3a9c6f90aa514ee0478089005e007423785088547254c45d80d90196023c044807f005e0074046808b12b61534235809308a236d46fe8ddf1b4e37ec0f2850f0a7614e4151881f0ea5245648a88e11c920f6c46a8e0512fe23b4465897892ff259c0ca897e9c9323841ed802b003a023446a895f11da232c4bc82a707ae054c47d8137073e39224bfc08d011625fa9a0c8931c4b21142be4e13908a224a6d1ce251c2606e46c748c391861f924cac6bd0e891cc64ca87310762368a99fc633267b21c43f1533986860d9293dc6cb22c721943c351079c3a06e46c349898cf61a1c4c44da38112022c6d187309fb7090c12288fe9f5b0914710c6190c65265604689951f5a06e40dd8e209f5b2654044808d1b1606dc6e14f098c320a9c3524eeb89961792702c08f01163812771c619054e3b7e26586a69ccf15fc1b28e278fce211a702c5650bf5368e713837f1c0a399c0de8da29d53179c2ff8746870b0e1401580d51d5205c2327c64f0e3d3aa699b89849c4f02240458ea31c1a06f46d647f3854e0ee435288850fe5371e43886309b6709149594995811202340458daf1d4a06f4707497f854e0e94762494181ae032c19c48cb811e023491047318112022c4ca8730870b03540158171070a232c06b840f0b621d1a465c94111aa24841c281771b6605ec46548ed8e9a25fa465c19511960f5c1d283a911d936ce01580d502e23b9c4b3438581aa00ac0b88ee7070a259a4cad3391c4e06ec6e349078fde1faa1c2c3851bdd1cc66d98ea8870b0e144a08921122a03540158171252e0f5c39848cb8112022c7538db1037a384a398c08b11aa257c47d8195026e0e7c709438581aa2504490815501ae04c439883e5081e232c0a78384919700ac00e83d702a5230e422857e8e6300ac06a81711dce259c4a089210e62230c0ca890711960f5c47683a911b6022400e808d005a022c6d88ec505963eb2483c3d9120d1cc6490894111aa065446581731e1224840ba80cb011e0224046808b07b210b41d289951d4e3b8c6d88ec51a023b7c0f080ed05ee018c3988ee9041e1ecc93d921b1dd53eb61298eb49f53154c28348cb82e6250446589078e9e241a465cfa90e9e232a7d4cf0912793b9e047808b266925067738940870b245447d872506960e7c1b2910707093b9e1ed8def8e9e24f24cac08d01163b9c7d683b11fb5250606a933d1242035c1f083db07be103c0478089003a023439e891b128223a448283e707363ea46f782a7059626548b18f3ea67b0224045817702f607626ddc1bd036e36ea99dc6d10e0938566e881b91d6936ce70a81bd1b654ce60db81b91b214cde2ed873ca66b15ac30385fca6670354065821c9e1302241d19335266637bc0dc8f08a66b022c76f933387ce2482998c309045e09b2997d0e922014cb61819322a657016405645a58e161c442d2532982d6158c2c691c38b7e470c2e05327846a08dc38f5325810a0bb43c35323844e09b2990d2a5263f0f8405545518222154298ec06704421d5298dc64709054c6608d90e0a62f021c28c881ea62b0a6497c8f8aa627040c16c80aca62307ec1e581aaa61f0434986c1f501cd4c2e086930983ee039a983c53309254c1637f85250a9d4c0e18082d5260308a415d52ff83ea4b5a97ec1f5060a10a420752f9a5f235341418f78a5f737e40218e58a5f30a5c13e82951a6d4bb603692eca51f15ac94752f78c3218da97ac05f23f54bce27684eb1b254bc64208882a4c3498423e52ef904e0062976c0710b854bae2998742a5d3043c0808d988cb70bbc1798e44888716bc22187430cb6123a973c03b25cb13b404b52e38946120a970c5e309994b7e40087d2a5bb198413952db8d42133a96cc1e50236065a96bc305081d4b5607b850f21c1471602591c4a5a71a8436452d1811a0c2c07352cf8d6a421a3c6c4b30af61e3403c52cd82560f2430390d4a597045c08d8d828f1b1e3409d52c982564352870c06521c14b1e02f8036a58b189438f47bf85ee08941bf82650f7e0fba961c2ed04460b1c15552c18a3e) (q (ReplayFast.packedGroup 6 0x23946b18e32913f1cdc3b1889e9c8301ac6764e3f88921854318896a9c7b2054884907b221600340ad4e398936359a71bc8650d95388e2c5846e9af71c642e04d4d9a9a34da6b5c0df01b601ac2c685630aca184c6bd84991ad5157e041855e9c2320843de4e078dfa09fc72848e580de09e4720465b81be03342a685530dfe1d4c037865b1c7a09fc726465b89d21bfc37584fb0a02393c32d8e071b2e397c040851f11c9381e72780870a2e239672380db019a018401283e107b206ac10e827f1c4636347298e1100760bf42af465b81b60334037806d00c2009471c8e071c7e362407a865b0a2e00ec47282c507c20f6484081ab043a07940ef8ea291cb01bc7228e3f01ba009c15d86b71c6e0b2435088e49c9f036c066806f00da01841ea83d3079e08747238e1f1c72381c71f8d8901e6077c32d80870a2e00ec840855f059238341e28e369c8f391c13f8e529c8f391c13f8e4e9c8f191c17e851f01ba009c21a938d0d3e1a8415e827f1c8d4f469e884bd094e3fc29e8cfed095240029e7d3cf096a12747f853cf9fbe12a47f253cd9fd64f2e24e8fe2a79309e47a353c784fe3eca3dfcd3f0f7d4f160eb80a8a787154c7bac07100de3e041438f750dfe3fc29e0c07100de4efe7ba8f809d5b0b8c1274d2b837a34aa6e5d3bf1d5a06ec6e553bf837a06dc6db53bd8be213fc0ec53bb84ba207a98cc4db0d6547ce1bf82fb21f5430e053850a99fb10d42664ce98c8e1b2a673c1e526313386123912a99bf337c6748cdd0372339a66fccdf19c206ec67e4cdf837a06dc66f4e5b849218e2695c09723e604ea45bc06b0102021c45b8ce509fe355a45cd0e10bb222e2678c06b00da33cc0f281df1a02342c0e5906091d70bf41778d610df635022c0c1470e7a253c2c085dd00e201ac014801b11d6355423788f091d701ac014801b0946125c4754cef91e235522c0c581127233bc1d3891112aa23da677c581074224e22c0c73d0bba160439d490989d211c2460c6170c61160639e88c1026219b42e3807100de253c4ae896b0bb611544b185590b02210c41e887110924d9c31890c312ea18544b888cd8db619aa460c8c1028e00a400d894f08de33ba460c06d00d623040c3821912120a0c466814700e201bc014801b094612bc2378f92921323040a380710052006c237894f11e3128c2578fde919b23344a348c180da01ac4608947030e0864466c8cd026e0f5c47848c180da01ac014801b030e242410c88c111d711bc6a948c1921201b40358029003623042378cf491834eb4037806b11820dec1bc84271a552306460890b026e0f5c4754909828e01c4037806d00d6125c6aa8cf71a5e0dec9d68909121533be0388cef094612bc72d4cef80e201ac678849719dd4ee6014801b08dd498e21892629e473c8c1458f70a76f4a8495953b58686091c30b92b30e5241c29d9c07100da158c2e053b1900e116a7d0c91104c225c20a3c1470e79353613a8d4c9d3701c403786d30cd1376e713912e8f7f01bc0358d290f7e3daa69fc27f04f23cc24aac06f00da245e1a683949213115448b414780de01b42ee85db0e76051c3a18e9b0ea63fec4848395069a01bc69f8fa0828f037c06681471bb625542a9806b1ab20374066827f1f72261e19e896187b20ce24aacddb0e761a446b18029003611bc03593b3276225544b0898708aa354c13c8f40a76300a400d846f04c24ec44a753b380e201ac6aa82791e854ec6323807100de01b40358fe708f61d041cb890ca75f11ec22a8fde9eeb01c40358d551dfb09fc7da4ddb8e76037c066806f00d63e1469485530dfe3dac6b187bf85163c7a0a3c73b01be03340a385530ea61bfc34887bf1ac6376a745c47b08aa3e4a6edc06f1bb60a541478f1c9bb701bc0358d270512344a6b1c01b004e24b612883dd049d1efe014801b08de01ac3df892d12c2261c22a827d0506350a496c06b125a191c13e82831a9d24b6038806b04fa0a0c6a247bf80e201ac4aa827d0506353c3238d44828f01bc03687bf0e8a051c48483fb072a0d344968d3f80d6006c01382770506094468f492da76224b41d388f0828f1d14038806f00d600a400d8d3f1f3a34cc9d7806f00d634cc06d806d07420e7414a828f125a23c47ba8f2707ee10a40c38efd028e4ab488c88cd1d8206e46ed4d3f80da01ac1bd828319f1242603580290036242448593b3122e11bc14184551acd1efe39d806f00da1d041cb8e8b121224349d980dd019a01c4036806b04fa09dc1418d6f19f2358c6a48d1f08f607ac90d86fb05aa0cf469f84110f7d4ece48493b180e201bc035802900363e7469993af893a11bc7cb4e8b80de3a2c1bc837b1f1d3a2e037806d1cf60ddc7454e9b80de01b43a187531f423fec1bd8e9a8ea7037c0668752a75b01bc03683fb072d4eae010826aa2e31dc440a84a322e108e638c871d04714ea616183d305794e9e07881e90376178c8ee919f27294e96218849908f94e8e0118029005e00d481a8590a74341d4247539f8a66123a9cec6230d754e6e32c9322a73313fc9cbc43909bd43c60f0841521e14e5608c81bb03314e4e17980ef22154e462f790d4a71f4334135538d899e1b1c4328824a7170f5405453898bc606729c3c1ef05fe0fc29c2c1e5023605829c1c06503da1e1a9c0c56d26ff111c38f537d8be2) (ReplayFast.packedGroup 6 0x374030879d10ca22d40358e4100de34a406f80cd00e2154c3a986eb11d63f9c28f8ce880c3037c066854d116a01ac03880dd04b239049e287531fce147c06f80cd0aa61bfc6a0806f1a5223ac0368cf3063a045c9258d511aa6012c06d806109d2051c672808101de109c678821d103e06d43ba8096828f0754213906081bb0c74035806d04b233cc08b806f1a5222d403093d719ca010c12d84e909f6355c28b843504c6342c06e87972496051c6a881e51a56340206ec08100de01ac69480dd00c2009c41087770eb23dd426782211a7a1a7c68b82bd058a0b5404c80ef1a81051e12c806b00c20c740378d2900da33cc9eb8ce504b613a445a84fb1aae145c21a82631a1614dc08b924b02b635442cb859d0b42356c6ae814720d2177c2b28d2b0bf5098e0218081022e077c72f80ed0ef21dd43cc875b103e098c880425b81be03342a64259916a037c0668071094612a412c80eb04b64f3c7fe8df90ebf14042a6425b84b203d407588b50946127412d8fb91f664f5c6f3425b81be0334908825901e603ac45a84a3019a01c400d8df71ad60b948ab4259916a128c03782591f0a09e46b18f4684b322d424e80df019a01c40378cfb04b2096c6b187be84b7037406686ff12c2453212cc8b50952037c06682591fee13ec2a64259916a12a418e806f1f1609fc7de82791e9a01b47448117007a01840438517086a09643cb924b1fba096c788815903be4e9c12e910a84b7037406d80cd085208741f0833484b301b4744806f1f16037406680610eb23dd412d82591f5e1d7c16a81df03d60cd478884291fb9393e0f685a102b522d606f80cd00e2393c72993c11c9e0c7403680711d0a045c9e293c31fd603dc9ef8fef03da144c45a80dd01b60334214821d036a4f84880837507aa103a9f0ce4f00e20c7401e806d1d0a045c3cb90e3027615dc9dc48b580da01c4742806f1f0201841cb8fd705f60dfc45a875ea7bf01c49e2806d1d0a01bc7c085ff0b0226049ef93e107ca0dfc1cb8910a7c301c47da8fd708521d3c49c53df9c9e01c4037827f1f014f0e06f80cd27854f760da93cca7b713ec82293d9a53e11aa9ebc0cd0036140499053d5859a02529e9d3d3095e12d481053d3a01a12ec80853d18aee11aa9e6c57702754f1618e813100da01ac0c353a78f32045c0ac825b0eb53cd613c8f349fbf09d46a24e5f837a397a7bac085044a1d6272fc0ed012d390e02181bb027538ce3c787a49a57036c01281cb077e06aa688c04b274d343e0de92008cb7010c0768d2a863b037c0668d0f0aa615347218e330cb601c4037806d00d601846768d551a5233cc6a9851d1c8207b42d084310ea61bfc4758fe71a82191c24288191eea339427e8d571cbe0c7416f8d3c9a1f390c719807100d635546a984971ab134366868d11092e343a7bac08105de03bc3c44cf9892e33e271cc4a11c71390e06f8e43019a154c9e28f749c873f7c25793c51c854f1e16680989fbf4f1471980711fbd4f16251849d1c66037c066807100de4f3467dd3cf1efe33ec2a953bf8c02219c3cf523ba47620523b2c7650a8140ce15390329fdb211c3f383689c674ee49df806b1fda037c066807100de162c6768e551c7612a472c85530dfe38ca9dfcfed00e201ac9dc858b19da39542518e56a7671e7c4338604a5db217439b4feda5da3fb403793b31f0e3eee13f8fbaa76701c403784a7277d4bb632d85ff25da01c40358d551ab616644b14ff9894a12c46b24fed9cca037c06680711fda037c066807100d635546ad84a52422357a7f6d21127a139960388e651fda129c2518ff89fdb3fb425c8fea9f973f2c80784bd20213f2e25984b520453e6624e84a9094e406278cc4a7094612a48134f1784920da477ed33d0c713996038806b1aaa356c24f8d589cc335cc24c8d6c9cbf033400d93c49c9b077c1074e478db61d12703c0dd019a0cf26b5cf0f09463c324bacf1709463c6232dc9750cb600a400d8e230cb6391c4ba8e071ad6037c066806f00d634a46a984971ab2154c37f8d4104ea358c68b4e079ad616047034e419abe126c6a94e07930201ac7268d5e9ad701c4014801b1ad6388c9e74d6b8052006c711849d0946037c06680711ad6154c9e64d6b80e201bc9e68f7f19f71bfc9e349759c8e16044c0807100de39844ba84a9094e397c70389712766258c3918737114221b471f866b0da623924bace610b022604035897519f625c433c8e411af933ee2c0898101be0334038806b2766258c2e68d7d1d36154c44d49759cc2391c2c089810cb601b4035866d1c8233ec6b585891c0e25c49d989630b3e168c39b866d00e201bc450886d1c7e19ac38f86db068225d444a861912d5381e23d8e069cc316044c0806b12ba173c73093b91ad211544b54e618b0226044ae85cf1c8e4ee472fc4a9093a128c06f80cd00de406480a8f990aa61bfc13f8fca9c8f393c72380df019a01c4729c06f11e24f349e78f810aa61bfc77e4e4f80e201ac6aa4e4d8d0a25aa723c65b00e24ee42c58fed1c83160472089809c8b1f7c99c4e4380e23faa720c5cd1c0f4ecc4b1497b92f612e425d902292f7407c25e902091cb1d344bd465b8cb601c472a465b81be03340378e41094612a432d8e611c86154c74d89710c8e381c732465b9c82127432d88e49c6709fc72548e58946)))) (q (q (ReplayFast.packedGroup 6 0x2c8422b80930c2e13dc41588690c6219cc5754829898e2c4c30c8af108ae28f404984f71052527643f9476a93750d4270549980ae02c2a4bc5590afd4dfe222937ea92b077c87054938e761a4462354918b96327aa1ac0e501a650d2a47c1110669523618a85370e11522e3f38366a91309241a18366a90f14bc0735435866a50d2a42c0570155520e51294818e9e276aa3fc13719922dcc30e839b28f24ce2a3ec1370e9e2ce45fa942328f71874a3cc7e3110a51de35194758d7a1d0aa39c87310ea1f9c42283670e2a160aa38c6bd0a6e19b4380546f908a1612a36d419199950d62919434a8d7148c2705469880a1d1aa33c457211d51961aa92c4a8c710fc29584e0a8c3277422a89d4a8bf172c508545d8b96328a3d6d2890f5a500a93ec02108dd215e42b927ca8b310e4a2c545b910621a49b254598bba1632a2bc5cd19455156645874d1919514ea2987510e9e333aa29cbfb0e9a2fe2a28cb1b289f1d3c569544d80460942a25c13106c9037e01480de8427084c07340df81be139aa24d0710c69511e4228872a88b07e409281aca88722843ef883f06ca510638a857ea87f043c2a9543d87ee1d1a978d2f10afd4e069c084e69fdb0e9c7f6857ea877044419e54398b922c0a44dc56f0e3d222644d8888a86f10243a3515d81fa457242bc857251150d62978704a7c34f840c75283a50642dc89554338e4e41c2a18c455212150be569942d8ea22c62a15c48d0cd550a62e3873ca84f2fdc3a88cca8fef0d1439386170fed50961cd9338a8470e7c99c542190f6220aa0fc1f101cd06262ef8188a83b32343a78bdaa8371d3c5e046798cf232f2a0cc74f17ed43ee03290faa82f115497b509da13a0da2a0ac22f06120b0aa09c11f02a550460f8821ca81f19bc9db538d8a364e3298ac0732629503602f846ca4a703b492952498402492287ac1e721e91f360f387cca7d7012c9f5496181f2258245bc0ed116d45c607b9170a817381429d539381024e4a9aec45326b95026079820aa7cb144c30253298bb24ca2939c1ed24e539ae17b8e6aa0bb03dc82e53c78e364f924bdc53712f541b6044906c9c8704647214fcb808a4f1a69fc2831a7d3dd60338f749c7312a471c4f999f323f2a9c4c1e927114c6e28f931aa3bb03c48ee530582224c12987c305261d45260889148a4db010c936525583d64952913c0f1244d0aa617b82a8915f03ec45747838a2e1e0a455c2f9115522a603488a8913b00ec44e53b380be4eca79ac50f1e69394e1818e52a80f07f43df4cf1820633c272fc0431cbd4ad608492b4a5bb0c4496e5321820a4c82862c1f721890566032815880fb042403e488b81d6222a9c8c1fd272133ee3298cfa87030c2c1c0525783fa495a84bc6ad212d40f6184903ca80b138c27085650872164a792d403124536de9fe8db69a3b3cdc68e827f1e49068e0d185f8a807020c0429282a80314d49ffc30d01cd351e6a38d1d04fe3cda6a3c27504f2351a9fec6470cd625ca9fdc24905a14fe60d19136a7ef089c13553f586aa0e429f9c6bd27e30fec3a24db38cea36ca9f7c30304e10a7e14f92b327db21b43e253eb8af604f29f4c031003e09428b9d1730006004493053e780620f3486683d50ad606b29f2c3cd07a6425a8abc10122ad4f8e38e8394a1d343a403c4481886212029f0c11d03214f7e08280aea7af14bc18686af0dd14dee112937aa7ab15ac30385bca79f181c95753c580b6054a9e1cff7200a1a847d753c188ae4bda4bdc4a327a5226e4bd889a9e33042419e488992f635dc4448d7c93d32b9c60f813713d125ee78c897a8d1b1a343458c4c992f325c22b8c7ca72304b49c8506d80d603fc8364e41823606e40768e40a4bf03fc92f53b99342269c22b89a2a7670b549d3c229049d44de2b285f6a12707f4956508b8e3e4434830c627006d3f9e21b90429e6b10cc27584cc9e4719549cf4eed845e424a756c05f05b6093a742c12d0be64352732cf2304fe3cd2729c65704e139060ef8415226e495271fc62909b21aca6eccdd9132e091c4d34dd9848609144dc4d63811e01b41c690cd0e3e111c01b4d2b844e09ca67dc719219a33ce181826c99e30b64674c059015125860de93d4921b072405548eb839206b245cc55b0af922de0218d0e916b178430947bf8be206b21c0c3bd21150c760ef80f921c1098e368874284b706f40768eec84b341f424241478102021c6ec40dd8b424ecc7274061916a0c74036806b0036009c12c8cf3022e01847328d59092e14446a9814703da168412d8d4101ba010c0248ce51d5a345a06ec06b04b20c740368cf3022e01847328d59116a144424b8d53028e07b42d0825b1a8203743cb90e3278a4ee4035806d19e6045c0378d2901b603342bb813b036a087421485d9072e35441bf890c84b701ac0368cf300de34a4014801b05de03f487088b9121222da0a3c25900d622d40308d59092e354c2508e650b8e01bc694807100da35740a38911072e1d046b083950c8e1c6c3358970828f16044c0806b1aba01b4679806f1a5201c41bf83811aa21cdc450874110da358432389711c7e19aa06ec25900d622d40308d59092e354c2508e650b8e0c740368cf3022e01bc6948071249635447278d5d0b0226043a08d610c8e25c4335871b1c7e0e544388911114a0e0439b406184b2) (q (ReplayFast.packedGroup 6 0x3112554ccc3139f0f4ca28874f14924db4a348a6117ea273c59c4a87a67e0da2542c131253d2a0e2b28a5d80be016c2c940df81be29746444a67a7da0a7252ec3d301be4db426387430d7a321c30e86a3110621a452ccc851b662a024d5c3550e3d1f564d587d4932f1d3c64643bf86aa0f3206fc0df287a51a49b683bf246a139c222844707a60f5438f8341162e32fc5fb89970fc633144858a9c8b7b16f49b2482b88aa4d9c2dece2510e5037ea34936d077e421c26383d301be48d43a184e70d7a1114223871f068216f48a0882b0c321a8c4418869048e18cc336873a932f29646ec899694b304dc1d3836490572db465e8cab193e1cac30e855b157d16f622285bc81bf0efc52c943d28d24db406f808f098e2f543a392350e86101c20484e70d7a039c21c85492192299c66186190d46220c4348a5d180e20ac5e54a67a8fa520252ed47f144929661df8a4fa46a138a524c74f17e5291e4328816947f09ac33545bd8bb616f251cc05f08dd28a622b929c93fb034c072833493db040405449cf849219c41a1839f276d26f62d08d9c93574cf44fe49a98a5e1d0a4a3c74f14c11d8e2ac8762926304dca3992f6908351bc43944f3804244c21dfc4f3286e26a4a1e88410e861b6435e84d307a6023c26383bf17ba2f7c52e893113710efe27989a9108251a49b683d3077e2a1c6488c9516ba09244fe87e3121721c46d943bfa86e1d0c36c86bd28d24db4269808f098e1d1c1df85f70aae242c1a1839b139e251c07385491356323c30e89bc939f2a0c5428619137b1ca455f490b811e131c5238b5b121626e68ad89ab8c32092435184730fa926a642087430d7a4db41e984c714722bfc57e861d0d46220c4348afb26da36cc57e48c38ab2230a4cfd3cf12030efc3a3484187aa50f4a34936d07a6210448089bd135628a44ef8a2d139e092430b89fd0fc621c4319867313d924063a186bd07aa50f4a34936d098e240451f86190d46220c3f08869133e2674124946125ed267e4dc89a91056267a51fc7430d7a0f54a34936d144e272c30e872906861a8c4418747149221ea4dcc249132f27f44e44901a6da131c4dc899718ea26ea420c4f3287a51a49b683d3098e240409b8841197e28fc5338c05167e09241a183670fc621c49598673178d28fe09b946926da51b43a383bf0bee155c51f824916de50943f187e510e221142c1857f08aa171c39f866d2566313a521c5c70e7d28fe5548a4f0c2e2686394834322d65092420c1370e861af4a34936d147e1d1c1df85f7279e155c5218ad90c321a8c44187e1108226842c1824908aa296256ccbfd167618743948343157f50843514a43826e51a455f86190d46220c3f08841134250942c1824908aa290a55fc13726da2afca1287e3110a1a8c30e8cbc957f2d8c5ba8b490c3a172497886a2947f04dc9b68a3f157e186435188830fc22bd4535948916812afe6018bfd167618749b79422947f4db43a7947e920350f4a34936d09a6135c047914115b2240451f8abf16421d1c3a1840708120efc07393cf0a9212545828b1d0df609c4575831b04c211ec7b84b1d96422afc51f8b1d0e1209349f782450cea09847945141a6da1d0c35e84c7147a2c4c58a8c758c321a8c4418c6190d236ca5ead43d28a1251e0308946979b0d0c1b14b53a2821c225a7c355072928262ed873e8fab186497b8633089219b428587010e12024435e83150d461f5416949d98fc221044ebd44106cd26d60b585be93430d9c38a873d0e76171c336857f288e18ca399c7330c6520b638e83cc905719cc9b348298d221cea27ac68526cd13ce1e984c726da51a4a1e83d509e613d44d18a09140e27144ec8a05136a092430e882a89eb0f4ca1e84f328d24db4263882913422a1c6308c9516ba32445ef82490126185c4fe87e310e21f64416863305a613d4336948c934350f4a3484c713422f7452e8bcd16660924049834313ae1f8c53cc39d06c52686a3484c7190a268454082490126275c3f18b5913fb0d0c1cd836293af1864438882d110a18cca3884f49343186453c8b53169d20a657c84f387a60f54a1e946926da13cc41489a113fa26ac51689cf1452277c22b82490c2e0d0c1cd92a10c6d26861ea943d098e26844ee899d13ae186463a49a1898e51a41ea8bd50c3226844d28c7584924f04a4e886a97ab0f5450e49a18c3226844e18b53849220ae1a1839b28f20d8a414c3d5136d13cea1e936d07a6131c41484f310562f545338bff180a115c12480930c2e2a8e27b93590c6d20ae2639469026e32fc63a8457153a024c27b882b16de1f84a124a498aae2d4a279c3d3105204dca1e946928c6131c5518a4926ea115c27987e3108616142c185c70e2a15649ea83670492297a9bac6191662296c1a182490e860d9c35e936fa6ea1f8a524d46928c6131c9b7845709e61f8c42185850b06171c38a855927aa0d941b3839b04922922279c61910e220b4442936509e651c6a3886a2a6df1864a1e84c714f60924a1a84e10e86111422386bd0e3e1a8c1a088830fc20d9a5a9c3bf0bed2a8e263936d28d250f41e98829026e2d4c5518093036a50d427080350066008c12980b102a6090c6c34aa3954651eca4f4b53a6de51e45a9549f949a50945314b5396a650945e84af5a6da51f2414d36d098e20a457a8a3f163a) (ReplayFast.packedGroup 6 0x19471e557f83be54b2abec4af008201e2930d171094641ec4488015000a4982673c08319cd55ee02890c0aaf3189424655778e860c4c3a3557590da18e2ab9c6e70e8955c6a6090d2aadf04dc897556d80ba11aaab5c10f22514a2e36b928aaad30c1c985556787fe0ff407355658a521d0aab1c05900ba0762ab0c6b5207a19aaaafc089011e1422aaec08b011e17eaa8ccf991ad254646be555baa0a226aaacc1630729555e4da95558e3a0e4aaa9c09f0a0d554607f80acaa9f1e8c3b6554d8a4615327ddcfbb16e51b5636786d50585552e0f890d4aa930d6486a554783ea0762aa2c227219554d61a692c4859f0a9c1674fa59e9a37e41658fae910f221c3524f398fce229c39b4f2d8d9e1ad26f5cfa31e560b346ee4de3811e54d26e9cdd31f4a37ac1658f389ba7374c16382cd1bc5374e6e982c91e59550e06580d7066906860d094eaaa830c0415f553f86020c1c35a553d86020aeaa9dc2a70769512e067944aa1db038487651dd808e4772a9cc54d0e0954de0fd90d4a4ef00c493b5535887200daa99cb890b9e2e62a98c261190d54be0ad800d103d54b608b815aaa5703cc104552986160b0a591cb231481549e35082aaaa4b111426f552382d6432c1c99521861e09b2a8fc531091d54762d08ce6aa370d3438f4fcf863640b26a4cd491f9212747e74d6b9ad6342aa8cc49b1ae1545e97885fa833f067c2fb5515aa0a1c7aa89c03d00f1544608b94949a7f34fca6e550f84860a72a86c2432255542e094871e96472b1c1538b22aa13128425d8d54aa0f0d441a98036aa0b0d5ca82513b80b244eaa80c201031d34fea808d3eaa0b0d6401b55038a4e1532a77c31104d953b6a7794ecaa030a2c13a8d28a9ff357c7de827f1f1553f60c181d8a9f7029c28354f982d60e5aa7bc71d072153d65fd8bdb0b9e2f0269fcf6b1a7e35028b9c06922e54be697c829b052e0a1469354f38242048c38f421786b20e42109c2170425313e6278f6b050e3502595c34506862caaa78c1f724f153be1d383a917f553b658d83ab15a553ae2b985f6a9d30c1c19e4c4f85020a646944adb8746313c56083a115b5539e3e587b2a9cb1cb4a2943a387520e8aa71c30106713a4e90d87449d233bf41b14cf59d2633d42518e90a9c31bcc3b254df886e1242351c6190d45537668b8f1f04fe3cc2a6dc343294d2abe5578249164952a6a5482d2a6ab4d546d954d788aa535aa6cc45329af1a244bf537388ae4dcaa6ac40729a71b643a2537388aa302a81dd373207542f611490bca97352e41b154d18d4617a69b985e88fab1f5431954cf8e3e41863129060a99b2bec01b54cb88ca164aa64c05f08da531e01a824ea98b20ec3dd54af90d21f841b4836302621c4ca5785928ec71d8c43553c188ae21049e054c38ada4b12a60c6d326da1c0c9058700a97f200c3ba545ba8b652aa9b7d36f0fb952f622b8455182952ee39e88730b8e211445c54b9a67a4bdaa5bc457296d4d5643a87db26a952de22a8c0ca96b149c30947698ed221aaa2cc72b28b1384e709858290c703244318600a9672d743a354b18a621d0a521c66d148552be2248636a95b05242ee858ea957186435242d185a23884a54c7db10e92c165828894a94f09249a554a584c2192aa51c745294314d43a3549f8a5a184aa4ec52f26fe139aa46d3730d45522601a8574a8ff160ca239364a8fb19cc959547b84922f32a3cd23d092951de22b88b928e7511c31c547188ae16f2a37c74f179d51863a88ca4a8b315649a0544b81c61532a20c6bd25a950d629a8612a8471af472453f98a5a138a9eac56d0e3d4dd68718810a6df42ac2f34a798686090c53c4c8f8bfe323a9acc5ff28ed4d2618f832314c14bc629684e0a5ab17fc3a152a182d60e62947c607251d0e8e56983a3157145ae18f82cea2b732c42ad8c8ca2832c6c57285cf15f13eee5ac85cf168d3ea6044808f019603647d44e75a2823eec73a5141990232342e68c1c9f77172c2e78c2a9ee315242834e75988a17246534d5b9f0e3eec6ad4e7389c626a629689a89c4b034c309435d86b60d7401b4c95810e4b52648c0e501a60ce2647c3e50e8d31d628481050aa5313e5b9839b17f52f7e18082bc97ab0c343a24bc78e461c945b04b5d8c2614d43a24b5b81ca184a590c13b163b43941054b058aae1c54a25859295ff0fcc9fa4afd84860d8a57ac5330919293e4808a4f095e125c68d4a4f9cea16847ab49019ea2168473944e5887213923eac70f2541037e48087d501be0f3c527946c95534cf495947d58faa037c4808a4f949e139c22294589203037c2b289010bed293e1e783d3286926e618187028fab26e452783cf28a226e406f87d50ace48d427347d595520f3c1e984c728d2330c57a8bfb15422dcc12487d495eb26e455480df079e131ca348cc30c3241143a185930d7a04c435188830fc22bd257dc6270e3d2bd65fd942516e52bae02a810301512aa655483cf28a12afe38c8abe955350f45544ad986aa4daa55fc2670cd52aa6524861926da51a41e9874f17ea298459c867104920d0c1cf9348954712dc25884a52019273e2e68c9e937350f406f83d3139e51445548aa30aca17dc0d389811542134c04784c70e861af436c89b89547037c9fc89cf144a2aa430c83d3139e51442638aa118f209240498aa308a6))) (q (ReplayFast.packedGroup 6 0x382e8838e0a9b7f36fc75081bb1c395a26044801d011a00b412882e88baf036406a8e050bae184ab43c28705320a4c78e51a7aa1a469c1674e0d8e8217e26e0c1bb1b81372e6e58e0cad0b035c06a82a3081d488e0659222ad0702340458d39880a0efa692cd250d4234e24c9c3cf26892566336873b13261a244ac517d915245f49c456118c465842b40c03500660d7ab3fc0330ae259f62fd95c70be959ee3038742acf30d24099836496e31d345b85677a34a061ab3ac2d9221d59ce0f1820eace30fdc1fd9344acdf045c0f6815aacdb0ea4b35c3a5157159a62f89066accf045c0ae56659626091451e5663848e090c54c56618e260d8ab2fc0f300f15976407884cacb7017c1289659806a11ba8bfd17f1f41595e27e81050a46153ab2ac61720e341c431856538eee397ab28c1e3116d593e60e813713cd5936612874d184d592e4078804ac93140474656478eee025ab22c1eb2a59590e07b957cac8304dc4f8563f81be17d2b1ec60f246958ee2e78c84ac731d3ca7a5637aad21c02b1ac7032c670c143a24c9399261a3c60f49638096258aa68c4cb29a158c61a2962f854e0ee2b16c6230d69529639494a4ac571b4438095510e0558a6ad393ef0e05543e7c58e8906fe3f723e3c7c72a1d589e1a1872904c20e7457e864b10ee1f72b12c6232c471b6c35a56218406184ab0fd0730cd55876123839d06864d2ab0bc66b2c2e586e1c4871eac3316bc8395617861e4e3ab0ac4450bda139ab09d4f3006d583e866960eac231b6c33151cf8042473ab07c30f071209aab06c6db27e1556eaad8036aad314d4ab4560b8db61d0a0d1c4db034558263088746ac0f14d4296926aac0b1b6c332508baa0a422a7bcc26106960e0a6a6cf791a9a34827bccf7904fe09e479d4f799e520a2c7bc5603ab2e0fec3a2842d04364a2aaffc56302d61702aa8c74324161d12590c11703be2c82850c04d2aa11da62ad861908ae18c426587689e5b423c2ac90a09dd715747754ea78c463cb26d8d5ff1b6206ec75353d78df64f5ab00c6cf24d557fe0de8db0abfb06f40db8dacabf70c3c13555f983c203ec3c454a1a9421ba2afbc30d058524463948261122157d62928492abe757d4afb95f31f7a09d47c555f7abee0a3413d8f6aabef3cc41408f1eabeb57d414b8291050a3c72afad5f304ee0a247bc55f39e763ca413e8f4c9d57559c3a34dc988a618c26dacdb5037606dc6e44db59b6a06f47554e0d9c1a36526e2cdc51b1157c608595efa086387e01190569c33385c0dc8e289c1b38ac0dc8e189b8b38340dc8e1e9b6337140db8db099af12642bd89e299a3334466b4cdb803e415a58fc243048a2c7a51aca351576090c5264a35848e091451a4cd18cf61a1c3458cd099af336c66b867719a5336e33a868319b557b63448cd692af1a844ab55eb807e01e2af4d0cd04d9579e01d80949eb334842538f58abcb046c0ad55e3a64e0aeaaf0c52d0be24e5aaefc1fb07964912aeec52d272d576e117865704d957662f081acabaf4c9c84a55d58e5a1a72ae9c2fb103d574621a851708fd573e01d8078ab9b04a40b855cb8356571600f95c4ab930d2c1db55c783fa06aa6d7c085010636baae2c03308d9570e01a803306be4432409c1df10264402ae0d3f1054556fe406877cab7b042c2a991a50a96148c28455bb87420e7456955b981f6082aadbc22f061209aaadac10906060cf2ad9c52b087e1252ad8c3d7049956be0889056ab5b127c29e55ab88724bc2ad4c4db0bf5569e1888270ab4b04dc99c47d58e161f52ad1c50f0a7d568602f8252ab3f175c39f5545869a5514a91559d8e3217dc2fd844725e1566e30395998a5a137a8fec05d23f9565e10a83f90859565610c842cab27017c6f1525b8c0e496a856d0ad0bcd56462f18ebca1fb07c4045810f21f9563e0f881aaab1b03f48c2558ba19a09baac4c6592099553e01e8119036e03cc0cc954f00f156160f6859b2a59502628e93a4a75b14442ce93a4a38f1e5c871813ca313042c035820323113e8628b843508f93a2e08c81dd0331293e15f82bb046e1aca4c0c1e3281125c609294068f1b00f43c6496b83da471a4b1c431093215ec22d41599cbe49bc0ac495d8216540a4aac6d10e05253e36886b4920320fc40d48f781e6082489080788ea7127480b45c59f0216847c445818e360e521d5cd290c8e3552030d2b10c9900a6030898107564cdc4b18753129e01c4037802900361cec9a3869112ba11bc4b88fa11d1625aa1d5c061130216042ff807100de01b4014801b004e255439e88f704a225ac1ca8247129e1c742e285dd12c625742378455120101861d5806092731684930491186960f9c1c148e5865e1c0a333c6670e360e623a9c061122223dc472807100da01ac014801b004e0ea44c085810e764cdc9a3896b04a2258c1238753129e11bc52749119222018439d8981074a5612488c06111ca25ac038806f00da01ac014801b12aa24441d289810b024cdc9a38753129e11bc4b1895d08aa33d41bd85a11f250eae1d583a512724eb448848e591ca2604ac3d2d50b0156164aa891080c301844a75583861a4c9c9d455818cc253ba4b0c04312c145c628891709cd7079c73553e7814e1422836c20320d93f2e0778fcaa4db03b4936435b86b64f9a8f9c06723e549a60f092689c7b) (q (ReplayFast.packedGroup 6 0xc4187865d04d9414e2899052ae2b197c38f5713a206361ab88c10b2d5f440cb57570f80a25abaa97c83510621e64a97570da206415c6c380232e165ab6b568d88ae17196495f848eae13032c82b48f780d6042407343eb810602fc0018d8307d623dcb83c3ad2e0b06d40d5570383c61812b80c0e9019a57ac03c82831b0e00e46c482271bc55bfe039810d030e4ddc0b581111b3203a406996ff23fe36548af84a310321dccaf580790506361c01c96d31b115bfe0888d9901d2364c979957d095e47bab7ec1e105e2207ab7ac38f1b22363c188937702c6059c0368375011e14bc07380e92dea366c0bd8d852dfe5bf46c556ff882a078404282f7019243c43fe81b523760fac6c183ad03555bf6188822f0d5e4ea2b7dc3d32bed5be604282f722155bd60398d8f0b8e064408682951b194ddeb6f8cdd02d6363c9bb8d990a22143c28a8d951b2e3684ad986612de94dde6c796df19ba14340b5816700da5bdc6ca96f10a3a145c28f8d9d1b2e3684b79808f0c2636242f6838d06221c7c07393770d5619742a494a0adef123491e838d2deb0a0c6c456df82fa5b7ab79c2831b1d45ee17782f51b1a45ec6c556f18a3a147cb598d9cadbf05e4b7896df1b315bc60b585110a1e36548398d96adbf5b7c0858190addf09fc6c456dfadbe0642b70d23d20855b7e0b5816700da14346c795ef1b2a145c28f8d971b42023c0738311060e362413e8d8cad370a3c6c752c7a21a4b1a4c3c0690a1e021c07d8987092e127c6c98d9b249e3634aed969b103e5b9ab4dc1df02fa36024c3c0fb00d2143c04389871b1a576cb4d8835221607840f181df1b2236746c096e12d265b7ab70c6f32d65261e07d84350a1e01ac084924f25e65b846ce898703c2077c0ee8d911b02360c0be808b1b364824ad68da1106a44247d0847f0b2e191c95e96ed871e36224c3d24f1b26042407d843500d2143c04396ed08fe442441a910b2b460bac3758986addb042431d910320ae363c6c3802104ee33cc6c456e1a49e4bcc07d850f0a7a20d488496e0ad37143c21a910908fe18ecb4d8d872206363c06893232dd709f46c456e9810e12846cf84971b26493c6c695db2da2361407d851100d2078c40f96e8abb70bac17682ef05e6362c6c495db1b415ba6b688d8503c6125c6c9924f1b1a03ecb73c7b32dcb363cb71c41d041d5b867d085a10b323604b6fc17d1b355b766c396db851a3632b6cc0d320ad26f690489bcad931474b648d9cad6b4e94b5a56c5ad8a5b5eb658d88ad8b56346d083110cae4c8c6c3969b8512363aac6d6c502f23604b6b8d8d1b1e5b2c6c481851b36147c083924d1b2612649d28815221241ec41a958d06ea0de46c8830f27555636035815d02be4b2c0ed81eb03da022c6c88d9d061e46240738d990a5a5a6cac656d7ad8a147c9278d93030a366c24c93a5102a205c884907b0ec220d46c796d71b120bf4323837b04ca004c0ae56d7a49e364c08396d706ea13cab6bc107270a057c6c181db016e07ac0f6808b22da36446ce84290a5a149cada8d971b321bacad156d5a2da5b3eb588d88ad8b5b142ce96ceada7089c49656d18946127c66e96cf830a366ab66c2951b1d4eae9d5905689e713cc82b52df85f20aac96f86c69d0b14b4b0a46d5a66256dc0378301071e1b547428d808dab1e7443295b7266218ec1178309019e100c101833d282a367437586d50d3e368429086c49d0b0dd41f9833d1d0a07ecb664e85a2ee581c91a43f386ea0fe421483f31b0a3a140ef92cb22015b3687c8d82ad9709f46c756c98a2e14446cb8d99011e4622b63c4fb1b255b160bc8d80ad8717c484356c18b2e056ab5fc1db03be07746c08d83024a17c44b883d521a95af66c7829519b95aee9988d8aad730a2c6c356b7852e363ab5ad0d91b255ace3a08da0ad6346ccb57cd872d5b09dc6c756ab8c8e10c428f8484ad534a4c89656a7877a0f8484a56a581ce4a2c91a85270e095a8eb518d6909464052b51c497093a35d26d8ca491985368e6d88da2ad4316ac38f569f8b6a4332b4ec16903193976b4d8e5d09de3662b4dc4f109d6365ab4cd043004656bab4bc5332b02198401a8494992f325c66956958b3a057ab49c511093e150ab48c023091d5a3e21f9042a2d345a4446568d80aa054ab43c4eb2b461a844198821099d58ae02e8152ab4713acad155878a6248d2a7fc0f70972150c8a78078a5f344d429f52d382fa0e528a8c43908dd42be17c92d29fb7438471e8f2b802a11f2794cf291e9a3e2c13c8d5e9e533ca4143827b1a2d3ca678f82931a5134de69b8f290536344a69bc28f052234da627d2f9189e53fa6a6c12b035526366a68f2b2d0e26346a68f2b2d0e3452795cd4d051a0a4c13d8d26931b0a046894989832a42ba4acc11b0ef21dd43bd87990f421ee487c9151032d24fe25184971ad92496256901e91ff0084b2c48e391961b44ac3962a8d172564343968d11fe1a2c4ac801d011a00b4128898907523a9c4c6893f07b2238c7ed83cf124a0a9c795568d87ae24fe49f89588d171a2c4ac568b92be172c4b2548d8ab2172c2bf53d3811e023404583cd0e3a17ea4c8c01d005a094249fc74f127d26264c489588d174f4c3458990a7a71a1c4ac539d899652342f25107811e02349ce4ea18e36198a27cc09309f1387633684a927a5) (ReplayFast.packedGroup 6 0x47cc6c881fb0406360c2fe8d9d0bc6302ab98c63b115a36540719733091e10dcb988d92ae6705b412f8d88ae6348446cc816d1b12019c0ed957d0ed609843ca881f010600346c1910103f23602456c8ad1b025c760ff82010e8d450e24b9204915b48446cc851102da36240ed88ad1b0a03ec8a185a11b3a080c0fe96c59b22360c96582fb06fe5c728a1d2111b3222b46c280fb0a22450c6c881fb1b06339c0b68d8905de36349088d99115a361428880fb24c233740b696cea28748446cc88ad1b0a144407d926119ba033c8818d872d8a363a456d2111b3214440b68d89228607c40fb81f519ba360c6ce8d9101ee1684456572d819e038c2a956ad8a3a5cb46ca5211a42233748d88d8702da5ab2b97c37b1b1d5cb629085191b42365c21f8f22a42305b46c4972d1b3e038c067827f24223632b96c16d050e3622b0ac6fd0aa5563699382c2a4f703e407a921d9b0a387c66e48a98cb209b20b6c1db019e03844548d81040236740b6921d04e24fdc6c3817d1b1e366cac682911b42367c290924d0cb2364cb988d94a43b22a40b38d8091534874454816ca43b03841358021019e415c0b6518f83fa1d1a454c8a90c76033c90e86570cb236846ca80cf249a364c1ba8e1f1b0a463c6cc91b11b0e49ec6c7518f8a3e10c407d84972e5a11fc6c8881503f6080c83d92cb12d63672454c0cf01c2463a36ac51f1b4105b60708cdd02da4c8cb92416da2be367c66e806303b6033c070863b0cae19646d08d950a3e1b546c081ff03f207cc6c88d831b0a0bfc04180f324c61e043c38d93222e219436586eb02da09acadb821f1b160aa4162831f067236320b6c0db01aa099cb4d838d02da4b1c6c346d5a2be367c32b8da10cb2365428f865319ba585436a8d9d03ee22a2b0accdd01c209ac1139724915358546c246d59b2a16846d0863b03b6038c067837502be1e7c83d881922e222a4b9784851b32365c03b849d085e004400a91051b260bfc17982f909f636446c68d8b09c20fe436a9616ab1b03840b393f704e2363c6c386572b195cc62cc923b28115cbe2d08482ac2b3374b0a9724ae5b076c17f851f2db616846ce81fd1b064b2cb8ec08322095b6e71e90fb010a5ace0088d8b090a18ec9985615a2be367c66e80f301c2089c9cd93231b2a18ec32b8da10a3e498c6c9805f1259457eb4a8cdc937b363414c8cdc8c4f226c246415786ea09aa013c22f1b1602141138d871b025acc18785a11b3a080c10f863b137a009c3138d9702ae3664088828b1b19189e069822f0462189c57d905d8d6a5852013cd871b0216846ce821f005a009c01080e70a4e14b46cc8d9702ae415c66e4157886a01a401f915f20ba20440ab8758937b089c6c3802d004e5c7433096db137a3652b8ec597006a5cacb8e8d94ad6708bc6c582271b0e165c01a802d004e0be46d096b3241236742d08d950cc25cae2998494ad670be46d082ed1b1a5b6cb59572983fe05c2b4ac29b1b1d4ad6084921da0ae367c028921ca323464495a8d98a323493c6c98d8f1c3e36141c78d91082a5c7c1ba91910cb25a5424b8d94a3230c0c8c8826cad2b18ec32c86571b2a3684288843105fe11fcb4a8814ae4f4cb4b92d69b1b0d59ce07b9672ae27143c21984cead930c4429986e884b35b146c88e1f1b0a077c14882770512488c6cf8d891b1a493c187810909e6415c6c996c906ea0084218826d0c760fcc6cc91891b3a168412c815e87e733ec1c4871f249e364c2188375061e5b240848e1f1b0a488c0ef806b130e125c6cb847f102a41ec0af910107e6168496595b5066a36740fe852d22e95b1670f8d8503be01a41bc96c51b32144413b8d8905220a246cf8d8d249e042418190571b260084218849704da18ec32b847f1b42205440c82ff20f657e4b63c00d22015b1693d96af84ee3622b4ac7fd07dd49eeac6927b256b0c0c8a686ff07b24ad2ac6c2911b3d49ee1448d8c9c3f387c6cf81071b1e0a44b89521d9b0e0a446c75143a4f6362270fc1071c3e3654ac691431b423644b628d8d060e1bec6c78185067a366c20896af1b120bec1bb81791b0207acb4a921d0f395abe37d86570e7a1a5270fc10724f6362470f970aa28756346d0810722865b146c65143862610a48a15325a47a123a93dc1072d5d1bbe31d927b1b320c246c583031b1a0c446d0806505d6039406893252df2219488486cb0d9a1bac37786a11b3e365c32c8d95090a10c4b63854ea4f70c246c58085060636341888da100ca0bac07e85150de649ea8ecc1eb00ca0dfc007910b223e448c0098264801f003400791d8ae470bac18183051b123644112837f270b09943e09384a2bb1bcc8ae57219b42039406885150a3e148428d8d991b2a36746cb97211d4e154ab90c607210d5c7e0ef81e11b020e3c6c856db8cae367c06980cf01a2032cb8f8cdd11ee5b6ab8fc6570526367ab8ec5a12e371d046ce550b871e05c4093950aae3304446cc850f0a22144c28a8d971b2a36746d0843f0b762bd2b59c10919ba04446cc80d104f23624b59971904d95ace0848cdd04f2362406896b31b2a5c6c13656b3821a36140848cdd03be021403181111b3203a425192610b4257ac6ce876b0ede207cb7c82f92d663642b8dc03501a6123a302c85f0c095c6628785110a26365c6ca8d9d2d3e56cab8bc12b0e3e))))) (q (q (q (ReplayFast.packedGroup 6 0xbbc175938904e604a41c78d912b0644a29d4c4a32dd233729c4c6e512730bbc175802b006202fc49c82c31b160bb46c688f719ba09b48bec65722f75a546cf493980560bac01282ef0066007c018835d127209b432ec65d0e3d24e6019802b004a007c1ae83ad05de0bac08a8031025215cc0968d8109ce360c6cb89390c7619846ca8eed22fa5c6a776c3d31dda0f3249cc273080a4ea41df42ef9b120bec17a8d911b160ef4177432d84f2361a177cd8905de363405f802b05d64e2447b8cdd05f63644012930f1b0a039c8bd8d9905ea362c17e8da1018e02e4019803105864254356832d081e0d6444d874128c61b6c6ce81292e56360449c8d94a713362417e8da10a5e365c29a8d9d05ea362c17d8d91018e030c175811500621b8416183ad0796360c2f193890f56219c301517b85fa368405f852922f5518e356871ea70b12e46204afb8d42362a55fc357157e2bea966c2fd0b42191c9c2521d80ca019cb768d80a423145428f851b1b3236546cb808f112d47b66c683110532367c32b93232d7144a617b8d8a911b07ac03291f3225245a43b5876f101e1e540af91010b2e003400a90ef1b425a5c6ca8511111a5be431d96baa2d347ccabe8d93221a01e425184bb097236546cf8d9b19f61964b508490a25307ac03291f300060024002803f2202361c3cf8799265a206431d888d1b2a19846d090ef8a2a0bfc88550e99286044482b80232362361c279970b232236546c082591b1d41661839128a0ab5b2c6c64e5d9c3e33743e6d6f31b111dfe251851f00d20be4042877f03de07b40f18d911b0236141828e070f9a18ec72e47cd860a128c28f87cd1cbb04348f9833d02f61bac6cd859920aa120a3e6c6471b120e3c9f7477f8a3e0be40428e5d0efe191c3e6477f810a0be428f806923e61dfa72ec06923e61e2440c881f0ed6128c31d91689c0f10448f984291b0a078c877967298171a8436647fb85f2549a036c63b1816337403687cdae4e3622036c63b0a2247cc03480bf0c8e368429a83070dd21d0434f8d9100da45dc0738d8b011608943e68d8280db0bec0368d8103d60dfc703841107de1fec3fe87992d8e0322605c0bf1c3e361491189871b2e14b48b688f71b120c1c3238da0852f042c29380bf052e3634911916d12875c446c448ad9c7a11f214bcd8f23620a246c3427b84f6008c14b8d9f20921bb6011807d1b1a576c70f8d8501f210fc6cb8087086e364c2208033017e36642828e5d0a1e1bb46cd84ab0a7a250c41988311042207cb7e8f3503be07746c885e11b02360c8f685bb02e25194a9b46eda5761964b6b429784f6008c6c79059052e363213dc5311c3e3614a8f848d0b2e16bc2dd8d9b1b0209ec6c486610cb236846cf868b18161bb44568d988ddb14543764c0b817e0bac1798c0a915b367c34580bf0216440c8b696dc8ddb077c03291f30dda12dca97854284f714c424685bb1b0216d42cb951f0c7602fcb888d99115a47cc13d8d9f0caa41e46d082fd19ce47646c192cd1b21302e47b8d8c915b5c446cc85151b423c8c13d8d9e8d9f1d046c8427b84f60a046c391b31b1905b63b0937a817f076c0b68d89242236644568d9523e602fc66e8e1f1b0a302c6ce8201040607f46c08d911b064b2c17d837f0106441428a850f1b42204c6cb9733087e4aa483986cf0c121f0a605d2111b3202fc66e8e1f1b0a144c8f9816d1b12019c0ed8c0b1b0207fc0fc8d911b060bec04180c90f72414e10784151b1d302e9088d990a2602fc66e8e1f1b0a47cc4568d9502da36240718c0b03f6364417d837f2d8a18ec24992a90b2e365c04390fa9817363c0b68d89017e337482982ef1815414e6c18083259648446cc851323e605b46c481db2e5e441205fc0bf242236648f988ad1b2a05b46c480e3097212bc25d8d9b1b26367c82691ff23d618ec32a85970b6636746d08d812d5a0bf48ec8ce71b2207ec6c145459e46367a05fc16d1b1248446cc80bf0a2636741018d91040236041bf81f71b0a07f496588ad1b2a143c6cb843f0a2a36848f9924b10261e7cb99883b0dd61514274946320a21b3c304972a817f48446cc91f3243a36148748cdd017e36440ff8d8103f64b2c0b68d891b1e0dec409841d181736348d982771b0d02fe9088d9923e6302c05f921d1b0a05b46c4806703b60bec06487b92d8a36041008d9d20a61bac1079733819e03842088417067a3632b62c16d1b12019c9088d9923e602fc0ed82fb2216448c1bf82650026441205fd2111b3247cc4568d9502da36240718087010602fc6cb8d83087e07e40fd8d811b2247642cb848ca1d348446cc91f302da3624b628083000600346c181f903f636046c890e924955b160b68d892d8a0a1c6cf57318ea222bab62d2111b3247cc4568d9502da362407196c51b4219548268d932e620bd41778d8b1b1a4f5cabe8e5d23dd5cc607188ad1b2a5b146d08655209a364c9088d9923e605b46c4806703b6442c3b7957cad8b48446cc91f3115a36540b68d8900ce076c07182fd22161dbcabe80791b2600e40028437091a44942cb929721c24bce2d98d80a43b48446cc91f302da36240ed81f303e207d4b628d80a3e703dc07d921c981718ecb988cdd1c3e36144568d95242236640b68d8901c6123c24992a9086e11042cb8d970a0a021c97981691b02) (ReplayFast.packedGroup 6 0x45418083051b1636441bf87c112d50aa6b658d8d07e636040f680071b2a16840618115060e44a4870819d82ba360c0198031010a021c6c58d970a5e1abc16181a909cd05760ce86631b4205746c483f31b02079404180071b2a030c08a8025005602fc18391290552039c0888d990a22547488286cf1b390aa63318da107e636040f28083000e365403280c30a1a14bc29a85290f12365c6ce8d99103210d42d093a908f906761f98d8102ba3624b978d8d033a49ec0ae8d8908fe001c6ca8025005602fc286851101ce36640859388833b49ec3318da102ba36241f98d8103ca001c6ca811500660394189830d1b22362c1bf83b1055211fc0ce85170bc2365c37184e68cc705746c490550cc603940038d9502ba362432383f31b02079408a80bf06020c146c58d91044a5c8c1d8837f259a165c4558d9d0f7a1e8c45a819c8cc7001c6ca815d1b12191c1f98d810cc65cbc177466387e636040ae8d892e5e001c3318d9485df001c6ca83f31b020454012802b017e03a48f980e71b32149c2918d9d24e6365a0aec03102ba0bbc93d8cf31b190bbe0ae82ef0062189c23f42ef800e3654012802b017e143428f851d0a2236846ce8d990622462c073810b23da33720aec0071b2a00c40ae830f05de09ac1ba96f108fd0bbe31d80071b2a0fcc6c08115004a00ac01880bf01d247cc93d80e71b3236342938523226236746cb837524e505761f9803102ba49ec6c6913106b20e4a0aec63b1b2205746cf86530cae0bbc0038d951b42198e28f847f87e6360404181e507e30454061910485df001c6ca8da10a3e0fcc6c081e5010601940618115006600c41ba8cdb1b1a49ec13595b70f021e1c0728d8b0f4621941d8819d0bc21ad42738c0b1b2d05766c88193000e36541f98025005602fc336815d06220fc4286851105de039a1f8c3f3000e064c336815d062244a431d8d8103ca020c6ca806501860454012802b017e1e1c3c480c90ffe206483d87a912d6367429a80e705de128423f84351b2e39ac1f88d8b075a1abca0a415d9d42198c38c812e800f0fcc6c080072112458c66e815d000e0dd401886592262367c14c8d8ca2c7001c1ba83f31b02007c018905701a209ac844d72f1b111b3e1bf86ce9cbb0fcc6c08025005602fc72e415d806605742474e5da41604446c8916d06fe36220aec3f31b02030c08a850d0a6214ac2928d9d1b2e36640f6808723e6438401985970921001e00385311b3a0fcc6c0850d03da14946cc91f3022a030c2958d97010e4412003c01f000e36640ae904919b905760ae8d8d0066123c13f8d890cb20a646cf415d800e3664019848f091a009401580bf2112044444b905922ee5c82003c033091e18ec24680c323e6458c6ce85af1b3609ec66e91bb02ba12e46c6879d20f639743b087711b1201e40038264a37700cc246815d20f61dc488b96eea2c747cc019848f0c7612342b7859707e63604061811503da144c88f8083001e360c6c4812b2e29445e93d957d0532364cac48d9e9cbb00c405f9089060639720aec3f31b0204542cb815ca1130fcc6c08115006642241818305060236246c88d8b091a123c2cb863b22c61f063e0937aa1130fcc6c080c3022a00cc012802b017e039c44b88f701d204346cc8cdd1b0a077c880910520f6020c00187711b0601e4095812d097641e46cf4e5da4223684330826c99b70c0c3d4c03102ad189e1ba826e85531ea43ff87d1044a0dfc154831b23750fce1f986271b420c1c6c683112dad189eb3983f3024a360c0418129024e030c66d8d8d0606362488b86272d6233741438d9f1cba41dc6ca4e5d9b12019c28f878101e639746c24627a22e1ef41f98cdb1b1a0c0c6c483051b220c046c590891b2a189c455508987e6336c6c68125060a049c35e80e500661254844874aa22f04946c183f319b636341828d910602362c1d883031b120894b3980e50186045401991170f460abc0ce869f0d4217842738d9699b75af41f980d119b559ce1f980e5024a360c012802b03ba079c6c28d911c3e4c3c1878cdd2dde3632ac1c6ab2a4d54de2968d96aa5f361470f96f319b90a0605f8281050e363447b8cdcaa4f17dc27354659b1a4e2613f8cdca5bb1aac38f5129804a00ac05f80e923e6039c2948d9887e70fcc4decd891273363c13b96cb0506361c6c691b319b9189e1bb8d8e87e7058c89442ef9b32044408589bc8187030c6d089390db60bbc175803104d9030e49c82ef05d600c435e953705de0bac018826b12720be46c586b105e6363417f8d910d7a189c6ca82ef018e030c05c82eb022a00c41ba8359071e1c7c6c0857304da18ec33192dd19ba43a41f98d98a5bb498c8808d9320f641149d987711b32361c25195ea8c4f24e417793891b2e4b743138da0a5bb00cc01892dd0cc21aac1ac94648c4f0bac177803104d64e246cb852b12720be46c586b100660d64313538992720bbc1758031098e4e241ac95271b220e3ca979537a4d609b2a97c0330cc25cac2b79717025d549e1ac893905de00cc17f82f71b42362c33086ad28cb226cb95538985de0bac894c03104d524e617782eb006209ac17789391b420be46c5941505fe10146c8493985de0bac08a8031127214a429985350a5e36646ca8d9d1b2e4e241398375275244a46c085a112d641f47d051298062)) (q (ReplayFast.packedGroup 6 0x14bc13d8d81017e12542cb85a11b3a181404182a91b05181612c8d8d2bb609ec6c080651c3e36140ef82971b3247cc288910b0f3212542d08d9d0b2e0bbc6d089871b2e14bc05f8d8f0c2617c43a092cb24aa364224ace1f1b0a09ec6c082971b3247cc12c8d8d2bb614440ef8e3d092a3f6c18e90fb092e00541ba8d93090a493431d80d104e2422224ac2591b1a09ec6c082971b32387c6c281df23e600340ad87990f6e5b92222c51103be127c2ce844500223f6a222c49f09290bbe14b8d990a2a09646c695db23e6387c6c2827b1b02077c0328d8f083a1e0c3d9881f010a003413e8d8b102636241ba95b684b304248d990571b1e361c01182591b2a5c2cb57425984f609646c042978f520a5c085905700465c2c4a14297abb649ec33680251b4209ec6c08e1f1b0a0a5c6ce852103be365482485a10042014c71e8d932d5610c46c484850c76189cb6d427b8cda0bbc6cc80251b4209ec6c782971b3a148422285971c3e36148748d8d0f0618143d947a9a1d236323c1d27b2dc5111670f8d8503c60a5c6ce42ef84f6387c6c282ef03c636742dd8d95130e5afc6cb42ef817e11146c6810924461e0c1778d9d0a5a5b523c1ce1f1b0a365c4c387831b290bbe2228d8d05de01f421f970b2e1e3622177c513088a36349278d9304f6165c6ca8497086248ec23e427b800e02fc0b88d8f0f7a366470f827b1b2a36144c38d9705de11143d48d8c85df361405f81e303ba36741778d828f7b09ec6ca8007017e05c4b6f817d1b36387c6c282971b3a078c2cc87a91b1a49ec20e820f0f6e4424b5a47a9a3225b3a13dce1f1b0a09ec6ce81e30f0657c46cc4783888a3634084970c888b576c18a8e1f1b0a47cc00380bf088a36546c7841d04f6083c6ce87b30a261e0c83981711b2e4c5c90e842d126d1e0e70f8d851b1e107410787b310be09ec9218d9c888b05f46c796eb1c3e36144c384451b2d12560ef859d1159111670f808f00d6001c1448d87044e440c028803701a211149fb8d630315057eb9385311b1a1e0c24a85970b765a7c6c091170ed61e54137826d06ea0c3c0af81eb1b211e0e95d8d9b097247cc01a842f086e10fc6c98d970a1e4cc4a778d8b1b421bccb43429b85360a3c6cf8d870cae4cb21f8d2491b390c2601f965f1b0a0a2c0868d8c804b0c240858cdd07e20092377c10f0339198e21b8f2287e70c4432b937087e30444184cd9f033b1be40b6c5290aa505861818d8f02c23654136863b017e45f46d0921124c647cc0798d991b0a10a48a6829b1b3d05861818d8f1152367c95a829b19b9057625492c082af044482c40c399ba030c03787cc8187055c05f80c3060e462a0abc007005a0074017808f0d16365c6cf85171b2a19549d040c399ba00966c6827f23da3622007d3f72d71001e01980071b2a05746c1812b025a003c286851f0a3a145c6d08d9d1b2e17c496e84e6801f05b46d083091b12003c6ce80250056030c6c28e1f2ad25192061c16102da36840ce800f1b3a055c1f883f31b02030c08a949482db003c6ce816102ae0fc40ae8d83000e36541f98d8101860454012802b017e05b46c6919b1b32198c6c281df24c2337447b852d1b2e021c870466382c2003c6ce802502ba360c0b68d8d233636641f883f31b020c246c481570186001c6ca864723b236440158e1f261610a408696d119ba14b44fe833d263609e46cb86eb102e361c43282d515f61b1a0b6c3092dad05861f883091b12001c6ca83f31b02030c0b086ef1b42191c8ec86631b21058607283f1061236240078d9d000e36541f98d81022a02dc8f9927b1b32363472e8307060205846d08d8b0f3a191c0b646ef87e20c246c483f31b02030c08a8313061a36446c581eb06fe46021f8c3091b12003c6ce80071b2a02fc2cb83f123e649ec0ab8d991b1a039472e83070602184c6d08d8b0c8e4dec70886ee87e30fcc6c083091b120fc40ef952e8cc70c1482a43f187e636041848d892e5e0fcc6c080c3022a0fc43318da1033a4412331c3f31b02030c08a9105000e36541848d890c8e1af40078d9d02ba360c0198085010e25cc6c58d970a5a17c427386b10cd50fc61848d89001e36740ae8d83000e365401980e507e202140438d8b1b2e0c342f884e71b421ac49fe43f187e60fc46c043098cc6003c6ce83091b160c446d0808501860c0c6c6927b07e63604032830f1b2207ac3c488270dde039408a80bf237e4382377c15d1b06001c6ca85e10be21e0c6cb46638cc633740ae8d83025a00cc00f8025005600c4135826d2a2a194c367cd9f256a5adc6c6466382ba360c096812b00621c7c136865322f511fe296966885df14b4154c5f10c25055e012802b017e03a48f980e70a4e3662007c031001e3624154830f02ae003c6c482a9061e0fcc6c081ed000e36542d0815d1b0604b409580c3022a0bbc88f8085010e362c6cb83cb282a1ac438f42ef80620bbc31d826c855336440038d95022a0fcc6c082a912d61e7c40c8799001e36240f685a100ca030c23f911f2df25aca23fc15d1b0604b493d8d8d060657a431d82ee8553003c6c48cdb1b1a49ec1ba83f31b0207b40038d950b4200c413786ef04d5003e33196cb1b1a001c6ca82a91b42191c23f83f31b0207b42d080c3022a0bbc007911e8cc70fccb978d8088ff001c6ca83f31b02) (q (ReplayFast.packedGroup 6 0x5522177d6a3095e35c2170c3db079e06aa16ac11120bd0aa61a282492c620a9c9fd81bb06cd0a6e2ec9296850304dc6ed858484f71e3c09d426589b61ae212cc10501510586189930c82bf44641ed9132819b03e413d40c7818e3e9c1658f3a818f0b341648f2e818707ecaa340bf860e1bf419d407189fa4a94011946a807f03ec9164027860656c419a402588664b6a007c4d524d5001e12c8cdd0f9a009412c8cdd000e364417882ff1b1a368414d8d8e800f0094063825919ba003c0039724804b00946c6825919ba09fc6c480251b1a009c12c8cdd007e5ae2012c02700e2365401280d301a2032c05f8111242236646d0850f0186365c6c4843f05021512061c0711b2a096466e85130a2a36746d0866102bd01c612c85110a3e14746cc8da10186367201fc227004a034412c8cdd04da00fc6c682991b3e4e6c32b86d51b2900fe01280d1017e04449088d991b4214443308d94800f009411380cd0196096466e80070712363c96382951b2605846c64027804a0334065825919ba001c01f89391b12003c1c48d8f052a0a3c6c68d87044e0bbc0b08d92801f003c6c0802501d2034412c8cdd04d609c486f8d8705160a4c6c68d9f0222043432c8d991b0a36540139260807f003c6c0802501d2034c12c8cdd00c636440f582a91b1a04446cc803f1b120dfc13c82651b0d00fe1548d8d00e2364412c8cdd21ba361c01f8025001e36040888d9903d603a403191312b6e08c46c596f90ede45a2154c07104b23374145827f0552361c1138d8885530094068825919ba09fc1358d8880e336441548d8905aa01c46c98007010a362c11780871b2e009406695931b0e0964b4d8cdc80e30b54006800306ea003c6c081eb004a03a412c8cdd00e236340888d99095e4cbc03c42d586ea003c6c081eb004a03a412c8cdd00c6207c88587b30f320b540078d8103d60094074825919ba018c00380bf1b324ba40888d851b1a43e420b92691b065c1ca9542d584b2337417082d485df089c96342e1804a03a412c8cdd00c6003c6c081eb22161e641ba8007017e04346c290f9111a363c6c183552e0a43c2154c375001e36046c881eb004a03a4069825919ba018c13c827f1b0e36340888d9904cb0aa440f910b220a1dac8918005002655f403c82651b26128c31d904d1b290aa601281111b32003c6c080e904b23374042800d1b1644049d9907b1b261dc4abe400f855205ac00782ef1b11003e012800f021a361415482f51b2a16ec6ce81e30222366428985b31b36096466e84b905c203a40318b4712a24eea17ac2e1101e0094007810d1b0a04446cc82a90b2e03a412c8cdd000e128c288931b1f42120c6d08d970c76190c6cf93d71b160bd48b981e307e10bbe170880f004a003c0888d990552165c068825919ba5c9c31d938f0b723654b8c92e285c3003c15489391b120b846cd85ad219a44c4012800f021a361449c8d890f6603a41c7971f20a63642170c02504b2337400789391b121dac0888d9901d20334065800709720c24abe8d871b264374113838d258d003e12c8cdd1b1a5bbc154816b1b1a00940688259001e3372154c25919ba0aa416ad6cd1b190aa600380bf02e2096466e82a91b220e3c3e642a98552365400380bf02e24ddc1ba82e11b120b5431d86470c8636846cf86fb0d2d0b5601280e904b2337413c8d87021a36140f0806324c6364c9d982d51b150b86012810d1b0a07841548d9504b233740888d990946001c05f817126ee0dd407480632e4e363c31d841524c65bfc6c98d972e025bd43b5876f1b421fe41f590ee8553001c05f8d8f02e2009406982592dee3372112c4e923a50096012807184b25af2012c25919ba36341548d9f004a24e46c486592e4d009615480711b3e1bfc012855280e3009405f82251b1602340384225854208946cb8d9504b233746cc84a3004a0aa46cf80bf1272362467d83f322da1aec4ab8da085ab5be4891937a844b009405f808f00e345b44de40259b2a096466e802513fa0f5c6c7828f049a361a012c2c50552009428680e51b3e096466e83d900da453419e8da11b321bac16b82e11b16361c111877f25be36743509536804b0bbc6c482a91b3e00940368da10c8e36540388d990dfe412a038c02505de362412c8cdd00e20c0419a82d5065901c68f982a91b3e00940368da105de36243238d950c764aa46cb851b010e0bf412c8cdd1b16089435080711b2610dc82684912a3e27f46ce82c50d6e1fec9c287d11b364e0c97940718a3612bc21991df2d0d01b637d94e8804b0bbc6c4863b0552367c01286eb0df61bfc195832f1b42366417e86471b2a47cc05f92110822096466e806300e24aa42988d971b3a021c7038d9103de03243c487fd10020fb436490af075a1a7caa08d8a804b0aa46cf8025243658cc19c402585520bbc6c48327004a36646cf825919ba018c24a8d950a2201b46ce82791b0e0b546c5808505ea381c3a344958c7602fc038853128ea14cc6d0407180e2125407340258c7602fc0128da10c8e36542928897092b00bc24742ef8c760964b938cdc855309648af4297a0ae4afcb48427b85e6442a12cc6cf052e36648f98e1f1b0a09ec6c081df00ca09646c695db05de36841548d950caa3c8c95486ed1b2e367498b96e685530bbc6d082971b32387c6c289871b2e) (ReplayFast.packedGroup 6 0x6c4952933724e64bcc1ee83d307b22ebca7681c08837171c0c541c19d5207040989316838332c40ca912f0fba1f943f687b1225a106c0e04ea9996206542bb956f0fba42ac3f68ea8a6c303bc870527383620f6499b8bfa9c4f19d477949119c4e42d2483d273120e2442979d33725e54c6e05083eaa2b707f40d750b7a84a42dc9394ea9a25a0f94658915b1d514c5e14d8c8ca6131d4464552e18ea22eb21dbc751144506c61f083d929021d3c98d931726124b8495283e107ba0f4c1ec8bed032a1a3c49e8bed00520d1439681b126c2171ca7a848915b644bc3ee87ed28a64d0c1db53618e5a53b41a2912f26c21f7438690ab0fda179c64783b683632fd4390872d036253b49b0cf39225d06c62e394f50ac64a5c2c6814303624cbc74585c115b605d477084a71a014cbe21b91ed091d4c6e1ec941aa62f0f4c98ac3d9261b1d3c5bf53098e5a4bce1ee83d928a14ba686c95bca5c7041c88152e187b20f841ee92e129021cb409b9450a5c30f64098872d0536507296fc1f518154b7604482e8a5b700cc011815282df05bc09752cd8d0e1a3c5e152cb832a156c856d0ad2b914b0682895250b814afe02f9124a56b13b428790809bb7376c85a52a587a60f84221527b81da0262741ce891ce218bc741527387ce5722934c71b1b3949866a6909f035549561a283f0a4870d149a5521d88aa0a02221c56b0c0e59ec9e7921d247617d42979259088518262b59411043a18242fb523b8ad6181c9e792590b7d48b6ae2967c85f70bec17b8f64a447389c1b3521d8ad6181c9e787470e3e07ec6a65211a6c216c492c92aea3e71b44b3d51f18e3a56328f6c60f25d5477e3a68ca4a3b3049cb9451bf8e361c7499394152bee19928ddc12b0361466e2ec848d0a622bd43a1414d8286053401b5191843a061a845c163211543ee0ee90faa3170774aa749bd808226f2222c0fb0889460607d9692927f128449f517d89ae59fa488c3a112213a6e74d90d2a2bf09fc8af4cfd8a2e33f28a1c4eb2e253a860888ea0a17b14448a14a87871e2a1a16ec2dd217945ee33096c889e7042427940bf822202fa8b7c08922dd45ce3119604a2d308b4ad0516781d6573a745c5d92bfd22a62cc9408911b06dc74541d383a622320e3c1c7115136be0408dae836707e40d95163820a5922756c2291d594456035957a86b7045c88a422f845e0d6a74dce9b2981457e18a9314a28f1834a1b5133886e11042c951318a4a4212894d3bf2a59448e8398fe70a0d448635986b90a664ffa88fc1011d19445e9ca8e331c852436080890ca20314ac95490730b565c5483c8664864f17c419350c180b6430287dc0ed23e143c627f92a32176497a874c303261543960f295e4a1bf085421650dd8592579a857c06503d61e1a844c3d507c254f282cc059087213fc236500d8be21f0a177c2ef2d46129c24f84991acd0bbe177900d096612ac6b7500da01a12e46b242ef85de403a677ccef1fd5415618782709b8f185c33885cb1b8d414e0a7829a8e571a24395847b0c2e09843264f798e523de2824c73b27e21becb01501f8da64fc27e8c60b2469371e6e3908e9f5f1f641694fa7832617ea7cfc61729491b1e43286c69b8f371c4214f5b8c2e19cc3244f298cfa09847cf42ef85de407a77cc565150647322c2c1370b093bce319933d1b3d3a8629496149d2349548a3920c9cef0d54095958e9cd71494085806b060656bcb4c84f3003a4c3c93a95569cbb18343a14e3f81ce182c9124e3d8c12067a711c6db24d5387eb7d82e89c2358dc3844e0780ba388a6f2d27727893686b40923c9b3f0d141b34d9d87260e5418795e89b373d941d88f7c9b334334a7745ad8e8a1ad41f285ac9b2f0d2c44a4d95808e116cadf80969b27092443687df2cc218ca3e8ce351dee375473b8f5b1eba13b40ac4285850a1f42631d4bd184a114c6314d918a2249826c7c1df04151c5e30b87270e2d36361a28e909b17559cb04928a9b13195cad34d878dca1d0a6c2c671276d360e0d581b103fa17d2012c51b0049360604882c91bd535c691e848c9ac70c3c9074d3789e213bc7e84d2195ce2b7422b8ade9a1301748fd4cfb80b247ea679c6d127e102ee2e8884d10a2203c3db847d018a02ec1054cdd8a3a166423e8cdbacba1742605d1670e8d2bee408876d08fa02ec03c4a8783fe0c3c20746018a3218024dec4b313024484b2f4987ab7243948e2478d82321e324b5c51925c1255e0fa821d01a2103a4a8c45728fd250e1a69535299924e608f81ac9153047c0f881ac911b040440bc0550155204e91e84909003091c3438a86850b3ca41428d368fa33ca469b828304ee34823e6c03505760b041868e3e8a8b091c2a283688f83136c91047bd8d2255c23d4cd411f7212bc7d947838f061ea468482791df11ea614582751a0d1e0e7798d0504fe3bc23bfc3cb27211bb6018801f049d1b56a5486328d9f080c86946c98da21d12313c4570c61181623385928b730d340a583728913158c94b95ff0b1a05340a18489211516b615083b48a8b4cf431a44d5a7da388224ac05b00a20632241c34d21950fce7ee8faf07623ba21f8c24726950fae28585070872139a037c08f00de0c44a43432d8a4613f4271432b811e14b498440c7818e37b46ea82c71bc90c9e0fe949e861307f486a42f586aa)))) (q (q (ReplayFast.packedGroup 6 0x39c29886610e8509ce47382670cbe22fc47388d9234a09cc14b88ad236e0e3c0c5866107120dd432f8da90fa234dc7de8df91cb23a2478882cd24e134de3e88ded05123c1c7288e811f9a440469b81588fa344043e84ded9bda0a246ea4da98e761a3246cc2970e7622b44738e03091a034c82b85b9007214348218273234a0a5c330865f04d236a434694ed1fca3d348028fbd1bf23ff407e86f3059a2362701c8ad052e09cc330865f11ce09a46d48a0928a5374e6fc81bd1e2122fe0279709117d36a68d2806b2b2e1cecaca842d0d1a05e4083817f030a16541c99057236e0d5473b801d01ce14ac298848b224236a47348e7523e201946e98e03204d239e330874511ce1234330830f04d65a7c3a148e781ca034c9d548db8fb60b3a346c8db0d0e1a343478c4a91b7236caf68c5891b71a0c34648d989e2398a139c053086e3a3c46c94df091e0394139823104664dacb2c42c7858e374246cce8f09e6014c14b88ad00d65b6421b846f0cc212342b185d90e7e455c0a78143219a00dc6f1808d01121a2c88382e9018e236447388e911b60e7c9e15157a52e11ba747c0531d1e415a873c74d18893a3e21b805300d6032c0699505091e1234133865f1d1d249624d8924a04740648118497204d431e2c28137244540a68148bc90e9a2f2a814c74f0ea23162731ce630a813f6e39e8e74915b0144b6940119fb600444564db98102021c6dc50258bda14b4a92500b8a1e13b429e8e63a26a0262701ce032052402c731902501e20bfc8634e8fa7aa556a737ce6f1d1e105c7404e9faa4253bc3a24591829a164274ec34d0725117e2bd804b08bd3a6601994069cdb1c7c704c5730ae200da6d4ce951d3a36a47368e091d3e344474c50c780864ad2835c04303764b9281bc10d08520cea7ffd43b01ca4e0a091c12327893eae123948b0e2d3dd681b8cce98f718ac15a86b4852f5c2c32c8035052e03441364c5fa0d61992608c08d28010f260fd83c91a992c766088c5f08aa31ea0b6c6ff022205b231ac617048e18d24ced0c70e6d266e33885bc9333037c94648c783c607b473748c586f63a3a45fc06b009e584a1f3c70512ba1d0a1c0c05308e10dae2b585be832f18a426e86ba804f14548ae401b9cae0d841e883df00364964772811907ba0f5c0cb929521ce37dc02181bb02721e2c3c787a10f6e0dac1c08fab004e3ee41829231066a3c3c07481dd0415009e02180ef0592009a1b5c1bb02323f649068fab17aa4c020cbc3d707ba0f7c1e8801b24b23b941b08e57032e00c4019812706e6439c6fb81bb0086046409c878b0f420dac7dc930313363eac0ff920d1fb10dae0dd8119008604e43c787790f161e840778027012e0b242748fab207a4c0484a830d1f0a3f647ff806703ce4e4c290851b272a3fec7fa85e12b31065e1eb83df07a2006c92c8ee51cae065c0db81bb1e1e37dc0f99186832f0f5c00d83df07a2065c03388c7118a22fc7c283e7150e3f620cbc3d707ba395c1ef83d100364964772811906c20dac1b990e71bee010c4cc8139004e1e2c3c787a1133a03840ed81ff2602065c7ec83b11f5526760b8899b1f720b247d58229260242541868fd91ffe079c9c985210a3e3fec2dd8fea93374c0c7d5920d25ae3f621b5c3d707ba395c1ef83d100364964772811906c20dac1a88f47009204e43c587a1133637dc8878d5905163ee4a9e8fab241a3f640ff92d69337395c1b083df07a2006c92c8ee502323d1c02481390f1e1de41ee89992376009a4ccc0ed01d635640bc8f0e804f04640dd91f48037006c7dc8027163a0f7c1ee9161221e3d1c455c28b1ab1006e0138089163a0f7c1e89119252a0f741eb915700364bfc3b0c7452ad21d1a013cb1d07be0f4472b8df7004e3d1c1b9929507ba0f5c1a983512b1e3b940dd87611f7254f47d582cb1332266c4ce83e725fe3f623b0ce571bee2c741ef83d1004e0dcc1a9958f1dca06ec38e83dd1d0e0d849c4402787ba395c6fb8043163a3a1c08b83d123c63ee4981810d004e3eac7c289171fb20dfc92587970f3a3dd43b0842f26f618ec1eb89fd066a0c1c2478fff11563faa48bc1f508520c1448b840ea3c7395c6fb804301023a1c1e8836101de4e84114903d260242541868f8501c20bac7ec8fff03d60dfc9d48ee50376045c8f190f8a753395c743811707be0f440d791050a3614849d453a19bee395c58e83df07a20d847d593a103763b94376958ea7533fec2f88ff4a7430b240778e5700863a1c08b91f4a3770f447a38373233a0b2c1a88fb92a7a3eaa873c3df00ae439c0544b1d9cae3a1c7878361163a59dc6fb4b1d83be045c02181bd01da2c7409c50e787be04047878e5701fe356401e81031f7203a41e8836123763a1c92c8ee5023206dc0ee90e70822105c7ec827f150e3e128ddc10101fe05540c340db9a9a46ec06d917d2a0d4e6e83e90e4a713045c077804302721e2c3c787950ef202541648fab207a575c7c2924b1fb14e1604282ed22154e0e0888552a6ef09246c2517999fa45e47d053178636091436a4ce98a0e33a42814aa9848e338433a8aa89c2704dc2ac84571c254bceb038612920317248488901097d4a9612386831b19372633986171b9149ce20595729d5335c433546358cea18d2670c3a719c107061f08a2483630f840d89337144a) (q (ReplayFast.packedGroup 6 0x1a8e5c38b8d2976230231ed2211cc6253a227c44f1819179686986d30c46580482886ad2c2d11664aa890b0e01113e15a8b8913c230f422786d326da434c9f883fd08b230c460e936d0bfe1b4c2ad8b4b18ae132c1d785e50cda216c472888514e915861a5872510f5116631196012c0e414451f84de889f30c461e8add0c7a307200ccc230c32132c4a289490d7a291c351844f08b2220c434886f2566192432582210fee15742b08019103211f428e94d1032a0f6c4f147f78fee4e7231ec55b1696315c6298619075e19b45bc86bd0c7a4fc44728b4d14ee0d2ca108ee296f31864265939d0d4617fc4419363169a0d2c394887a96971a1c1d78c4095bb307467984570ab62b746298b4d0c2e0d2c394893f20e12b7667986870ab630fc22b86170e4241c41a58b46947f00d451f4a759dc629da523c4cb254d27864f08bc093df00a4368870112aa232c3a1920b0d9127863a78c44921700a4aa844c9869a1ab438f42b5981a30c461e84c9056a19fc60e47f790f617fc1a59363168519fe26584570ab60ebc336873f0b8e22e4421883d110a42ac35194410bc90ad615a8c4089933e44b2682b51a42132461c8c550d1a0ebe2658457075d132661d82b51a42132433f8c448993115c26484cb26ca4a9c378935a89931d3462b43af8ed2510495342b5856a0ebc264934e875f0ad41d784c98db6188c3a1874504064e44964871e875f3e44b2682b50d2633440d9819308d2348422b8e950992115c61c8c51075e2302264c1b308ae132474a46cd8ea22f02264c4c908ae064c3188c3b075f21cc422886b2156156c45c85e70b06166c0f695850f3e219c9f2854b202d0ad615a86ad1c464d3c1d746bb806252221d7c3af0d3a58448288e22875f3e441d7964c8d5b54948129224876707fc60543af856a33443498b890aae11a469084571dde40a48738c5918a20ebc3908617200e41c41fd834b16950ec68738c42856b0ad482883b11352137c22383b3269d19161eb83db15ba278420cc249026e3bca1d9c71f0db619acb07874487633e4415a905107621a74b0843b1856a414478d964d07621a4c66884690ab610645c88c5918a2312c63187210c2e3bbc7d883b320e110663498cd108d2348422b8eef08322e22264c74d18a50ec635786b12c9a33442ad83b118b231446258c630c2e1c8483883410e3d0ec63498cd108d2348422b8eef202240741d8903d1f36191c5c68419832a2f2a1d8cb93032a2efa15ac2b50762303490384191862481c61e8c1d08ae132453a8c5126d2171c45c890b108513269b485c71172210c4388631187d10661ec83dd0d7218540d883e1177213246198c1b187230a49b98559083113267e68b790ab6115c20c8b9118a227bc5768c2d068a1c9c70944199f6e30543378a470ea20d1456443b1856a3e4490384691e3633443498d212c9a1a7c2ad84571f623c1c777901309922e241d883b3200e1d0435d901d0c2a18a417c90712a3e404432286cd2ba10ad615082b51c8e1d1499386e30d5a0aec38f83d907ba06c416b83e106822ee42348bbb1f9a3a3c3fb8b790ab6115c6128b911792065420c8ed8984b30543378a46982b1d445e24a478c2e41c43a8872717791b3652386cc875f2e4462c8c51075e1c84b2a4bcb8e9a1d444f883db17952e4e3a68b92977f07041f0874d13dd0ad615083e5056a575c1ec83dd1c4606c43fb8bb9982a1d445dc47f78fee2eee61c8751177d1fde7e687f716f330943a88bba8fef156c3fb8751172231445768c2d0e4e185c1a28e128fef2de45648bc50fee2ef27e6cc4b0ea22f0a7dbc75116f13e4660b874d18293c6e61c8c3b8e9a30ea783d01b2026178c7774d21989a1d346254ae195de2b7c5748d2115ce371c57042b586160ad415d8a4f046a518a15ac2b507b25a9c747c9d50ea227ba740c71b0e821ad273ed53f02060cea132c265079656a2132c4db0e821ada0d1d29103461c641324e778492503a132c4db04ca577c2fc4e6b805246aa734d641184d398e31495989ca311942c64e2da04a41ccb0b4e0b893a3e5a1c1c43108b509761a28d8484230d2c12e83e90705083610880b70419380e24e8f1a85a7024c1694ded8cea4ed26e6c51108f936fe2f081989b5702dc03c4d1583c6082a1bcc27d1a290dde1bc83771cf923164628f90919b188c46646318c2e19bc31842a990d621d43f687db0fce0aa2669c56520712bfe92c8aff257926262ae8988927f24fc669868918a524fe33e867518991d4e49f8d770ea6408248bd1b3122e061a6b9c6b30d720c34af1497b861647c249fc97b127e35ca6d4c34b068a2ae26c5c675205934de0838185249a16525ecd4f30b1243025abc40d2c1119866c595670e89122e20286c8852f13b4445426984061d0a035c26916ae01ac085921f04d22d5c245818500d605e47358661052e1c0a245c26916ae01ac085848b0cc20a5c82b801d17b205a48b6870297b309a45ab818b0b5e4db2279ccbf054e2e9a035c48b0cc20a5c035870702120c0c279905702d60074027936d0b5e4c2c0c54b5784d2561c24648e7acc6599232fc65f1c15236646c81bb037238b246cc007036e373245fc6a11f6d1f46045941e8cbf36fc0de81b71b5509ce5ab839b17b109a633088e704d24fc4ada426991ce09a403588d904e6041c0fa9057003a) (ReplayFast.packedGroup 6 0xa4ac941578052055a0b0c02902c12d0e01496a4964f00a4b014aef80523aaa574c0292acd2b9e014956a95c700a487e4ae180524a2a56fc0292ad1084e014821295bb00a46f14ac38052541a53bc0292a090d76014835c94eb00a49af4a73805245da537c02925a129b6014930e948700a48ba4a3f805249e2514c02924e9224e01492088e2f00a4905467f8052426a313c02920dd039e01480e6806f00a401b45e7805240d215bc6d1056e18f43a1444f8c524f5200cc893089e189c00c93370bce278c60f8b8907ae2b7c4148c210cea185c123863310ea1f9c895839d07b22d0c5378cf30552308a2f3cc3d089e189c00c8893171228a441483d907ae279c6208c3f14e22b941548db280333074449844f003219fc61e8b89089e189c51480291782254c6208c2b0ab21ef461f871711b6179a514c029187a113c00c86271196238c31887bd0cda30ac60694b7187e230443988450e7a171ca334893983a0f6c227862700322e2461e83e1178229c44498c410052254c46d87bd187d224e014895323e60f7c3de8c2b15ca156438b4627983a006422789490cfe00642278627129218c44f083d7171230f46228c2b18822b942ac87230c320d14b27889313d72114a46463180521b4446587c10c62279472e82b322ea42c471f49e58da2136c3e08a4f123b0c2c3644627983a113c00c89490c4e19fe303936d0b49189e48e894913c2113c5c48e75187a19fc1ba83fb07ae434c57083450c4e52dc6158dc70e6524764a489e108d2113c00c86d123e639d42ef8c3d07b221ec60694b713ce29c40498dfe90f74f7c05781030e09212e71186232c3d19fe62294b7185631045a38bc70ab218641a593408c6300a407280d301c638fa313cc17185e314c4f887270c2e384a2d2d2112475113e60e80190762113c15a85a517121cec3368c3d07b229c44f38627188218641eb841915c9189e26d8e2307ae30fc5728617083116961ed82b4889f30741d88019089e181c61e873d0e76171c3368c0d0bfe115c514884b0c6230b42ac946728e2210c62a88710c4e230430a85a510f63142318ca291096115c2ff867f1856210c2ac887128e2189c3188c410c2a169461f887b8db611d43a29617204a388a227c3b1266e30f41d8873d0b8e1cec3368c0d1856115c2ac946728e2210c438844f0c6230fcb058c408fef49142fc444fa8e22304227467fa8ce30aa2f3ca7107ba2b921b3c2951a59006601480190cfe0d9c2f383db13664d143de887b123a306c60f89e3168630843fb8a3e923b21ec00c867f06ce179c4d983d7123a30f243dc87b170926ce0148cf30e760fec9b193f129461b6437c86fb085a53c41f5491d80520f6c9a287bd123a27945718c35048e04dc30b8e26923b0f6c5a3855b123a28fc61f491d936637b44f5487b805219fc1b385e7123a2e2c5c387bd0ab62e341eb8ac31bda412459345e7983a0d9c33f887b0bce2e2461880290ab6290c5e1892f159227543de8137068a2f1499b8fab1779290e0148c3d12a61ef42ad8ae5266e1c5a2f3c87b06ce19fc5c48c31187a2f0439d8691187e156c4f3819507ba29c46d988db10d6310485586d10bcd28fe30b834b0e52098433a90a52882454a4f4c195120d21ee1b3867f07be0f845c48c3d186200a45728a71049221ec3de86d30d22252eaa1870290f70d142ad873b266e19b438b8bc5177a185ca1992b28e2f0d1461f8c2b19c21f9c38b4367983a278400c867f06ce00a473a963d12a619842a483330e0a1c3643d870886cf30c44a489e112222e241eb870d13c224445c4894907ae252c4f38a7106ce2b922f3d2d50bcd0ee62b087f10771253638d83510d9242544a7470d989a29dc5778e6904921c324a5cae713d20ea46ed494987b62782399cc3f203e2d1a1b3c249026e42d4421884710e21f9c1b383690e261cca488c3d913c121ee369869890b30b0cafb830b0e891a8e31195608cff307415a83b10cfe2e24351887b10b230c243dd33707f652cc42dc0e1019e0ce4acb48598e7a171c61e83db168e0d2c57289e7026e42d453888470492522a386c9111b3d1a8e1eb82b48cff0f6415a4645a0e65582264c87b1c41113e62a960b18a10ad63668c4280330ad422784c9129200646098b831812303c30c873b0cda0f643228a6c8033113c15a84c9129219fc60d8b85183e308c30c86a30e764d8c9f8866d0d2217fc35e8c21273a1c3400c46a396861a8c3fbc55d266e3062351c0290996252c42c885a8cff00a422782b5099225247398469147e19fc4a6904900521a8c33f8c370c32253422b8b45105230d43fb867504c223042ab855910d6562c61488771f2a58f433094a501a21a84ac68f668cff19fc39d873d0cda171c1ec9477048a29ca51fcc33171631242ad84cb147e17fca49861d10b24e749f98b48947f4db49b18c471692216630e885892931b4436487430c7a0f6435644c98992303246dcdb3048a0c6c43dc8db10e91ab61858a4f0d5a575a264c4c91839216e3de8c2090b30d2c394887b10b2220c9ac44c9889e0ad461e84c9186219fc62047f78c2e0d2c3949341148641c2351cb870cfe2e3a264c4570da2179447186c90e8619b41f282030c7a0a84185840f0d46132443588730fda21141da873d0e2a171c2be44c988ae189c46086390c2a091c35984c915d1))) (q (ReplayFast.packedGroup 6 0x5204a0e8a6116fe2fb41a582a70ab606541dc506187a23a8a82ec3df1d473a8c82dc1b109e93a8e347872d149251445308adb29b513d63a784f49c8b57dc4bd87449b2f17346504d3d9aae35843508d3c960b27fc503847b13c522567518af88af3186483844f5874a1a3c392902f0e6e2284436872d0af2292400c84f5283915e63478725205e1cdc450886d0af2053c524889526ca155c2248592912b18643928d9707a22dfa2bcc72d112a1a3c392902f0e6e228439685790e5a51443478725205e1cdc450886d149218649b28449160922561cf94508af33914a28872506862fcc436872d0c324d9444a8579283939167228ad2a093016c9d3503b848e2f3281bc7210e6d40d61b1870f0e6d2f1e3e180de960b1f7c1a18b04977718445e3440381f62c820a2c71d02890e662018398927f0fdc5dd467b8cf624fa814c0f120d5407699794dea03703ac86e50138a265c0a803c52d20b9111e38c84469f4f03ec7d34d9181e636427f6c305206d36e60418db892f70f1c4bd4fcd871647627dbc567299520061d488009f6307fca85402785e6009a4acc1e712b10d6e01e835a9d23046c7484d81862a3602300c1e30c013eae07c96fc807f078c01f4447888e560a7d3c5112b593e6e1a695229f2b4434ab64c5581c631527c8c5530a092b0e38e94cb028b0d440a2860515853d9e96f87469e371d143078ae89e0f0d2cb17433f85c60cfa779c21b030d3bbe3f38a78942f423c50b4ed98e9a2c62755c74d14453aa609b948c9d47172c5814e958a4e55925b1c7230e4a2d8a596c34316593a3e0ff87469cdb18443a14b758e4a1c845ba4e69834e17ea6e2c61d0fe537066e295fd1b823a8a62ccc590c0e302a731d49119093976204960896cb1c845b24e3f804602a271cc74f16712d96391872516c938762e390b89acb387471c8d65095a35ba71ed5091ab212a47f5429b8bb2158c728814d053530a61a28c2893d755bc09b89eb0fc9389e345866d1d351a3e347801897cf1c8c390874f17cd384e20691549c231c0448587029c13102ca694dff971a17d26f6c0e1019e0ce24dcc26d29de26e21fcc3f91bc7059c1cb4ddba8be280a6c5c7091a4315242a380e699f7034c071821c8cf31a1433c4ce18c1a1d1a22cc6d108b1334601a8023049d05460a8867a98c75554af44c598ad638f233dc6870d1e19ea619ca4f0d6d0546619901f02a1315e0c3924d0b25315694d95cb226d314e2b28c51acfa047c2fd4c4d8aca1c7a625c17b0729312620580e6988f100420180e68bcf0e441ca8401245105463a792cc828b05440a24467886e2bd2232c4670b1e1634232814c88cf159c2f3814d08ce165261dc5070bea02745c646658cd2199429895789873140c67d8506950715945414c378406039a61ad3630a6a4fc2609cc13225d05160a2803698671cb43464c2f86b25562373c6e70dca039a541ca83237930b63a68cc09857058c01b4c298ab204dc911857e969b017c8a8456d8ada2d3236fc6dd0dbe039a60bc6c907fa0ffc3688bd98e6610945a1439986aa08040fe8eed073129c691e907893c31b443648b5b0e8518f6368863d0d91244637d87428ce318343a381fb226d006600c93470ce1220e3098c0a8ce319c46224733866642c2338c9e1079e30f44f08c1711060dd467983d907ae0f6c4f38b8914e21ccc5728c410c2e19c412482a90c65220e4888c3d13c2305c00c83d91852220c5c44949898e3e9a441ca71186236a45a38ae5185a09242b2839f032652bc61593cf0bf6220c32284c717b23102488cc3d13c2305c5c4891106ea33cc9f886bd07b225241eb819514e21ccc5728c410c2e0d143f94911971230f460b8c29122225240ca8b47185b0d2c5388ae5073e09246159343223925264a489e6985729c461f937715c9191636886230c8a5802614c3d713c130660ca855d183130961a18d8498471a643844c1fa6c63f443068c1b8cfe2c9a33dc67b188d17ae9b686cf25e5070e0e185ea983340ec77146ad8c0e1d1a31ec6ad0c79305e00c9347076130561fd93f102ae10b2609c19526dd3046a508744981f21ac43f94aa97b30a9c93f4b5b84062d6c20745a58c0e16925e5c0d120b52f1e30780e6978b10a43b04bbf977e2f0e5e184ed09d637c25e1cfe109e237d25dfcdf71fea13bc7f14bbd8dca1a5a5ddc3fb2d0a2ba25c9c33d05d12d7626d8e22959329dc1ca40c39816030c3a349d782060cf215ac7190e3a3aa200cc019079e0ad2330d63d0cc12756570874492a70fdc5ae943c856b0ad460e492f81264c5a15ac2b50032254c5e1892f13c250a45c98ac907aa1ef44ea8bc5026e091c33a92b310e621d442287e713ad254e4f0942912a52ee61228db30636268643a87c91b15254e4f082b500322e4c1ea8c3d12a62b943de964f187e2ef45dd861715ca593c6188bb90ab6210c4d08871168e10143648c41048e19d47104bbd985615641238fec9777181c8f9856b2c7d2ee65728c312c9e42d25c9c3d1003100a60148bd8972300a460847d180521f425c7c0291cd92e360148e088b2300a42c84b8b805243023b0c0290ec12e1e01490e8829b00a40a64b858052422a5c1c0291c2112260148488865700a41954b79805241825a6c029299d1ef601487bc928700a44a14661805219825a5c02921fd2d2601492c6968b) (q (ReplayFast.packedGroup 6 0xf5c1c289e9123a3a9a4f4c3850d3a35224d7c3d728a525362ad8559141d241e3a68bac870b0f741c244dd975e2fec6588a25032a241a1c2c3d707090ebe33a83ae870b137438e89af129a0ee41c2917d2aba05145a0438589ba26bc4a69453077227a4506836d070926be26e894d0772514c4d78fd116820d4c38e967d029e50124d7cc1928a5253626e894d28a513761eb84dc8ec7517464444dd9ad2325ca298ee30ec613744f28a6a89bb325c4d78d6928a63b8c3b184dd14d51d8e601876317c513765c08f2909ba55b4368814b1d1e2a846d8908b048a3d02771c3b913ca371a6b4d45313d2325e0a789ae93d333644f44b53848a2d4c83a4c0788e63b8a5a9cdb3192d26be1eb8373135e514c5a983b9168129ae1dc8fbf154127a61dc941d1b6227a43b1c76314d52d4e37686d11ad2098c747860d00a205c40c38bcb218a42a438249af8dda514c6038699135e159494d967d09f61c245a990ed236642a47cc49af8d321d244d74c079832532494d4b8187422dca5a0d41d154236c47df87639682301c5f58b8106961ca430b87631b653efe5d78fbf19993f1e13795b70466253a794c91d24412e86088854c96ef43145c1490796e633244838bae93d30ee44f449af8772006434c96291f8e26bc5a08c071e522faa4d7c9af144a2ddc5d08fbf9992236c6614ba197662cbc5d08f2988f63ca266cc6990e931b444aa870113fa43b408892330e91306668683b91832330a4f4ca25175e32c45b989e919912dde5da8b77197227a466c49af94a62aac52b89af13d22a5a747c6ed1f7d30665508ca7175e32c46668a25183231e26b4c6d10dda34347f9870522324c0c285805f1ad135de5d09459165d352674791729a632b0c4ba841d11e12b0e6a48d771a610e161a883851585069630681a529d50e161378384923b095448e8e189fb3232c3158fd8a02b00840544f67aaee1ba2324c47b0c91386636890150d9131965f98751198113962b284e525352d6e3a18b5b0e892a2629c89f6941b33ec7b3491b80a62b72398c56f213d0e161c2873091af2a24632809314191cc6b4288d712561cc448d4db59b6a3864003508b98f2115ca0e50758c6e4bdc30b8cd8a0e332c4523946c84ab40fc12a87449ecf419c7b3502b8d6a1adc31484dea04f06bc811c1fb231d4086306819ea02f1d1480ad20f0e8540461a590a693371cb43a7941d28da36c44cd8bf49b8f1cb43a7941d1b622f942c18dc717e9403e6ba80189ff3114422a89f89cd700bc237955e89b339ac26c80369fe71b442a386c92c421d0a3a4c6130e913f66735803726fe1ae2747c6db2c16358c3a24e039d1e302a31ec6d123e618f2686c6d10c7b18f43a149759a1a25d42578e0289cb13949164fc7a60e57d43804fc3aa024f8278acf151f8610747eb4fa38a161424b96810b1695315667d943e89cb1394ad58c5528093e660b881869f2348f483a9478987b342c7c88f0a8c93185c32492b10c651f3631484d98f9a1362551cc3d2c76330a492c92515463e6480b849f202124968118925202a12848074f9989561264810437b91e20dec69646b98d723ddc3594f93a05631127c8c49d1e193d5e9658cb09e375a2c4c244d989b21ae2444d18d11113986642845118e13496660845519152456044808f019603647c848bf917e24549a682951a4938f63998f1a9c5732449c14d338d360a1216ac2d51d421d0a1bfce871fb20dfc7c24d1f9a3e0a3c7c94d1f9a3e09dc6994e298c8223c270bc49d1ead359e5bc866a922f0f4448b430386064e3a13cc27919bd356e02f8e0099f3356c67c84bd096212dc6b34d75aa323e647fc8e3c8adb188c2b6489b9b96337c24e8db5000e35d40dc8e168adb226c2b680369afb045c8e3952c9aef12bc2518fc69aeb38a424e8e2a9adb188c9b54d5b99f2356c25984ab1aed356e6b684b9202d3516019846e99f3356c67c84ad095e35f267ccd75096a409a271c4e327f248d267bcd890e0909e632f82791b8133d67d18d2886f70dec321ccf51cc233e467b46419a5a09f47b18d451a92125c6a1463f8c7e19043218ff28c7f3e0431f8f8ca0df3ff47f284f11bf1406675386989f7f4e9c6b44fa39f02128c7c24f77861a0aea6b4c6b50d6e023c7354d5ba032405425d8d689a9701742374d3d9e86128c7a34d3b9e3e375c1658f64917f22fc13e827f1a7922fe69d8fa3117e3efa69dc2831a7534d66ad8d3504fa0a0c6a54d359a6a0a547bb4e0b9f6a3ecc24e8d409a5b382c696506b8e9a332a7cecf631f393806a63846e9bf71cec2ef4ddf9bbe37ec3508e00a0c31d4c00c4f1d852a0a3c1418f1c9f3b34b413b8d199a36347c24b8d189a5b34b46994f9385063c9a7b9d3571c4134b669684971a5d34ee8d08d4f0d4234ea7b1c2831c17382c25784a31f25382e7058f9c9d2f00f401d8006922b3d8c48a8f729a63350c24b8d449a4b34946984d6581e6083a3a9cd650ea53986257849d1d2d38f67cc8e6099df38f483048f199de23c49e58d58a0c3357c7fe84a31fe1417695c93070e8520f643b883c90831154420936691e323c424b8d52a0b71bbc3a14ea388aa51cca18490188a211ec4804c5986aa45f453b4583979e115c5ed44f5a51e31621dcc3b91c71110e3888582877350643a7905d20b613d4751905320c22fcc221872d0c32) (ReplayFast.packedGroup 6 0x173c573424f87b2093a26ec72d0d31093e396823309e6093c9f884dd079e3b64123874d153e2eb41a294a71b0a41ac36d8cc689bb0f3c679901f26c617fc9f886bd0e5a08cc26e82470e2221ec3898715068a2e545d58763273a2e8a43dd4a71b0a33123b1c921183d1c4652a825d1535137658b8a3d048a2a34168c2a71589093e279824f05a21cb412384dd07ca0fdc3a68eab16e231dc5d68a9f14fe363488e85c70892115c0ca9455255632ba26ec2470e9a2dc4b0e834320d636147238cc685a31cb41198ed8849f13cc1e782d1048e2cac9a58d8506c61f8c3ee87e710e21f643f688a70c6618e430a870b0e22112439b85c709ba21ec9b6824f0c0e4aac3228762849f4db42ff90d307ca17946568bab16de093c510487b913e31cc50f894f01260a849fd44dd9656295443d86d10b590b46396823309e60f3c51e8245158a2bc44db8ab90126137458a936d179e181c3228b17054e0b425e7c9b7158a17945849027162e09540ca82a71d6513766d9886b0fd221dc26e489f96de3094662487b9496587454e463d84923092279c63d185a0f3c396823319e62c4c54c88e718e228745d384f32a1918f61e78c2d0e5a08cc31e8a9911ce31c450e8d7709e713cc44f463d8e5a08cc368887b1532239c6388a1d01262f3c31e8644979f2db47e38bcf1979227e04991a88b97172c2ac889e9aef239c5898bcd16d935d677788749ad34cf472d4d4988a60062697cd17093a3d0a68dc2f329c13366b40937e992f091432f4c7f95ba37fa63ec3af18712f9e5f38736988703c48054c41a8ae31022c8c5630bb2164261cc72d29d9308e81286b2970339945c08d1a98331c6493445c1a1a253e4aaa95810b81300e303936297d728f47838ac497af1d3454f4bcf84c2373a573c1371cce510c39b4abf87ee2162555cfaf0fc529fe3928a6b9e7229e2523c3a9075e59aa4f4c3f70d9126be3a691df0b9a310a4cdc74d16e20e7c58c4951a34a493c174494d8e9e40ba4a1cb030b9a2b922dcc1fd01cd160e0c8818d03e605c2241d16f07d50ebe3968232852307b4894424f832a42b2119c3d1028a26bc127823307ba120c133834d29864db4b1e816b20a60a4457391950ca612542d4951a85231b4c1eb92950b7229ac5a04233828a093c4d7963d02d6120c8298e09069a384c7cd933126e23674119856b129e4e0414882ef8a9230e2148c14507ae26bc1279053090658f47cd9545069a05ac6ce929507ba4cc4119894f0ad64e0409885571f2a0a44b1c8db1075e29fca0e946d196225444f4867515550a461778db114fe5074a368cb1211625449e084cb05223f82177ca4913361d3c2c1424f87ba26bc4a686d3028a38241a68e13128633445238fd11df2006451c848d0bbe2afc127801d029601440738191021e0bba573c3d71295250e4d7894d0da605141eb834d252a16e40a78141148e3f446b88abf128629ae06595431cd654e2523c145069a26bc4a683d71c264db47048bb2929b0f7433d8ae7028a0d34668894d14d6155c1eb8a471df239d4a0e946d1b6220ac00c494d97ae05141eb89af148e2b9c376834d1c122f3c4a6837100a242a40c84bd7948e2b9c77c85de95cf05141a689af148e3f44a3c8e091c262b9c5f5937118321a645eb4beb828a0d344d78a47252a2b9c7e89479072a05d463e4bcf8da23f6413186b30bda1c7a573c145252a053c2ef4a47935e05141eb834d18061bb46688a470aea33645354a4797d626bc6018145069a38249808e1307ae053c2c78719129e2ecc2ca8743246a017ca4e824f005a039c52390d911ee308a523c59500be093c01686bd08920644854916115ce3dc4384866d148e36c48388a7e948f2924a36874f179e291c5f64beb935e300c0a2834d1c124c8c1ca8cd10dda384c1eb817d17661d0c368972b14d615d434c8beb24ba313a601c145135e38241a68e1307ae4a54601839502ee05d45d9923528f231f660c8699201d30660a2834d252a053c6844c0f9aea1be41774943971a250a5ebd00f02162f5a601d295029e0f5c6018a870e8a53bc603c6bb2199300e1a68e9d1b3a1aeca904beb82fa161c8304be39bde26124a5c6d312963a6a5b3c6fb16cd2e4e04680890196035c5c94bd7924a00625dac40d189129fe53f8c7d18fe2f5c46d8b9697672ec4309833501b22d0a5d8c0cf1c491ade954939f0d6d2e962ec9298973740e4a2285be970339947ef8d2e828b0f440a24b678df2044c5704b538da2212a5a0c141029600da546cc0f1c4129ae115923e941f10d49778cfc93ff1b8c37080e6828b0f7c0a249e9980e2d4a19fc057067d13767bc94231f3d0ebe5cb8bb317362e945d883af176905160a283d709ba181c3a38c0b03f64aba26ec9af09ba27a41dc936d0bfe0514869905307ca50744ff8b731eae2eba26ec9e9077213724ffc3b9144927a64d78e190d9227a41858ea693d326bc70c86c9060a253634c895480c31ca4130867500c236ca332d32710b113961fe9572828b0f740a24385929a27fc2ae8a00828b0f5c0a2838528a64db486986d3123a358c753941d0cca19b41dc8db11cea006422a946d26ca1864415886b0e2a15643f68d7716ce2a348198bea828b0f5c4f489af070a434cb42936d0406103c07286131df2053c2728fb7028a0dca506c683048a0c7c2648bae93d3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bb6341868915da0e9c5e44a65848e091451d45a78e4e11ec2d34a5f94ca11ec52f4b2b87b61cf41eb824d266e1cec3368b2b079e2cb49f883fb26c616b41ab86bd085a183434b921b0db6195c0818c2f29ee0e5c0d5967d02ee197c2638f7314412cb639e83d7079e093499b873b1bb24fc41fd93630b5a0d5c216860d0d2e486c32b8103021230bc1cb81ab02ee09e2595c5ad0e7a1cec34b817b084e0e5c58ec65727e12b6632985809467318c1cb437994660de2557cef1050634121bccf1d06f2344a519c28904ee0a3c69349b9832a44b21c9d5a9252249640fe8d4d072521ee61a887a92cb1d44569495590da51f2324c6730c91227e22a887c85530924154466f8ab21724415441982ce51546648617113e19bc58d8aa1144a10645d7489f964a32a47ba8aaf146630a45db487d88f61c9c8478f2d108617fc43e889f0e85252602b825891ab092475147d5a0e6448c28447359ea23d4c2518d1888af2c7422b8bce8b8317ec309456f9f26333a0b3c16701ae170446a894907f615bc610901f11d915be2b7816707ae1f5439a494987b6170246ac5c102ce381446a85d9090523560b380d901aa21ee30993628e6b0f3c47088fb124223544b2895512bd17066f7816798fa0f5c0b345ad87f6307c80f8e0918420d5a0b3c73502cd120e0b593f107f617020b3c9490ade09343438c7d02ce4fc41fd8c3518064344a7c960929de1b9c36d821b182a120c216416798fa15bc0b3835787f630d49b190670c260d5c2d641679292059c63e856f079e2b621abd3f1186a4d8c43d901f164e184c5d88357243626e41fc487b986a4d8c709861285370d5c866887a82cf2cac4a48b2d0ade0934343829b18fa4fc41fd8c3526c62c9c67990670c262ec437e83eb02ce2bacaaa8c56965b31f460f8b2b87523b6256cc74d0e5a307c76c945523be3aac54f8bad12ab0924614494987b631f224ac4c719d10a6e24a932905360d5c13390ca892b158c2ec90bb02d61a1c24a91cc913f1af47ad46df8dbe1ad22b7c3af113d05be2b7816e928729dc1c8839304ce30aa48ed1a52206042c285489f87b230e244acd97187d223e2068d2090bb53bc99687048fe7223c1ca47d5875222523b4c6d126761b243a182031a411d262068de28e4b10149fa45eb811a4b722e5c5cb07c205122e5c5cb09e60ee4396814507aa1b444f287250e92255473685ea8e4b247480c45eba5ae1b222e7c05308dd172e27994e48b5b37b421644f387b60512168c60b1b0d093e01a944c834709341274145982e59b439681450ed2068c16894e487470a84b1241a389e60f4c1d182d10772068c36884f3036217ac5b282d10e9e2dfc59c89db17da2fd45f286170aba4b548524561814a11ba279c2d1128e0b441dc83a3034613cc1f185612c1617ac86982651ad9158639694510e9e092459c8c2517e913ce16880190e5a5144a4084f32839068e368863126321c640d186c885a31da4396814507b20f3c2d68725079e173c15185ad0b9618641d18ab905a23b6451e89b7158a36a43ea8b09165a06543f887f30ac21af42ae87330cc22c0a3eac2d10aca1f5445087370b8e48ec4a147d58fde22045f5894924fd0b461688a3c8b970f3c1ec85ad0b961c96392961d14951c9659594a68b9716b4151861907462ae43928ed9147a2be456282a71b52172c58186610e661af431ec8e7151916b61ec87d5113e41ac1e78bd704921d345b8885d175a2b645e6863d0fba188c36d87ed0b59227e76c87d587460f3c1518ba517ce2a746c982490faa228444f87370da64db471e8c4097cf1d8c1d147d584921f525d2c3a30ec62c5a596c9b715722b148088b0887471cb411983a285530aa471043a38e9e0e8a36ac44917490e8e36a83a30daa0ee4343823b0e5a2cb41268b3928a60d0c3688d8518f62fd4128936d2c022d4c011959a965b1b54a274ad9868a2cb2542c4a700311da634280188dab1a1c1ec824c8d0f1a1c36a8a488e6306c41f146878e5a08cc34386d518711a1e61d872d04661a1c0a886d50e5a31dc1aa84050ed21d3ca3487450a6a32b41cc945128a652048698a850c262b6439881ad278d2a162b28c4d0c0e0f4cace8a610326024c6c98249114252bc5f387af0b8e2a140e24cad8d0e101436a86c929c91da663b8687080a054436a872d0e9e51a42ff94e521a61b24a0e946d1b8e1da43038bec98ef1d3c34381510daa1cb45bf9451048e35246c646878d0e30ee36a946e8d0f1d3c61d868718ee091c5ca87e310e2352431c4c778daa1cb4119945096a73a9cadb8b5298771b5459c4a479b92299236ac6d5049e0f5c1d48b128dab093c1eb83a91db21b5480f8a46982f1cb40a246d587b2093c3968233148e0ea49f886bd0d1e239c60b8b15147a2bc44db886b0e42185c049887721ae1b52610d4f921a209b2523ca47049d305e47392b307522c524cdc4531b1918f639a874d16e22a7c31e8cc690bb1d345d6885d133626725e7c4531841018630b8060975719d47cf4ba3a0d6333211ac2351c892e561ce903a81b70d3c06d4b6f8e32401a223c52f088d159e2b38e5094ff4d1c1194a1f9c3a39d2453c0cb187512262ec848890f70fec1c847639196305a132c3c71d01068e13281a28e2b05fc69b40db8116036a388c21b0859173e3928ab8849f1a3c1ed824e89e7) (ReplayFast.packedGroup 6 0x310e7fe92fb1fee310c6fc4c638be2566262ec0ed0415315e01d80eb12d63116a5f8096986f149c61b412f8e321c6c0974b1f8b0e11ba462c085242d0ddea87837711892a9e0dc8df88f8f1f1c58f824714811f1e58f8aa68cef19dc18f82610f8e29e2443c2a7110e44ba61fc31b165930ee18f8b2c909758b4adb884a965b090c8d349ad8946252a144c28918020c7c531494b9d2e01e248dcddb14490d761ae83cc908346c48d987048b8301a4043851722150d46119873b06e61c6c38e82330e7a0f441eb8a5107ba252c19b83df14220d443a2866b0e8609a41e485312c3216bc2e043518dca1b6c119873d030a46941b9835106a61c7433683dd07ae252c1ef83d125d24d1c2ed817d135a59f4420891b0a1521068d28373003213840119057019e49444204a519b122eca508c3791a7d26b6813873d003219b42ed9677108321044d68cc1192e288a420cc65108228441228751165926b65288a69135a0e846d1494b8d22252a615c4f3077130a6044808f0a0d30966ab8d5d0bc63402610c5b520f1305e2b1858d08924a5c6618c450d1204c48298b1b048e18e443a87e7172a0da40588b728c9b19d430b864c97ff16d41154beb81a2033c2074be78caa4c1a5eec0ef270922c628784eb11612f5ea0983d1255a0f5c8764bd1821603fc2824bcf8f2a203c2d0851d1e56393a5e4c1f503ee1d1a19ec0e106792f0696b8305067b033c19e4bb78db6212a5d9c7451ac61d0a5d2c0e522c9242e37e890a97274dfca354b7ba7de33da5b3cbb12a052d9600f8d4495db0344067840f29652baeb9694b518152b26068921495874154ad38744955f337c46c84a31b9528366f98ce5093a37c24bac06300d23552210cea11215107e6978f4086b30d6484f42798a6a464a0b3cf810a3a3e22058c0b102ce25ba058c0b104f24cdc11940b184f202c4506882904650a2618d90be816309e41ef8279046609e4557834d02ce4d1c506873b0e7a0f747098e0900324174561814b10fa060c0bb81811a123a7460c8395266254844a78035051202c4a4d8b67159210844ba948f083e39847804ac993ba298c5e88bdd17fe024c2288dde851321746908aeb05112b0e506827907ba417400c8e09069a384c39e83d102ce4d1c1b987f319a24c8c0be817b24b228e4561949911362872561c85d1a4244647144a0d941a2abe1eb8278953b3d9c3a14a8b9b6a372c24b88d991b23abc46c8dbb1c35216e173850884f3059c13c885a941b059c632427987b209e24a0cc35183505be1ac816e927b4ae4ad98491088217d213cc93d128209e41d48b188b5b136cb3e427984f216b4a7649659a42141a4a0c74d127b09e40b38cc2925b1c8c3908ca0919f017c01b427984f2059c42dcb13074e2fca13cc1670e761cf44678829049a216c1ed93f107f61b9c32b821b185e0e5c21682e102ee05f4081827914390a56028817d15910a265618289052a346213bc65f04ee3702147caaf04ee0a3c68348cf8b5a4d3a318c63104d92176690850a8c631aecaf4435782f60e5a0b3c6310466059a113c22710b9059e0b38631130a0d5a45ec4691ea90d5e1ab868900310d5e1ab863129d91a567d682a710d62a342b7c7ed0d7a39248f044199c120f8c1aa84050e4a51a436490d31dda09b41c9d25721990d5e1ab83d90b590d5e318945307b218c40b38b1b0c62514c1ed824727e21af41e7863102ce2a841ab8ba307262a321abc63106ae0f3c1fd93f12c1a1b8c610841886af18c40b38b1b0c62514c1e7835702ce18c4123824d1542095434e8f2f17460e4e50682a7176d0d5e1ed81670c62583434a8247049a0fec99483570aca0e4c2b7854b1eb918c6318802d003a035c45e834d119e20a439e826d072a05dc468c92d06e5233e45e934707be18c400e802f08de032c06c855307ae4cdc246905701ae0cf406a821d003234c449e48bd8c62035c06a80cb011200ac00e802d011626449a3894112ca20a482b826d06f2550c1f08153043a09e446788bd153a23424b2c9410c6226445c9934711ce2e924a0c6311322035c065801d005a1cec82b8941105209b41bc86fb27e125061ec8631003a032c39d869720ae26444a08b1d06f11a8e36d86a28c6b091475146318c620f7431a487d90521fcc0bb873c8fe70d343f98e9c8c6b18c49a3896510521cf499b85c707b22a2c31a8ae5074e2f0231ac4550c6a2c0c43e8b148c6b11541d38bf517ca18d4a239430953b0f4c22a873d0b8e4cdc12383a7153a2dec1a290c707c2276a54ec73b0cda3a8a4b2d337268e2d9454e8aed048e25925b2c3d90c612cae1238ea2953b2fe41d38b1895172be41d38bda8c632f2400c93370e7619b49a38b2b0c6220a44208a11048a2d9475194609423322c3a88bda908329843a88a9e8c631cf41e885c7069a384c00c93370e7619b49a383df0d2e38244208b6515162a747518ca1173e284430b88db125e328c3188c68953b280c5cc8c870c2e236c4978c890c623172545ca811516227c54d48418e761a5c39e83d10b8e00643369347069a08ec94a813102ee0e5460c903d129e09145408841153918c636887430c622eca5e4cb2b11ce4d1c5d293371052006439d866d0e7a171c5b283a7162a2c0c44f8af8974b4cdc576caed16ca0e9c5728b7196063a8c57c4b6597822f6c596cea317c9)) (q (ReplayFast.packedGroup 6 0x19446782f105e60bb47be8f8d1eca49041e38324919f00a47c28513010203a43b2886309d213b42f090511f050c961768f650db646fa18ec11100523e1406983250cc62f9c32a85970b5e267c9548f8901fe041c5e18dd71df60c743ba885f90be404a192cf8d064a1d0a250c1bd21d655fa192c0291f0a145408880e923d658647bf8f83095e021c2758d29030a042407f817d1df63dac6eb8e79063a0bcc03281df222104460148f8501d233d47c0810901fe041c0348511092e12847b58dd71df63dfc7c58081064a1ddc0888f8d05e6233a088c1091ed601a40148f850a22041c77d80ff1bae020419287751f563df40888cac919f1e04374c1df08db05f473c411181fe375c02980291f0a041c77d832508da1df441d851101d2078c2a086eb022111b60148f8509d213b47c1843908d90c96029831d09da3e0c21c88ce863b397c0c18e3a8223014c07f8dd70102041c77d81091ed600a47c2851100d204447c18439030605f471d8e79022e233c3bc87750f323eac727831c822300a47c2851100d203fc6eb80291f0a13b40838efb02123dac07481111e3e01147e582cd0ef61df484087b91076419418c820e8223060c0be869d1c7639e42ee81bd0086397c08b8a390ef2093c3c7922e805303a40888105021e042c7b58dd71df634a4040803b00c600a47c686e9051601e478f8325198a457c69a86f917ba3e049a88ca91d5a1ddc7b28c9705da3e0c28b878097bb00a47c681111ed6042c69481051bae1ba48af86f9007603a403c8cc51a6a2f9c32a85db0d351ba60148f8d021634a40878efb020a375c0888f6b01d2034c068876b0eda1dbc401877700320c946628f87194638ec66f8f8917ba34147bf84b51f161be432a8f2325521ba42178f830d3e13bc28c84ce9a0b162c21b8d4a97bb34a4031803b01024d440b3858b00ba3eac5ee8f7d1eca341478f8fcb233a13a40da81b9211a341e9888ebc9a0b11a427493a7058a026266fcd290076337c7c09351095201747c586f90a9613a47e580991e3e34061628cf985924e9c7b24cdf998a3e1c8f585af1efe2f9c25a8f8a998b12cc25e84a71efe3e2c3318f808f7f06d40dc8ebd023e1efa656c7411f11328e3b887b9037a082a192c1e303c20c767c4822d8e823df202dc1771cf100a60858d29020a375c01d80e900520c749a88079063a3e0428f805b1f1204447b582f3021634a403181051bae02040878efb01d21dac116881f03ba3af218ec3251f0e016c7c480291efe04447b582f3020a375c06980cf0b5e4aec24694b520e618ec21785e11f06146c27784cd104a209c432877d0d960c7c933405b82223dac179810b1a52018c0828dd70102043c77d80e90a42078c3c0881f0eee1ecc02d8e3b037a49b418d820880b7043c77d81e3020a375c040810b1a5214840888f6b05e60c947c380291efe018c9c9876f05323e2c65193511422032c02d81771cf233142cb85ab063a08ac08a8037087e32b491e4cc5a08657d4839844120ee32b67c1836f24ca0b1486d4ca3a2ce34a2192c0291efe04447b582f3021634a403181051bae00ec040810f1df603a4259965f0ed60c947c4852103c6207a192c0e90222042c0828dd7021e3bec0148f7f1a5200ec259965f14221db43bb8f6b045a3af40dc901b012a1e347b282c5209238ea116c76d0eee1dac0148f7f02223dac179810b1a52018c0828dd7007602040878efb01d208b47d5881f1efa077c73c8125064a13bc7c185f112e206cc0da901b17370f2c7b243258132025c16481b526223d92116c111021604146eb810f1df628443b687770196147c28d8f811f0610fc9be96c30be213a472f8bb1255238ec2da91730ca253cc5c5402982223dac179810b1a52018c0828dd7007602040878efb01d20c947c0851f17363e1c253965f0ed6203c7d5881f1efa078c0ee81df1f123af473c8a110216043c0c88125019600a42cb85b708fa10bc5c54029824a032c7e68b49221a08b411580290bde1aea5cdc3251f02147c0888f6b05e6042c6948063020a375c040810f1df603a45cd8ca30f021ddc5088ca980be00ec4678cd1058a026493684e91c76162c2344ca3821e3bec088810b019e078c0f081dd03be3e247be8ebd1cf252d495e85ef23ee101492c83df07c245a45084b9b821e3bec5cd81e303be3e245ffc5b11cf12e6e1928f810a3e04447b582f30d7a042c6948063020a375c04080e90f021ddc0858d29020a375c0878efb02223dac065915f1422017c46780331ace176c34c48cf88da381c2748e5f1c750c960888f6b05e6042c0828dd70102043c77d80cb086e3f9c2cb832523d616cc2d58f891cf2148418e8a11022a08ac46743259fce165c21b81111ed60bcc08581051bae02040878efb1736491c73c8bff0a363e0c27d904518c6178475e8325238238ea5ffc597086e032c18e8a11022a2ffc4674b9b821634a40878efb0b2e04447b582f300c604146eb808101d2033c7c4852103c61d5c43181b5037217845cd8ebc933f34a47c28cf5095e41347bf44c9863e091434184c88e631cc4303899e932b10144ca4a0f810e283a650c5fb171b08e45c645ad8aca16b2555c31f14f2090c55546618cc21b443994443908a110a425c73b10961a5a64bc4fb0a9531f607987569113222467c4c778ede459a634c4550031) (q (ReplayFast.packedGroup 6 0x3dac6898f7c9a4f10e402993da9303016c71d81dd2b723e1420d80f313021e347c48f7f248e41147c085e1094e462a68ac5e12089106e102805b0835344e07c918281bb045c06e4d0791524dd48e24d059cf2337e08b8e4e995b178c9ca446d8b3216842368f8698af13a4276846b00b2375a618c05b1c7608040fb81fd1cf23bec75e81b71b1d2f5e0c28d28950b521434348b1ac86453c45840418082597a4f3d24d1a51222eb0c8f8890bf436469444ad89d213fc256853c807703ac8b3803b0ee23e243dc8d1487d33d9480d8f6a87633e1469484b919ea16cc7c3438383ca1e543d0881f21f24b6417583e906ea0eb42078f7c864b3e341798f6a839f459c0759138837f1ecc18b820e82ff0bac07341739a52459c62782852232375a0afc53501cd053e407879508fa00540ad403b81f600ec8b3876d0ee21ddc3dc809725ce43ec27483248007078c07d8835106e000c3b787b922ce57ac6b28dd7062e3c7c88c8f6a828749bc87240db82be0a1202dc14f030634a406d805b1efe006425a8a8526a205cc7c58f850d22176cafa4121805213a4277944b15922d2c7c140db803205fc0a7814303023bec0bb8e79030634a407985df0b2e016c7bf8029096a2a149a88f8b1f0a14942d786f90dfe474c0888f891f1a3dac090852105e6339c75e81cf037e052c06d41bfa78a28420bfc14f03060ec40b9c14f00b63dfc0148a8526a2412c7c2414f80b63dfc7c38c311a5212cc00c405b829e050c02d8fdb1f0d053e0a78f8102fe06fc27d8f83086a14046eb84e90286060c694817300ba352c1c18f89221a0db40a981b5039e315c75e43838286352c0bf81bf0a7600a40c1817300ba417c485910d06da054c1f081d3849a28420dfc183029e063e67a801882ff050c234405b829e3e04014859702fe060c694805b030205dc77d8e791b223e142a5963d0a99016e0bf8597029e3e040a18d2900b63e142ed818f03023bea0c7cd290a02375c27d8f83194612a47c58517086a063c242863b0d31063e69480eb007613a402e88110eee222c04b82c5036a06e47008ebd17ae284202dc17f0b2e053c7c0818f1df6364402d418f830205fe2cb814f1f023e1c0bf8d29094e063c27481bf1f0a144407b81d3221220d429e41d3829e3e040a1847d085e352a0dfc50109f6375c0a38f82831f053c7c084a7028600a4ab684391f06051c7d08dd7102a074c74681cd0f723bec0da8ebd130207747c495b92a063e120bfc05d0052415a0b9c14316c9053e02e9125028704c42bb81431f0a05fc7c383831f0205cc73c885f186234a407b8cad086e053c0a4818f15ca279c1028cdf0ba2213442987950ee243948b395eb213a06fa66fc5970b3612342988f88995b30c469481431f0a05fc7c383831f02217c2bb8f7f01ff590c3b9883b0ee2214c2e888b10b2e03fa618c029243d217e01484ab09723dfc694805d20ad05ce0bf8f8702863e140b984b902ea34a20b9c17f07063e04618814902ea217c694817320e530c692392ab2105217e7c18f89251a30c4a22959082e705fc7c381431f0a12e41c18f810aee165c2dd8f890ba205cc426885f1df50e0e0bf8f8702863e1424f801882ff0e0c27485d902fd0e0e0a18f850b163dfc54285770bb2060c69480412c861db4403838308b63e0421980fe950b12bc0c18d2882ff162c7bf81431f0a15dc5428f81030641cc6948f83095e0104b2184eb086605fa542c58b1efe050c7c285770052125c21881490306205c6948dd70082590c278817fa7621db20a1c029028605fc7bf91d3150a060c654d35100312a167c0899f1f0d29c6014954c912359742e9417f828600a48e98f810b163e1c02e944b1592540c5a58f891f0616649908dd7028e415c6944143805222440a18f810a4a05fc02e85891fce154c0d891cd20ae159e14281c78dfe28420bfc58d0e3a158cb7041439122159c7c381431efe16342b18a70828722447c3814302ea2a146944147894e328a0a1c4fb1f06145c28081471bae05fc03488911f0e13a473c859d1df639e40ef80ed0052050c0a4818f2372493c78f8f6b008a3f2c16687790eea42043cc8fab05da43947be8d071ec905fe4488f87038e140427d8dd71f0605fc0b98d291cf2129c2ce8ca3a2fe459a0e3cf871efe1634955856320d2071c0b98f891d7a39e42cd939b11512246274858b1efe060c69485770052053c0c085d91df6224425a93511f16149482185530dfe2f761278a1094e3410c7c0899f89320062448c0f3008201e43b5876d0f2a201c1c1845b1f0210bc00a8525091a165c2d988911cf10b7669480f7084e10ac7be90f51eca0b7450848cf860e14bc8cb4867a57e28423dfc0f125f2025a2d5c17b1cf114562788d94896f219c3dd820a895b143c7c143259d7a57847c141118b5629c2014c0290031000e031883510621dbc01f800300f103fe8398f8280530c940148f8502223e1c25c8d2902123dac24f8f81096e3e2c2558f7f0cc63e34179851501a610dc2468597020e3bec07f8dd701021bcc07480cf248e39e403281df0eca12843ab84ed1c761efc7c1432580523e140888f8709563dfc24f8f81096e0c767c586630e8504460148f8501a6044418e8f8b097612b46948f7f021203fc083843723fe47ac7b58dd71df6123c2cb85b30b563e2437a81e31cf2) (ReplayFast.packedGroup 6 0x9ec680889c84f734a402f808b1f0a33d425c83b1086e4afc7c38491257a161c5c2403b935a016c71d818f022e39e428a827b063a0b1401d8cf5076210dc648848c807726b418e82c51a5214544f3805f00b638ec0c781191d7a022c08b8e790016045413d8f8501e2010c01481cf22ce13a4276876f1f0610e456e8c6304523e247b2851300763bec4678fed1f1a3df40f788c493cf26b413d8a1113ce0c76694805b1c76063c08b8e7902323af428a827b113a33d41d88437091a32445d283e115fd063e28a827b1f0a016c71d8043031e3e1c18e84390c4226b469481cf22ce2274274876d21c604ec2bb920313cf0b1404880291422538c69d49ad9aae1452484c43927b241423dfc1791df5188624f81431f010c760c7851500b638ec0218f851f0e3e0c276831d1aae34a218ec4b9039d063e28a8f8500b638ec02186211a52063c7c184ed039e33d425d91eb0639063e3108515002241cc0c746218b8e14542248f8501e2016c71d8053030a3bec0be8e790f7e3e043108f830872077c02188b7164213a49e846218a2201940788043010213b421a80970cb61de43ba878f0f321d6c40181392afe0d1c267859f0b4618849a047bf830a3bec0be8e7903be3e1402d8e3b1af641cc7c184ed116d14567c280f11efe489c8ee8d290ef61ee400c84ab1f0e06140be8efb1b1e39e21c0d1dd0ef21e3c078857b238a005428a427b9f0a03c402d8e3b008624247c383811efe12ac2bd91dd0a2a1de400a827a870324247c386eb1f0a016c71d804300520e047c184ed0a1e1efc25c89e687030e0421b89091f0e1bac7c2805b1c76010c0a189ad1f12144c3df94ff09d234a4828805327b126b61c0890900b626b46a4818a935b0e040a184370052279c2a1c08f00b638ec0219167039e13a48288c630bc20fa475e438192123e1c3758f8501e2016c71d804301223e0424f85110f7e13a42768f83011e10e46b38efb0a86318c81295dd1d7a163c2f083811a520fa44d6438188720e022a1cf851f0214447c3849f0dd63e24a7f85431a5220c45e78d6d82f239e26b3c51100b638ec021849f0f7e13b47c184e901e2460441b87b9041643ec0f18ebd18c63e22484c6eb1f0a03c402d8e3b008624246b385971af63e046b68f7f030a004477d817d1f0639e4276957f24de025a6b6c5111ad935ee078805b1c76010c2d785b31f1239e423e81170f2e1ddc87191dd012e04ec7bf84e90aee014c8e84d678dd63e14078805b1c76010c6b38f8120e63e0c276850f012e1df441d85409aef061477d4d678dd63e1402d8e3b008614446b38f7f1adb13c424b87be9acf24246abc029249924263758f8500b638ec0218d29244e3dfc4849167039e1dac3b984e909da1e8441d8f83011e00448398f811aae3e2419395dd1d7a178444683e91df5355e4578bcf0b563bea484cf851a52489c7bf80f119ea12ec0a191eb1f163e0c7c492e70ef21e6423e94df0d22170e21b919b0bbd11f602d8e3b0b2e16ccb378e78802310e42cb805b1c7600440a196190b663e2473c81ed2a5a1e5c83d87770ee2459c6948053030a3bec2ec89091cbd00460088f8508d713ec538401188d634a42ec801088d7355c01d846b1df500ee02d8e3b037a00ea235c59708723e046ab80f100b638ec02180790ee620ec288876b101e11f400a85ab22e241ec288808f00b638ec0148d9121ca59147278efb1d7a3df47c4832b18c6224c18284e91f1a46147b54011a546375c0788d5708723e04288859700b638ec029846b09d2359c7c3801102f23bec72f91351f4d00462cb8f81011e016c0148e790b8635ec0c5852d06560bac0088ce703d63af47be900d14ea058435a4d6780b638ec0c2817d1df639e472f81df029e1dd26abc4390a6e165c7c0805b1c76127c67a8f8700a643c40c285d908d6375c77d817d09d2397c73c87790f3255fa0a1c0290286355c4f3414380523e246b3924d0285359e21c852b20e600a46b390510bc235b42a68f849adb165c02d8e3b0a6e144c6b682911cf135b602d85b307624a5c1c04d67a0e6165c295802909d213ec27f8f851bae03c42898d651cf249341d84d658102016c71d8029022e07b4870952d05d61e5c3e887771cbe3bea0a1cd291aae41cc2cb805b1c7600f475e8d6509d213ec27f8f850762375c0788e790376050c04b4d65a0a244dc2344d57805258647c384b91f0a13eca814d498b7641ca1f4c05b1c7606ec08c876b0eda1e843bb83e90331351602d8e3b1d7a06ec6948f7f244e3e14291908487d3016c71d81bb005207a40f38f891efa14b453a8a6d07d134fea2283d5036534de02d8e3b1cf2077c69b84e9116d34de73c8c5d0b8b00a48e995030b8931760ef805b1c7606f4abf87990f6e3172698c05b1c7613f46978dd70ef21dec3bb808101da1e643dc90fb1d7a34c40be968f1cf2165cabf4d3180b638ec69881fd0be252d42cb85b11a6b55fc73c4d319f0201a402d8e3b00523e240b381e308da1e04a9682eb1cf207e45a5498180b638ec0db81191f0e26048e28d291a4e3dfa697c05b1c7613a427e8e5f1bad03360148b4b0a46016c71d87a5235a03347b58a73060a366a066c05b1c7604640ee87a5033217840148b4b06263e346898f7d061603347c0843f210e4b3c3119236819b077404180690a3e0332189c3070626)))) (q (q (ReplayFast.packedGroup 6 0x5c75e8119005202d405481b5019a075477d40b580b638ec7c3857b009612ac02680571a523c7cb21876d100e438c231824727d502be296805b1c76005c75e811901ba375c7c38029016a3dfc0d080af015a42840da80231a5247143c684df0f1602dc2f091e68343016c71d80b51efe012c29680171d7a046404180dd1bae3e1c01482c50342008c026805709be4bc46948f1f0bc21a7c03184b323163bec19582eb05663d9411182ab0f9e1dbc3ad964308623e1444e8f80834303746eb8029263d033602d8e3b1f0e005c75e8119238a1e3c0ee89871f0a0334100841a816b03746eb802926560f84746401781ba375c01480b51f1217c40fe8017036a501c0d7812d803e02ee1e980a8802f04b47c28f8701ba375c05a8f890a5a17c49cc8f7f0956016c71d857b009607f4014808f01ce02ec73c8117238a1e2c3c987cb101e20349d68f8120a25b0c274845b002e06848ad81c908063bea0d0c69f05d60eb415c82af1ec902ee06e8dd7016a3e240e88970816b04b47c280dd1bae3e1c263805b1c76067c05a81a103923bec0f180bb01f6082c3db87bb0f3220ecac28e7903f204940e18f7f09fe18844578515011e00a4073831309c1070e07d81e304161eec41d87b70f1e1ecc04784c700b638ec01484ab238a22bc005800d0a2a05fc01f41a1816a03746eb84c7025a3e140cf8f8700b638ec92f84ff1efe16542bd8a02816b03746eb84c7025a3e140cf804d1f0e144c047805b1c7600a40da925f09d213fc7bf804b0af612ac05a853d106a44243cc880910a222a4ac2845b08c617547c08e79085e0514295925914ee179a05ac12d1f0a3e1c06e8dd7036a131c0cf925f09fe3dfc255805b1c76012c274910f0a26064c05a80b301f603f477d8f6b02f20b6488c8e791eca3c7c2cd8223052215540e1419f9a5203dc07f412d81ba375c263802909fa04b47c4819f036a497c69480ff01ea03cc7b58efb085650420cfc32d0be600a406e8dd7025a3e2427e8f870342067c0f8925f22c63bec69489bd1efd068601480dd1bae13f45a581a101564f7c00f83d303550686196802901ba375c0968f8909fa148c7c3808f098e07240d08efb03c602ec27083131a5203cc07f43138d3e0bac02690a1006e0b14159821f18f63d9415594e7062502ee02d8e3b085e10e421f8f7f1f0215ec24c859901750cb601480dd1bae04b47c484fd0a463e1c02d8e3b2732414426f8f7f1f0210bc0a1c57b09323372096c4fd011e17c40fe8c63065a00cc011862921aa02b44ff928681bb3e1c02d8e3b01ba3bec0de86f100763e24291812d1d7a17c48228f7f0af6050c73c81170cb613a49608326828717c469f412d81ba3bec3788f8900b638ec0de803b1f0e04640ee841b040203343c791c513023dfc3da90450f4636fa066c7b7019903767c3808f00b638ec06e8d2901d604b47c084a722ce050c75e81bb0f1a0fa401d8d151efd050e06e8d291f0e04b47c084a722ce1dc442984c7136a3e2402d8e3b0be2050c82290691efe165c2bd85d08287131c06e89b51f1217c409681f70a5a00ec0da903912e241fa096c4c701ba26d47c48d291f0e016c0968ebd0be2420c0c6412d887e03ac02d8e3b03761e342a181431efd03767c3805b1c7600a406e843f1aae3dfc2bd836b2086411c46781790b2e39e40968ebd1c864724872412da10e188c04781f115c604b436f82b92a950dae06e805b1c7600ec0da81bb1d7a07c40bc8347a0e604b4a03836b035904b69549073011e00c400f812d025616fc2b696c281bb016c1a38f7f1a4e03721a3cf811f0e05e473c859d00b638ec24c89ad13ce03747c48347274a46d47c5851f0df23e321a3cf810862016c71d857b00d2010c0408029022e16744d68f8903ee279c9d28481018a18fca968d7d23ae2e443cb879f068e3d9440388550446117c6c285d293cf15ec66d49adab0a41f445440dd9f02016c71d8f85007606d40dd8ebd02f239e44d680dd1f1126b62f8852d24ae41fa06ec51103da0372378c4c7136a016c71d80431f0e00a407681e3037a480401d820b09d2349c3db8f7f221222a43788f80919f016c71d8f8700521bc427d8f7f0af614ac95490730ad6233c4d68552936b34a407580fe935b016c71d8f871efe15ec94b8739154626d42e58c8c919f178402d8e3b0b7617c473c8ebd03ca445a44ec02909fa1bc6295854c8aa303cc0768d29076346946eb431d81d62f5a07fcf871f06016c71d8d29007a0c747c284b90a2601e4a7f876b101e14541d88f7f0af622a407f8f808a2b3e0c29786f11f190ec67c3831d1f0a34a425c851300b638ec01e80790ee620ec29e84e9272e4a7c234431d9f0e34a401485230a9a148c02d8e3b007a00a427484fd09f6375c7bf84b300f2073c3b581b5037a06ec3fc87951df63af4ac287d1282239e41758411084e49647be83ad03de0fb2180c05b1c7600f429185251f063e04253859904f745fc03c415d812234ec78f82cd1ed60c04162803b02ba523c1eb8dd8831f05f469b415d87aa422452784fb239d005601d885f0076016c71d8043039e459c44e84e90ed61db440790e3031e3dac02f805b1c7609ec7c6913f1f0205742178015279a480a13dc5290dfa15420c7c2c500be33e201dc03b1ed626b4694851513ce017c02d8e3b031e046475e81171cf2) (q (ReplayFast.packedGroup 6 0xa42938a6f1eca0f940018f83011244ec8b18893186e1c5c16281b51f1a4d341758f6b0ff6231415692c3002607748e540ad814e3e1c7c480031f06016c71d80291f0a031407d8dd70112224c7c681211a5200f445884b92cbe53fc7bf876b0ee61bcc02c87cb10763dac25680ad26260cfc1628f651e3e088c3fd4121818a0ec206ecf8700b612ac24f8f7f1f020336923818a814f3e240538019019a03141d88cf4819b00647c480031f06029c7c0851700d2021c02d8e3b0052149c2a6855309d203347bf935109361ba47c586ff0df23dac7c680f905e61e043bb8e5f076103367c48527005215342a984e90032000c7c180a71f0210d428b805b1c7614046eb8e5f0eea200c267818f000634a42548f8b0dfe1be45088ead2699031602d8e3b037a00ea057d1a51a5102ae0be8d371bad029e2d78531091a008c014805b00223e148f58f7f20ae01f66948017895e0062008c5af0a62154c24692bb226620a42ef4003802e000c053888a8007000c6eb807d1df6016c71d81bd007600447bf804b002e29c42748d311a524d440e740a780fa3bec0018dd700b638ec0de803b0a46005c014907308fa1e5c3bb8d2f0a99000e03e8efb019a3e240f180af09fa3e1406680111efe03140da800301561dacb218d290362443a001c003014d03360018f812c32005a062c07d1df603ec062820a816b01940318e7902fa34a2001c07d1df602bc27e8f8500b638ec05a8ebd010607740db80dd0242000c066808f00520bac07382031efa0bfc17d82f11f1a3dac35782d9202a0af2090c05b1c7601f477d80b51d7a06dc0ee80830006033405784fd1f0a0044047802921860f5406e82eb01ce080c7be82ff05f63e3407fc6af207d0376288806901f61d5a05ac1d10052000c2f89407025a456a001c0af09fa3e140088f7f092e144403e8efb01f613a47c480c503c6082c29e81b5106a000c88480b51a51033605784fd1f0a00447bf84970a2201f477d80fb09d2016c71d852d09a63e2406281e3041614f40da81b710623af45e794451cf102be5388f8500fa3bec0088f7f002e016c71d80cd015e165c2d785b11f0239e42888497240a41f4abf40af814e02bc69490a107c2497a057ca711f0a14440088f7f086201a405780cd0bfe01f477d80fb00b638ec02584c72c86498c3b5880f0f4242f439383271d7a020c08c81dd036e228c0cc91ad0eaa40c42ae83450c3e428a066c07d1df629c47c280fb00223dfc7c481e3018a082c10781b524be34a425780032e6103163d980ab014e00447bf87b70ede590c69491091f1202d623690bc815f00447bf8497014d01f603e8dd7015e148c27e9084815f3e1405780a7002e16ac2888017015e02dc0088f7f016a34a4b21876b0f2a1dbc07b80630052393c7c4832706563af4175808303ca442a05bc05b1c76045c2d540b5830a005a057c0111efe005c055876b2c862f5a055c59700223dfc00b880f0f2a42f47c085af08fa3e2203ec017030a01f42cb8091010200447bf801700b638ec0148d2901d602ac0dd8ebd015e14ac21f85af0b661f447c48e7905d611f408b81ed20f643843b8852122963e347918f8a815f34a42cb80111efe005c02d8e3b1f024d444a5876b101e1e5490280c502ce54b45ff40ab9a5203ac02d8e3b00223dfc025803b01564d4409081ce815700ec03e805b1c7600447bf804b002e44c42d784e91f12025c937847c80fb004400b818500fa41cc9a8407d80b6005c0088e3b00fa3af40dd81851a523dfc02581cf09d2351203ec081002e016c71d817b1cf2045c23f8f8903da01f457182eb20e63e040b385a1063a438203ec01702f639e423f8f8900b638ec08b80111efe3e1403e80a7a0e63e0203ec4970a22009e72785a10f3e20649024011802e016c71d90591bae00448398f8108d63e1401d80f1037a06ec77d8ebd030a34a467a894b0ed605ec73c8bcf08fe3e2200bc05b01ba375c053804d015e005c7bf84ff1211005e03e81b5015e10fc29580a7002e3af40138f8903d2016c71d811901ba375c7c391c50f161e543d09585033239e42f084df09fa3e144c387be80fb03746eb80a7009a009c7c480171d7a3e1c02d8e3b005202ac27e84ff0b2a3e147bf84ab0af601f42e885d50b2e166c3968e79123605e40db8efa80fb016c71d8119109e21348718795238a56140db807c815f03746eb80a7009a009c7c48f8700b638ec0148f810b3202bc05584e909fa13fc7c28f7f217a592c4b140af804e3e247c38f81014e016c71d80171d7a04640da8d071efe349c7c286210031029e0138f8901ba375c7c384c71a5203fc0cf80f501e63e147b58efb09fa227419f8f81094e07542cc805b1c76458c3438f7f0af62244454402780b638ec06e8dd71f0e02bc27484fd09fe3e147bf80271a52590c3b6880712c63e046a4818c804f02bc06e8dd709fe3dfc27e8f8509d23e1c02d8e3b004e3e044b188051012203c41a93ad1f4e01f63df8e78804f02bc06e8dd7016a0294053805b1c763e1c27f8f7f0af613f47c284ab0b2a005c75e843f016e278c7bf8f871f0a12ac274808300b638ec0db8efb02f239e403281e5019a01f47918f6b004e3e32066c05b1c763c7c7c38f7f0af616547c5873f0c5e324a05bc0dd1bae0b9c05ac05b1c7603746eb80af09fe3dfc27e8f8509d2) (ReplayFast.packedGroup 6 0x3ce34885de816b03cc0574025802a02e40098f7f00063e0c005851903c6021c02d8e3b01da13bc05a802481bb016c6698592814f02ac0da80150172016c71d80131efe012c0018f83001614640f18087005234a403180f3014e442c25a93510f1e1e647c5847d23a604fc37f904327ce0d8486d8a10815700548d280aa802b000c7c180131efe002c02d8e3b1f0e037475e812d0bc234fc00a412d9f0e0574426805b1c76000c7c1800b00263dfc06e8ebd0a3215ec2198029002a059c30085d110c21264410812c82cf07e42ff80030b2e166495e8f810a4a410c2498441258a17d417a415d80063e0c0098f7f001614642198029101e200c454812d899a08947c040dd823206dc2f191c5017f38cc44640b9805202e42cb80bf1a520334af78f80819b11b400540bf80e602e42cb80131efe000c00c84b526a23e2c29284930caa3e349358d7105fe0be47be897b1ec902e605c805b1c76004c7bf804b00063e0c05f8e79019a34a406e812d1f024d4413d412d85d600a429285b32086124c00c802f096a48a47c58f7d0caa0bfc7c640dd840a016c0c840cd817e39e40668f6b05d6004c7bf805b1c76037408c8ebd011607e444b8f810032126409040dd817e39e40668f6b01ba3d9417c8ea11f19037605f8e79019a3dac17580131efe002c02d8e3b011a3a847c682ff1efa07fc44b8f8101ba341c090c17d1f0d037602d8e3b036a06f4b3a8dd6819b00a417882ed05e63df47b28f8d011a46ba05fc05b1c7655fc05f8d2918ba0ec205fd07b0ee202e402d8e3b00263dfc025802900e601e48a593511f1614942a980958dfe1be41924013840a016c00990d9030d004e00990d91a52025475e808b03f203347c380bf0bc234fa06dc08b00520bac07385291f1a0bfc17c8b9b1ef90336079806300063e0c005851903c6021c014830102fe31f205fc01921b234a405f8f8b012a3af4079806300063e0c005851903c6021c9158f8101b611ec06687810f0e20844328cfd09d2152c37586f90d963e3206dc01921b234a405f8f8b012a3af406680031f06436469480f300c6002c28c81e3010e218a066c12503f2022c01482eb01ce14a47c682f305fe0be47b58f7d1eca45341ed9310817f12f42548f8724563e0204acd2901e6016c71d803d00c6004c0018f83001614640f180870bc622343cd87a10ef603243d982eb0412104418b8f6b229a523c06d82c5012a375a053c00b03c6016c71d803d01e6476a020c5d908d1004e02d8e3b036a06f48b18dd6801708147c480a700063e0c00585171f02143c7c2851b1f1a004c7c3805b1c7603347bf857b002a08042dd904317ce1cfc01993a31f16309c0a88170802b016c102818a80273e1c02d80cd1efe12c47c58be70b76062a005c0a71f120814005801301ba3e12009c0151f1a029c7c3800b198a34a400990d91efd004e00a8f8d014e3e1c0058cc51a523e2424c84b11f023e2c8d28be71bae165c2dd8c5d1cf1002e00a8f8d00263df40f08f8900063e0c043805b1c7600a40058d29007a03ccb2f815d0ee20bec3dc8c311721002e00a8f8d00263df40538f89040a016c014812d0016010417d80bf1721002e0538f871f1208140018f8300b638ec032800b00d239e47c081671f0a03347bf857b09d604820b3c0691f02019473c85bb1f0e016c71d924720863dfc9d1857b128904b67c480a7040a016c07d80ed01f23e146eb8f6b0112055c05fc2010315010600a8f8d00263df40f080031f06021c0148781103e1ddc3d980410f0a375a020c1e100b638ec0de80c524da344c10482c51ed6104405f401580263df40f080031f06021c02d8e3b05fe00547bf80411bae010c07680c5025a217c0aec06302cd04b602d8e3b0082375c0de80ed002a3dfc0098f7d05fe07840538f871f12000c7c18087025a34a403184a722163e041ad92471cf104b60208dd7018a016c71d81bd01da00547bf80131efa0bfc35e81e1014e3e2410280031f06021c0c592471f0201a43c08777236205749364041802a3dfc0538f89040a00a402080dd0259059e3d3965e808300547bf80131efa0bfc0538f89040a016c01480cd1f0201a4020812d9f0a149c3af404183c2000c7c18087005203ecafc8757107606d42568e8c802b004c7be82ff03c2029c7c380031f06021c02d8e3b0af600546948041001602b41d8412180063e0c219805b1c76012c22d88051016200c3c884cd027617840da81b7288a3af2056c4ef0cb501060018f83010e029c7c380131efa078417f80151a52016c71d91a51bae03b42778025aca61e0200ac063096603cc3d380408027029c102805b0322016c71d80a71f0e004c7bf857b1f12000c7c18029002a3e3483688931bae022c277865b02323af200ac05b1c76004c7bf804b1f12080c01480ad0a4e29bc7b2820500063e0c17c80150e2e022c0448ebd03b2368c6eb88b309de157a00ac0031f063d943508f7f00523dac8d88f1f25861f4c41391e50049004e056885f1f12080c01480ad0a4e29bc7b280a71f0e000c7c1808700b638ec0798013094e33147c08f8d1fce491c17c85972a2239e2009c0f300b638ec01e8f89040600a4056852714de3d94b2f876d0eee004c6eb81bd012a406c1628d3b1ed6005418291491f15004e3b690e30ed61f2c3b780f300b638ec01e80630406))) (q (ReplayFast.packedGroup 6 0xa410e404d80d2000c7c1808700b638ec08b843500921d6410f800b1df607dc28b8821099e1a7c67e85e1005201347be81eb014e087402d8e3b0092438c3bb800b1df606d40e481391bae090404d40a788220fb41d68219035d01361e59528804b000c7c18f811cf2000421a85170026016c71d811700d2002c77d80870052599c72790e52c8a0dd47c48ebd1efa440c78f8049004a133c411875b04463d9421392b6804b00a4045889300061a7c012403f80b638ec08b80031f0610d428b802910222054410907b099e393c87296450d3e3e2475e8f7d0116224c012d34d0efe0f2c33240139cf23e040018f8300b638ec694803d002600fc0128fa0807f004c654805b1c7634a401e80011cf2045c0018f831f0210d428b806900163bec0438cf509523e2c3778f8d002a3e240f68e4f23ae1e5c3cf821f1042206426784850d3e4d3436190e101ea03ac7b58dd705b22f7a00ac05b1c76045c0058efb00063e0c04380292a0646d428080951bae03ac8708ce703d63af47be81cb084e5042009cca91a52000473c80031f063e0428b800b1df6165c2d08f89002633d423d84a9236a41a47c586eb0bc21bbc04a8cfd1f1a38dc412401380163bec0fb805b1c7600f40018f831f0210d428b80131f0a03dc03c876b0ee6203c401883b2ba233f426780150a7d004e7c0800b1df6000c7c19069002617842808cfd1bae31dc411402780163bec0fb80031f06145cb2180f70ed61dcc93188031076450c79a95a3002b1afc2f094351f19004e01495028003016c71d8e79022e000c7c18f810a2e00a427480011f0a004c7bf84ef1bae00549a880272a063e22012c815103241ec3b98dab2a59005602d8e3b022e000c7c1851700163bec026925f121a06140da8ebd1f0e079424c859d238a053c3c540139cf200047c284e91f0200a40098dd7002a34a4a818f8903da0094077924f1ed500960058efb002a34a40c28f870b3a016c71d811700063e0c28b8069010e00a4a9690e10f3e1e6440c8fa1094a3e2c92780951ed6153c9c985291f190056075805b1c76045c0018f830a2e021c014854b2a0617147c48ca303da12a487080951f15004e73c80011f0a002c77d81d522c50006274805b1c76045c0018f831f0210d4034800b1df6021c01484ed09d6375c7bf8059223e4cac48681b51d7a079400980f701fa34a47b5818505b20b8c7c38f651e3e1674000822323ad004e0f2805b1c76045c7c0800b1df6000c7c180130f2e1e643d185c103320bac2f18f8903ee28fc29a8f8d05e60be47b582d91ec9004e0f2853700b638ec08b80031f063e0428b806900163bec043952d1c9e16747c48f8703ee06146948cf5007a01e416e83830ed5002e02d8e3b0052002c0f180131f0a031407d8dd7002a3dfc01284e91d1a06d410587b70f3200fc7c080b91a0900fe00980c51bae00547bf802509d2016489f4025802603146eb802500c602ba012c00b00263e1407d80031f0614640f18087004a00fc3b287b32331009600980c51bae00547bf805900163e1407d80031f0614640f1805b004a39e405380b9015a3e3417982f91ed63d9405a8cf10dd606d42a094c5041502e60098f851f0202e467a849f024102e60018f83086a1dbc88480131f0a03ec02d8e3b1b9a0334a898d28815b10dc57a85b322ad029e00980c51bae00547bf80590112002c7c280fb03c617fc0018f8300b638ec01487b7106a082c1079065036a06dc18c80a91d7a3dac16c82e3024a511463f82390be90096009800b1f0a03ec0f180251ed602b437580b51f1a029c3cc87b72331029e02d8e3b022e00547bf80a7001502d61758013018a375c01482ff05f23df47b282d9084a0cea056c05b1c76045c00a8f7f002603146eb800b1f0a03ec0018f830a32078c2a08835107220dc3cc88650f7255fc727820b0b2e3e040da91ff29be33c4299863b1f1a4d34362402580b638ec08b80151efe002c0098f8501f6000c7c1851903c6021c68d8f8d004a150441a8799014f55fc727859708ce3e02012c05b1c76045c00a8f7f0016004c7c280fb03c61bd418c8f8b041e198c3db8f810f32393a00ac013018a375c7c280031f0622c4057401380263dfc00581e300063e0c02d8e3b002a02ac6eb4015802a02e4009800b03c6000c7c1805b1c7600947c085510b8202ec3cc80a6804b009400a80b900063e0c005851903c6021c01480ad0b6611f473c907b00ca02d406440bb8172016c71d80131efe012c00581e300063e0c2a885c122121dbc03c8fa1019a34a2056d0430882008c01981d10176360a012c025002a000c7c180131efe10cc005805b1c763af42f1888d0f4a1eac3cc882712d613a4228918b1a5205f473c85c521c9009602d8e3b00263dfc025800b00063e0c0128ebd023206dc2f180bf027502ae27788b6804b005405c80031f06004c7bf843300b638ec025800b0a32078c0438029004a152c2a984e90a4a3e04034855122161e64404845b014f4d440be846d1a6900960098f7f00063e0c02d8e3b004a038c0fc8e79022e02b46eb80b500b638ec08b80b900063e0c005851903c617fc04390e10b2e16847c0936d0925009600a80b900b638ec0098f7f0096000c7c1800b0a32078c04380a701ba00946eb80b5015634a4031910b0ede1e6403c914b26a23e2c292847d0926) (q (ReplayFast.packedGroup 6 0x459c7c280f51bae14947b5855303aa1bfc0b9402780223dfc00080031f0600a401384e909d6474c7c24027802a016c0088e3b1efe3e1c2bd8013031a0594b4e80031f0600947c48519086634a401e800b1df6116c402880d10061dcc266896b22ce178475e88eb1bad009600a80130002016c2dd85af0319005600c80251f0a000400a848d0882124c0088f7f002634a402d8029096a12cc7c58f870aa6164c079402580223dfc009807c802b00447bf80131a52000429280171f09004600084370022165c2468af529620002008c05b1c76004c69480630002002c77d80031f06021c01480110cc63e3428d80151f0a03dc012802723d616cc7c48e7908fa045c0f687970f32325487788c50eee0bac1798f7d1eca3dac2148335058a0b6414b8dd6804f009c01280151f0a000c7c180010022198c7c6851b086e004c6948f870972303401d90bb18ad009e01280131a5200547c280f700063e0c00080110cc63e3428d805b1c7600f427480271f0e12e48f78078804f004c6948f8501ee000c7c1851b00b638ec031800100163bec043802923d616cc7c48e7908fa045c0f68799192a43bc46282eb05e63df47b28f6b085229d419a94fb19f5009600a8f85000200443318f8d086e004c694800b1df6000c7c194df091a006429884b91f123e1c2e180b70d2217740bd8e7903da325443382ff174a10a47be4015800200a48e9802900023f9c292805b09d2005473c922b252e4afc2a980130acd0056014800123aa375c29280031f0600443318f8d0a36004c6948025002a3e22012c0131a5203ac02d8e3b007a07b46b2952d1d7a1e5c0dd96468023004c694800100163bec0018f8300b638ec0148f8b004a3e142928fe7004e39e48ea8dd701d600fc25e8f87002244c47c484e90a3207b423e8d650f2e3af43d18cac807f016c71d81171f161a2c0098d2922ce1dac3ca815b2c8a07b47be8f890e2e313a013c0011f161a2c009800b1df607cc92380270e96055c6274027800214947c5868b0026002c77d8a6d189d00967c580131a5212ec00c40139aae016c71d8f7f00063e0c0098f8509d600947c3857b0956009c60491a50a09009e012805b0b2900960058d768027002c77d818521b2002c77d8d6d1f0e3dfc01491031e3e0ec402d8e3b022e01942bd80031f0610cc025808709de004c23080250eba1e44123813c804b000c7c1843309de016c71d857b0096004c11f84608027016c71d811700ca15ec0018f830866012c043880510161d543c8823d027900060058efb000205e40058efb00023e046948013094e05ec7c34013804a004c0018f831f02002c77d8ca3015d009600980011f02002c77d80031f06016c71d80251f0a05e46948cf5007a03dc13d40258026002c77d800100063e0c7c0843500b638ec01481791a5205ec01e8f87028e129c6eb8fa115f6458c40a88071efe214c4b1857b09d22a142e9401380163bec00081f31f02000c02d80290b2e004c0128f870b323e2410e80271f0a149c834929f0e7a3c6c574803f02c61c94a7b967c807f002c77d81f30006573495e85fa804f3e040128f870002002c77d801302f234a4253805b1c7600f401481f3043a165c0018f8301ee01e43b68777004e05c495e801f1d7a40a40218dd6804f3e040128f870002002c77d801302f234a4253805b1c7600f407b80790ed61db43bb88030b323e242cb80271efe00a40f9821d02c600fc6eb805900870f644f6403f80163bec00081f31f02000c7c1805b1c7640a42768ebd2bb233f201dc00b1df6000c7c1805b1c7600f407b88b100f23dfc3b9883b0a7a13a4276911f1bad00960058efb02f60002009c00b1df600040bd80131a5206d42cb8f8100b63e1c25385991f12010c00f8583004a53dc01f4025803a002c77d8f81004a00ec6eb8f8500b2009c7bf40439f023e1c2cc8f89002634a42cb8f811f0e129c0058efb000207cc01f95cd000204a402d8e3b007a06d40058efb00063e0c7c0843500d2021ca7b80251bae02240e4803b1d7a3e1408c80f7004e01e47bf876b08761d5410f8036807f3e1c39e8a1e8077102c514402580163bec0018f831f0210d428b80290076459c29390690ed629d42f0874110064d34268401380163bec0bc80019f02002c77d8e79002600042ce81851f0d0006009800100b638ec73c811700063e0c7c084350a2e01a40058efb010e00fc7d080250f2e20843bb8cfd099e178434f80491f12178c75e804d036a07246eb8043012e03bc04d87591ed60b1410f82a517be3d92026c00b1df607c40f6805b1c76045c0018f830a2e021c0d781851f0e26b424f8f7f1f0a493c8b180db1ed64d846eb40499f02000c7c18e79000200943cb882119fa17843ce87ff0eee1e8c0058efb005207dc0248b911eca013405387411efa02b475e83cf22b502b617b841103ca4862026c1b5015a013475e40ad836a002c77d805b1c76022c0e48adf1bae3dac02180ef012d01360058efb03ee00a45c88f6500b638ec08b920d045901267c080031f0610d428b8e79000200fc24280250f2e2084267869f0f3a1ffc87187770026016c71d811700d2002c77d808700523e349a686c322063c7c0248759043e013475e81e5015a029c0da81390482026c057c1d51bad02b655f84111efa0fb41d683d90581029e0058efb03ee) (ReplayFast.packedGroup 6 0x48e21690df0243086c3734101879e514a07bcf09284654ea075d4a528463de2066cb8912422e9c0668baf01ee03aca9985cd173e122499440eb81d62e9c56280cd175e03dc5c486850e9a2eb409081012619048652a80cd262a2eba080c0b11b26228480f87370e422ea2066c0cd16fe040441492e082032e245d38ba9266e4d1c39e8b9f0052171c44f40fd88a61a241238efd172903ee9a3802881e70f640d140eb87ae2dfc079934717122e9c01484550d124cdc5cf9091108621c44bf80ea81ef13cc98640f38e9e2eba075c3dd14a90376123895481b70e741308000819b4cdc5cf873d1712177401483d7158a1cec5d3866d1655031600c869319dd02fe1198b1a817713a434340b9802a2f1a05bc53125d502d636b8ae10c1a2bba057c5570af1029e5d592b1118101e61b8812280df09fc705406d8b421282031c7471f9a1c7a02ecee9154e3c4202ad5c12a8500561e983d1049a0f4403187c107aa502c00a84d309ae037c8068e85079e451c02a806d00ba0d541df8c47080257a42a4871f0cba194c380405d81be3a1403c80a700ba0c0c38487030a9201ba02ec66d0606362402e84fd0e09029e8628b83170e33da03cd38f0606562c18886910e0501b602a80630f820f441e783d3281601b41dc80270f8d01561e883d311ce018c3e0801507a2037c26b900d1a72451ca0580a700a901761dc94ed015a385477a405580aa451c03187c1002a0f4406f84d7201a0f3c1ea940b075a1784274850b00f21d041ae803900ba014c0578b770c4e197c07480b5017202dc717828719d502e6758828719fd02de08c819b0f361dec04b8dcf050e338a05ace351dee3ae46ea888d233e397a057c6fb142101e602a850b00c61f0400a83d101be135c80683cf0772451c74284d307aa502c3828701249e19b4b3d8079021a1d141dd871f1f86381c32f80ad0f7a42647cc40ad937e28c4515961d13a101e6a6a80e680ab451c03187c1002a0f4406f84d7201a0f4c27e806d00aa01e438281032716007c9e7817080f3502c3a0835d013a2b82036c01500c61f041e880df09ae403469c405587a6018c3e0801509fa451c1e880df079e502c02a81032466189c036874480ab0f4c03187c107aa443c00a84fd228e0f4406f84d7201a0f3ca0587050e820d7404e805523210056031940b002a02b42a480e1034e01e461b85f8815b0054053d4d51a41025639d94ec80fb1f1c7a6401580c60f4c1ea850719d2034408187090e0a1b4c00a8b7b04da08c4202874707260f3200ac3d300c61f041ea83d10a0e33a40808103079e1c1436986bd0a061c24331866d01d20164224910f012217842748ca1035201f492b87410786443438f80370c2a087c04a80150f062e0403480a7015a2c5ca2d92a7010a145c67e8827015e1e24176825f05ee3db2057c20715a502b60348379048e151409a8133141e3472053c37909d22c4c54c8243014e1f5c9a98bf2814f1f84b3c886f00d2090c57e83690e1e04d43258a0f1a8d00566ec801513ba277c4d8961d0722270200ac0a71626269cb13831b002a272a053d3171349025604a8bfd15ae3014b0e83911679025654d9317197901f62fa8239114d01e60d3882d1cd1018e03184db00f23a141e994d5264e0af203cc3d101bd018e1e983d5079e0f041de83c50bf24cd42fd85650ae2018c28385090a924314684846f0042014c03c406387a60f541e285f9266a17ec2b98565077a0f441e7910f2d1a018c0548ce90042431403cc7450df20c345c882bd0402238c0c44063878a17ec2b283c105dd016e74c8c6280873824382888f0e8900fe38287450e66151c574401199220042014c0291502010c01f404d87563582021cc85007b010c01e8029150200ec5ed875119161a4464383d315522e62024d5b70001010e39d803c807f0f7457c403da83a00ee01483d9150100a601f802917b600ec1e78b9901620b141eb8af9068a2bf43f188712c1a00f201fcb59007600fc645804315f20e7453c82430cee1f8c64387d90c4645ac1509622808700a41eb8bda807f00a45ed803b19e62d64162895f190a13cc64687bd07ae321c57c8d7514b100ee644803b191a08cc3478af904860ea401f83452696321201fc02917b60f3c5cc403b991200a45ed83d715f2090c39d866d190a0f3c34a8b9880531044a0e875119161cec18d802916b20e84162866d0d2232146439531048a299c52c4029a61200a4644803b09162e6201dd30901620b144af899700762be41a28afd0fc621c43de803d94b2321a01dc31b0052322405888290e760d3439e8c85190e19b42e382451b663074435887510921f24368829d0e86095c2ff839502aa16c42d38c8080531044a0e9309005220a464288db190d00a69848b99082250744148c87266e30746428c81048a1c9c4ca8648804f1ef456140258b6e573200ac0b11e61004ea768bfb199a2a845d78c3f1635004619c8ae92425002e4c68d99001600446bf828b1ec1004614c828d1a45002e7e98d4f05263cf2001cb1b073a2dca000c0131a5200040018f83010e016c71d802900223dfc00a8597004a3e2428c800b096a12cc2578f8b1f0e3e142d985251cf2154c08b81ed012a1bfc87080f51ed5002e0128f89002a00447bf805b1c76004c694800100163bec014802708fa41ec3b896432a26))))) (q (q (q (ReplayFast.packedGroup 6 0x6494a87f31ab6210492c8e0b0372015c44d89db01860c6c4d140c3833e08cc39d80250e7a1be43a1874504060f7c1eb88292576101494a87f324b2210400c90c507ba17746ad86ff1c124c8c0dc8057113600746908ff9018506e61ee92951ab602c461e8e0b07ae096444d842313b5067e119873d0bb61cec01286f90e8a067c0dc81772e523f34018801f11a1067e119873b004a1be43a2873d0bba176c3a18203296a0f7c1eb90c5033e20a4561866d0b8e00640398183236246941ee837324a207240e7806108aa28720e7c2771b4501865028b05140e271403089a2839313146da881b10da070c50288c1140d070e41f929d211e284a061c0c30386350c1418f6e838709f41b341b984661cec01286f90e860f5c1ef90c5030e20a456186ff036f0dc4508419fa1b20f442348b6522fa5ca46a581868187382c000827f1aa50096119882900321cf40cf80c32576006c0588ac30e76176c0db81b903860804012817702e2007c1a9837307ba47320e1cd2d0dd6190c7b18e291ade340c37d91f91af21e7428f82fd0c8e38da0dcc1b704661cf44148019033e030c95d801b01622b0c39d83d703fa38a437d8745060a0f4420741b784661cf42ed85dd105200640cf80c32576006c0588ac30e7605f40c2818307a206e41a981b707be571a0dbc2330e7a060c39d8185234a076446c8019033e20a406192bb003602c40be85dd0bb62b0c33683dd0a1606da0dcd1a50cda20a41b983df07ba440c028850b239a2ec42f788d9036f06dc0d38dfc836f271c4e189c5120227320d7cf8f1ed239ec7488ec0803706bc00d40c3833e08cc414873b0e7a006491a80c301620d3400d81a9035f060c47840c387a2030a0d4c11120b9030e53f823307ae0064414819f0e761d0c37d8ac30e8e2fac6058bc903f61cf42ed905d1c52060c8d2910311b2030c1ee850b034e3f247cb82751ea5069e7fc93b9140a2c144e28061140d067e119873d07ae067c3a383d10352302c0ff81a6835302c41a691fd0035069e1198829034e02c4561819f0e8e1cf41eb85dd07be06a492683d117d506a605881a907a2255c0c341a99c0e418c68f41a78466069c39e419f84661cf40cf81a78036162c1b68d08833f08cc39e85dd0bb60f7c0d0882901622b0c0cf41a188d2493403d83d1176245f4237419f9a3e066e1ee8d5a83332dcc2798e3883231cf45a385dd0bb600a40c7cea316c1063652684f314a506264d484e082ff04dc0b9c24706d2151422187e482cf02c41ce8b3282cb091caba415d8b92227a0adc0b104e505560f08d12828f232c330413f88762c7a09ec01513c904e6a378c78826b043ca8141339db22c92012c2010049003e36e800e825b04dc2ad81951826323cb5440eb8df22d9c3a140b98bba4a7a013c02707b22b4ca16945101722c5447d87bc81732b94a2880b916062c4c07d9439113d02e699b9450814f10345214027804e029a048cd3d1a2d009e0928b1b004e2c4c4738ae50cda0242013c1251636238c01340a7824a2c6c5728b1316321a0c4738091a66e4d1c5b8402781222b4c1e78a3d004e2c6458b80cd09922c4a048d42d004f009c0588ab9024a2c6c51e8829162a4cdc5818ae508f6018458940279626049458d8027162a1a4439c8a3d048a28242ee8ae5160600a43448ea2804f2c4c0138af1012203341ea89b7162e187451e83cf15a619d44974091962e28f4153861d11ce19d46d988db151a21ac56986bd0fd221dc07593f11571009e58b8a3d004e0f6c1ea8ad311b60332013c1251636009c5848b17147a26dc04880cd032a029c4d988db15a5029e51e8ab91e0e31843f8409181220f3c569409181222ae4a6a80b90812029c18a8a3d11ce26846d940a791f634843828ae50d7a029a05cc09115721ca40928b1b29aa009c5848b170c3a18ec47d87450e8e528c35e812d019e2f2472e82011606157405c890b0df257d4572867308f639bc8ac837d201102e667483eb1c7e02e2096c7450d7a23ec6908ae5014f19cc55c863b147a239c126827100c2029c13084971e4d02460928b1b29aa009c58b861d147a23ec1e7840528d22b4ca5183990cea4c5c690809107d504a6058966c824b1cb4589945109e60f3c066815127e21af41ec8a3d1db233cc58b82a70c79048e05884f315b5009e39d8027162623ec3de8b15002a033460f8ad3024647cc0d88b1711b628f2091c73d0b8e2b9458988fb0f7a2c545819347113e00a2013cae5162619b447d87bd162a2ae401382610e7a000408083d90bb617744738b70820302c4add8b39074e2ae2077c2490c320d14153912b250652e43f187dd00961f6444287ed27f60b3c35286a723c203bc0dd84ef05fe146c0f39112817f0a9c058912f110e15bc3ee409395422dcc05f839d0cee33240808baf18762e8cb05945302020a8c55080bf175e2dcc091945307b6514c3a283ff07ca04045d780bf068a0a8c0928b730bfe13941198a250252024cb3d8cb1259651542ec8c168127034c5128b73199e2a845d780bf0c2604b418a8003165a2aac5d180930c464c6463c412d944a2dcc6678aa1175e02fc001831f04862aac77f81b9223904a62ff8bbb01ce329c3058989196104962ff84e50432085410d8a251776039c3738ca70c161d1465883e51311048e36d87411746048c18a839d1659) (q (ReplayFast.packedGroup 6 0x2d920fcd12b019907ce7da8fd7082e3c320f6c68b0112023404583f31ef623720afc1f702bd07ae83990430a0907a60689144839f35a4a3d41c98cea0a7a0d7c0672ba506a61308a44834f0f646f641a18b92525a0cfc4a71e85066e53687608297406434e414991e20062057c72d1cea02bc6158140815f02bc0a4813101620ebc347874f004e31044d7902f27e2407c1fd8e0926c60f641e78895057e0334849861d07e602fc37d88e1164d02be05783cf129902be1d785c70d1e1cbc01380cd068a16542c78c41089202bc0a0c9cf0031009657080e70e8a0c14382401b87ba08cc39e81410306052c0d082330e7a0f5c01283370282060c0a581a907a205f48d283df033608140f4873b0bb64d1c88191b11ab603440678beb202e4c045f380190dda06ac7d18a8b1512006c0d7827d1cfe3b746f48e411f89052e0e488ad252905061ef819b040a07a4119873d07ae176c39d9347004a0504058834d0d2e00640cf814b0e4a0e5492c8177252a0f746688337034e06dc47881cf1292368a0e7c32313b506de32a91e90e85069e70596e10f51052e119873d268e05040cf8019004a1cec34b834d1c2602c40cd820507ae176c13386590cae194c47887450e86585c2a594b5080a2a1c48a85711682061a0a0c1a704661cf41eb81a903d21cec33685db0b8e4d1c01286970032073c098814b028207b40f981eb0a6e3ffc1ee8a11239a155c15a86bd036d07ae1eb81eb1c5228441b78d7083e703645bc827883db073c01282330e761cf434b81a707ae06a41ef85db268e34242348d4b0e360d3c1b7827922fa284419e8882839f0094119873b0d2e069c0cd820503f20d420d3c3d1034d06de014857f10861d9c37b831f00c229820d3c1a70e8e0f5c0d48025178206da0d3c747033608141eb83d10766061a0cdc3df07ae066c36681e88337073c05881a70466066c39e81a103020f5c0d4828e8337069c0cd81cf06e20094119873b0d2e02c41eb83d103da061c0fc8e0283db08cc1eb80b103521cec0128bcb03e607b20fcc18724920f7437641ed9132315432041a7833608cc39e83d7039e02c40d481e90bb61cec0128185030605f40d383d10342440c8d880d1019e2fac80b8be707ba469498086ed03563e8c5458a89035e09f478241a184661cec01282068337073c05882330e7a0f5c2ed9347033649341e880cf0342302a0cdc3d7004a066c0f5c3dd066d066e1eb81cf016206a41bc8233268e066a0e7c2330e7a0f5c9a381eb03da073c5e4817b03022f2c1e881f90416067c605420b84661cec9a380250e823a741ee8d5b040f0d4434b41f984660f441eb9347033e405a0f6c73b0e7a198c8f58742839f07ac119873d07ae176c39d9347004a1a5c0cf8469039e06a421e910d0cd60d3c372917d15d6220c6b580cf249907ae119873b004a1a5c119873d07ae1cec01281eb03da061462a8bcb07a223c40f9c655202d07b61eb802503da08cc785934703f107ae119873b0e7a0f5c9a38025069a07ac78581f303f3115401441f387ae07b61ee833705123bfa0f5c0b1030a312c62a865911e107a611983d703d600940f49347033e02c400c83dd066e2a7c18d8d251f6507a6119873b0e7a009400c83d70cda176c9a383dd03d107ae1ee82330e7a009400c83d70e7619b42ed85c7268e07ac65280290ab207b40f9863519a907ce2ac882b18c907b6552882b155907ae01282330e761cf434b85db0db6212a0f4cbe117d229a431a8c0083cf11a471441e5860e58ca0d3c3d1034d073e51c8e0706a106a60d4823283874f246ac41a98e760f4452841a7804a3c645e0921280c30c8c18d8a9e80af47b4992402584660f5c00c873d0e7620a42e3866d004a14dc02b8073030a46940d481c903ca08ec02891030bba176c0c180cf033641741e88c0b07ba0f7c48e91cd204a155c92b8a8b1392069c030857d0386210c40d88710986073c31c83a1178627e20f2c2330e7a015c41481a9039205f48d2873b030a009429b866d0b8e00641eb83d101864cec2ee85db07be060c82e83730e3a0d4c38286d703ce07940d084690bee0faa0f2c3dd234a14dc2858a8b03ca069c0008fb304ea3d020f3d5c707921d1a0f2c3dd06e60d4c38e83d1234a01cc29b81e509c2008c82b80cf24a22a2c0d380610386206c26189c90742369c52f824513b90796b3e8d831516069c0308385038615f440d8843098621c40e783a11391073e52f94d713b907261a692d2835308cc39e8ac3115a060c94a4057846620a402b81c9158606a20e4d347033d06a6119873b07a20f5c0618a7f00ae066c5084057846620a439d873d03920d3c02b905d23da06a20e4c0250a6e08cc39d801907ae072447880b10186009429b8233003220a447880b1158638a20e4c233105206e639e85db20b9067e1a68d0925ea4a52061c6fb0e8a0c1480b4057846620a40128537003223c40588ac30e761cf42ed8e291f3a1bec3a283dd0dda5ca41b88916804b08cc39d873d0b8e20a400c83d7004a1bfc37c87450e86080c95d85270bba0f7c862819f01620d3470483dd00ae04c40c18d0902ee052c43e8c3d1c160e546ce825926624dc42ab8a0d0a923604014857f1086108c4388a5b148e298a02bc2330e76009439e86f90e861d141ef83d7033e10141ee80b1218a177441492bb0dfe) (ReplayFast.packedGroup 6 0x21600d8ab515762acc0ae8abc8107006c0804031810602c435680850e8a00c439d85df1f861d1a018c08507b202c44c986ad07b610b4041801b060e394c750921b0df62f9c0678019015a02e40c392bd02e217ec018801f024e2e3c32786ab294102e6058801b023a379496d8d4b016702c404340ad816215ccae6818700f258ac043c20506f628d2042c3d90d5a10b40418109010a177c749873a810b10b40849057009e007c05886ad031633840b840838162006c9a3856529da10b41ed86ad07b21d1c041858d249e3f0a041c01b268e53b43058e050c1a19fc04180d10021020e00d934729da182c702860d0cfe006471583cf0aca02c49c780e711ee040c041929b030e47ac95e8171155e00c493b82bb1a6602c400d962502521a3405640838aca162c62890730d3a1d4a040c40528d2122c1cc94b280ff149c2dc400d84b2140a003c0070e9e25b4003807f0d1e0204006897680ff24ec03f8007017a030405c807f010224ec0418085003623f494189e912450206003893b016601fc040893b0106021c04283d70182091c47993f126c633cc35e85ff162e17a4a5540c180fe020449d8083010e02144b493f126c633cc80f86bd0bfe262c4b9861d0bd21aa203fc07f131e006c481824700fe001c49d898f09e6006c48180b10106021494183cf125102e600383a512310206040807f12f902060408007127602ce279896c8103001c0a880b1010224ec679901f180602bc81b8972810324ec45087ef00fe02cc450801b11021fbc00383cf01724a0404080bd99e613ca05ccf2511f902ce003872d079e24a4a0183d70265020658b9403124d01fe3a68006801b38842399280800f04f449d8007001a237a003c751000e006c03f8243120501fe00d8007048601fa003c01b000e23e203fc08100fe25cc9aa88fc80ff20a44c140079306001c9a3873d0b8e048a006c983268e006c0138007001a02cc05883d3005204dc03f8225123d02ce003800d027a00a403f80b3126a0e6c48740b381060204944807f0f5e243c3f095a480ff020c043808110ad003600683d30199001e00388d2801b001c469807f130602cc041801b004e003411290b70162244a059c0830102006c01387ad005101fe4c18007027a020c04088c9003623bca0187f50f624a240e28933001b04c405c4007827a0f541f081b50166030405e807f0106021400d82311352001c00687470e86111c07f8ed3023e2fac66c81611d4a04bc27385e1096e180a097cdaf010602143688e7d1d8624ec46f832112f9047e0588083010a3b12006c007046226a41f08083010a047c00687451d8e07540d9812e83ab02140418ec71b5e1b2435581d51cfa075c752412f8036336404180851b5e01fc097860d25e2075404f8ea501ce0c1c0ebcec3082e24ea097d49d2d021f0a006c00707c208c408f8daf1352006c03f8203001a04bc3038e7327021f0c04f8c492d0104be0418085000e0f84118811f1b5e00340388ecf0e823b5c10189a9003601fc309812f2b3a027c0738025060a3b0c379897c825f2dbc04180850e3e04bc0d9c0b11d8904be04280831dae5a046b18ebb285625ccad986471d95003611883e1000e047c3a0808501063b5c00686b501060214311862b12e656cc76586472a423aea006c11f1b5e26a40da800d017a01fc04180850c0e4e6476481d50d6a40ac752862b014613f426c81d71d9e04bc70789870b623b4208fc9a90106020481e82550d621abc3a282032bae29bc81285ed013e184c6d68dbd0b6a36da003c23107c2001c12a86af0e861d143bf95d6800f08c40e881b50166020404281fb0be20c9c0d983090b2e369408f80070396370cabf87990f6e363a0fdc7472aee07ec116840e84630f8411881d104660f840418087010a3b3412a830b1866021c04180851d9a0f84119909504523adc11b903d1d7e095411886d11cfa08e2119c3e10462020c04380850e8a08cc766903d04aa3ddc84b8ebf0d9208a473e8eb7047309d476d423387c20744118c087010202146f08db904aa08c43a387452722425c6b942318102021c0428de11b724adc0588df4845b020404280b11bb9089694994028447195ca77413d930604f41ec88de827b006c01383db11a61cf42e38243268e048e0418081005204dc94489d90f5d03be05f84f3028a0f844a340bf817e13cc09e801b0e5a048c01381510492364c450822301de33cc05781998b8e120a077c3db1d5502fe39694530036009c3968123017e172c0cc947b02721f8c43894d9003102fe00d802704921cb4091813d0e9e520405f86c909160f94066912b068a1f746c287ed17ea0e8c1da40bf926e24ec00d802707aa2fdc066861901de02fa09ec2c50e5a06d40a280b102a21d3c00d802711ce09346c986871142088c2e3822528a604f45fb80af0c3220040988137252e00f209ec01b004e02c4364848b027a0f94066912717d90896162801b11ce009c3a681b5028a02c4112822d079e5834066825d198d08b63a681b5028a089400d802702a2332c15483cf019908960da81450036009c16288e7016205446c988a1044633cc112968312f20aa40664225836a05149b18cf3015e18444a0422382a202c439b90350e164cfa107c01b004d082e21b91c0840f13cc61642058e6a34642578e16806700cc0158031029a))) (q (ReplayFast.packedGroup 6 0x4d1c024805d00520064340820f009e2354547405d80924d1c00c801b161e320c5f88a9508aa1cf43448e5b0b8e21cc422858507b6286a024d3470032006c0248b0f19061a2412393371d463272024d3470092083a027d3371931012600c86810052091c22a863910ea1f9c5ca83d9166e02c41e992a516f9011e91a893f0e8d00e6367936c801337ac6c082cb1e6100168d28df90072033c06980e9021604240838ffd1f7a012403d804f030605d400282c5059a3dec9d38f4c800b001c7888e8903be01946fc8005036a017449c83470bc23fdc28784ed00121ed441987811c9a0c64832400990421ddc266800924f500160ef92531b1e001402387b71fca1e64b6091fe809f00e403d8049020e3c44084810b01a246946fc92fb1cb2013c6e9926d0ef21e3c3cc80691d12062c08b957f0276165c2bb8dfa80d337e472c926d0ef61ee47fe817d200256e40f19003248e35247f284ab188501267f8803902163ff428881071e2204247de80e901a2469403d80492002127c03481751d12167422281df029e06fa034cf111f7a37e472c804f1ba649b43bd877d0f7220ec106832323010126003803900f6042c7fe851100d2041c78881091f7a03a406891a51bf205f40c18e891cb2077c0249003009e047c93684170eea3f7440f874105e64012027cfbd1bf20b141668f7b1e9a08a412583d1260101260ef806c8073001c8d28df920ae440c926804f1e9a3f9472c8097200600e47f8851d02461de43db8049200205f40c28e89118e3c446e981170b4203b44b0926d041243847de82c508220bac19a40498862050a01cc0972006415c0278039003e493488191a5009201fc0da806a80ff3f9472c90010af637e403f81791d1256143cb882121c6390c77481f1035a0d1c2f08ff709de10cc28c84cc80ff3f9472c90010af637e47888dd303c622dc92980ab09d202ec1628ff720a21cfc94d88d68093025c8019057009e39649268fe5004600848d28df902fa061474488c71e22374c03f848d20e6410c0248ff71ffa3444774407f81da165c250406b800e025c8019057009e39649268fe522063d3401c8023003a46946fc807f091e123403585970002019c110809b200205f40c28e89118e3c4408b957f23ae1e5c3bb90e31cbe113409d409b9e9a37e400082751f7a400c2e3809b1e22062c0f1816924a629cc7d2409b842605e41838c5e812f415c027924d22063d34011801f003a00848d2809b012e0f7c0788ff123d216bc39d8591200245041238aa281e346949269057003a007c011804f0136025c7f280f11ffa267c800818512ba07641ea81fd21aa17c4284409b9cb23f946fc81b51ba606ec0c2817903ee3ba48008e89035606b4a0385e125363fdc277809b1fe212642ce9178813707dc0c2873f02f214c48f4951f01ce18240358b4f07ea0ddc7dd4097800e415c0278e59249a3f948818f4d0072008c00e80210136025c7f8848d0b7616bca8f85911d1240040358065022e15ec8e28a050002278c3c5822108961d5204bd057009e39649268fe50072007c00e8021234a37e421880f11ffa049c78880ed012e3ba40fe81ad280e17847fb851709de31142664097800e46946fc9057004200749268fe5009e39640788ffd024e3c44076843122063d3401c8119025e40040be895d1d1213a40ac809706ea1dd44ac931d1fba57ec000412f8b8e15ec24c873f0cb602ec4f84127830a04d4800846519ad026e29885271fe203c47fe407fa0ae013c72c924d1fca46940da807f1dd2076408c818502f240042ca8e89238a1e2c3ca90e50b2e1cfc73a407f836a039482b804f1cb249347f291031e9a00e400e8021234a37e40248ff101e23ff403f852320063fdc27781230ef2397c04d8fcb1e220b147de82190669048e8848799115240040be8cdf1d1103c6003924d1fca10c40349057009e39648818f4d007246946fc84f123ba125c3bc83811012400422e817d1d0608fc08b875a8093001c28680e51fca37e429585330a6214947fb900520063ff4837843301e247743ba87f91006133c34f93c305860f2c1d68fdd03de4e1c0d783750091047e8d281831bf24bec12d8e58823b182c306867e8203326c5af80db1601000e00d8129000503fe05e90df13a9000e00d80b10062000a06ac0b116d60e7458840bd86661c42059c7470e8a14d437c86fb21be10b410d8024806302c439d87470e8a00c486980190df61b2436c8085132610b410d815e810b1cf400d93470bb60212018c01b0202528c3a3873d0062176c30981a721bd02b60588af7073a2d52018c0830062085435680ad0436030405e8697010600c410a86ad015a086c4ea40ad817a02b401880b1003600b400e802b005e032c06a80d701b24f4c135835f20ae05c424680ff26661d14a0586ef24720f8400c8991016503fe0588992817b02c400d873b29da264c39d801b29da00c410a821b017a030627282d101cd02f6356893d0e8e182c00d873b29da00c410a821b01ce139405686ad0bbe1d1405a943f003222249268924815b00c4058801b268e381438a94ed043608540568745178a1b9cad38c4e8173093414240ad842a086c7028745016a1b9c34d40318062020a042c085073a0e845678ad515ae05745664085803653b439d866d0162021405883a702ce2cd459f866f1675) (q (ReplayFast.packedGroup 6 0xc3a294a32346048439e801b005a007401585d706be1cec91c8655030a052201dc4e517924bf410d803704f21cec32880190e7a20a42a58185268e079a01bc01b01ce5a2449f40099bd600241638de68067093403e40118df204f2006c52f007500161ed83d90036001427980b3015e006400884f316ea009c33c800c80230064396801b0b8e2a8c0a08563004e19e45b6839f0b1a4a5c80e91c302ea025a006ca9916da0e7c535400581e6004400283fb186a2c9c03f4005986a054405980af0036048c0198023000a10fc826800d0a0900160588005003100ce00c80af016630d40a880b1091e00160028cee802302c400d81a327e23a841fd8037002200d40198ded21a221ea019cc3519e60ccc2738ce880234fc40798c3501661cb41e78033022230d4011848f27e23a8405880c502120042019d3f1060e3a8407983fb186a02cc0578037204e3ddc0928c110f9a136435b8ded10f623dc0b7803320c104969f88c35022319fca7783f881e74fc41fd80af003600b400e968304a61a1c0798ea1185103ce05881ec816702bc05980f309e630b436988e481e702cc27980f307ee02bc1518e9b185903ce05984f302c102ce1fd93f1203e583405980f322f60e5a079c037015e0f3c81380b32c1a407c1fd81510162199ca0a83f3120d02ce9b18c35006e08040b58612815f02bc00d812901e502be05784dd2baa434c1fb93450da600e42728bd8815f1374396901f0d3900ee00d8cd909cd00de396801b015e18341ed8037007638141ec811d01661b643698a830d0e1a646c540b3815e181c9f884f3028202bc347860727e213cc5b183d9079e006c47380b280770f6401b80af0c1a00ec3a08111017a2b8201dc3db00761a1c00d823b0d1e02bc30383cf27e213cc5b18e6301670494013403b87b602bc30383cf003602cc9f884f3004e2db4066803b143a327c1cf89ea816700dc057860d0a76047436c87410166362a09ec7450e662ba201bc3d9040e0f6c1e7801b0252068c8be80af0c0e0fec9f888ed027a159414d815f029a181401b894306b1057e2b28b5d0dc616b4af48216827b006c0af8100815f4d8c27980af04c630b2057c3d907b602ba092cb6d027a0332057c0af28ea059a057c01b26c613cc3479137279e02bc0928a1d16da00ec1cf8ae682cf059c9b69363079e13cc00d8193197a2a6465f80cd1b5237120b3d363040d05868698c2c82bf2284755883f0e5a477ca2a8ea91db1056e5e6912b1651055678a81f308261054781414f83f2009a021c6ff0df2010a0a1c2611581029e3a280a70e09037630b867d0e5203743f588790286508ca52414380da42ca09ec39f1339049e09380e715c258d209dc1e105e205543dc80aa8267009c6668aa1234e0332097c9471541049e36b8e950e01047e1fe94d28203047c093874f0201049e0a880b1023e1d3c5f28723205e1cda08fc1510162047c9768199135d048e05881a2823f05440588cf3203e047c057892d0e6d047e1ec8c3526c6184460d811191c202fc4b74101949202fc0d88a60800f001c85740f1800e43ca076c00722090396003931c8193001c87040bb800e1d52055c0070191026e0038780812f3fc46af84a720010216088848c81035ca40c3407fa87e10b2036c01b009101ae395883d2861015e629929a809302c402b866d009e01245b68027048e064202bc73b009f02c4024812916e501261ce8026808f006c024804f049a20a453280570092011c0279543121643b44fe801900d601b40128109012202c41ce83a7166d01b602b804920ba1cf439d85af122101ae02b8315008e013c00c8049003623d45868ad1121619cc95988750f9227f4876902d156e02c470488f7266e41740484057808e013c00d805715a228ec0368ab701620934532806a80db006c0278a65009e006c02b8a3b008e2b4400c807f0ce64acc43a87c91f9d015e99b801900da417402b8ac30036013c532824d00fe011c080934708f63d0c0ae815a80af013c00d8049049a02c4532801900da01fc33992b310ea1f9c1b1834100ae44ac7a1847b266e02045ce405780ae417203fc06d00362c34023804f00362fbc5488249049a0e9c035c31b1e61011e024804717920ffc3a288bb0859011e024804f00d6025c04294a3084a0124027806b012e0214023852700fd025e024833300da01ac561804f00fe042c034407f80fe0f3c1ed9027009201b40358ac300321a2400d804f14ca093439e933b266e4d1c080809710e601a442291a5030650c432f8a00812f388465b8db31525021649f899313a901fe036801b009e093439e806b15860f3c0c29345178a2842036c829009101ae99b887a80d3006c0e9404f87b201244b3804f00d21b4413486c880d30f8450c93470092259c3de80190036021401484550d1205fc013404f8092013c034854701ca034c5a189a905ca141a034ca4300d61da4034406ba9aa38240d8888280d3348498d80e6809f0f6402740658df21cea02ec54d2a0648d2027c0490e7a1cec02786f90e8a1d0c10185db2969013e39e804910520064027805d01c21b2415b840d1c31013e39d804900ca232c15b933b0186290c058963d13524d1c02740658e7a0124414801900bb021473993470bb6013e00c8469009220a482e88f1234a2efc6338c5b275e31b2024ccaf0ea2) (ReplayFast.packedGroup 6 0x25c01940ad812e02b2049c0970125004e04b801282ff025c6614179812e33220bac097164505be04b908a82db025c482416b812e26120b4c097194d059604b8b0682c3025c57b415f812e31e20aec097158d056604b8ac082a3025c550414f812e23a20a3c097199d051604b8b72827f025c5cb4125812e295a091c097165d046e04b8a408233025c4df4115812e022c34583f312550406456829481e3285c50540ed976a338407340c994ba094204dc5070ac2140a04cc5f5000901de00d88e7049a01b499b905d00ee327c65e847b1e8501de99b905d0052006c4738027049a01b422a807706ea1cf47a0800708d202442748185234a060c0be8ef51ba238c40ac8e7080ef1154344801b004e01b403b81cf031d01de00d80271496037454d407594c229e459c40739b424e7a023c451003101068f98147079e343201ec5891a95001e00380190d1211240b287c500e64364123806d008200f40918f4f0df205b434b86571421010603681df019239c201ec06d048e010400c868908920594450804721b2345c7f38f43094e3d2401e80991ba201dc03a8975000e026c73881251e2e38c4840858b1a96145c21c8f44813701b412390d91a2e3f9c7a184a71e9201dc03a81771a1e38c204cc0590a02458c09f8469295a31aa01ec06d048e006486c8d171fce3d0c2538f4900ee01d44ba800700821a2423c8477007a39c40bb8e310132032404d877721c6397c6e8850122c64f7423440c980da078c0f081dd1e963cfc75a808b01924af204cc06d0032436468b8fe71e86129c7a481771c6201dc4ba81191d6a022c95e809903c607847a58f3f01930e3c38b8a108133026c3bb8e5f1ba207448b1403da1b23f9c0368975048e3d0c224836103be16842d1859f01363d2c4108777007a04541a48117023615e478b8e311d6a133c04c858b2c5607341938df4807b03b407883430c365122003c0190d1211240b2881b0f8a01cc12380410a6e01b40038ef5021e04042e381810dde05ec2ee84bf098a38c47a78e7108d22d9403b851f022e13ec7a284350246032423d85a10b3e3d2c8da803d0dd616f49c640c98192339c0ed8eb505c2072c10e412380da0bcc17e829c820301b4123801921b23f9c0a2815e800f001c123806d1de9001e039869d0df21bfc37586990c763f9c00c86890892059440d824721b214dc0368101097e131403b815f02f6177c7a78f31142239c42c3851f05e6194c0b3961706823cfc1f886c7000d04067f390d9003201b40a240478202011a039c24700321a240368f4c80830064123845300da3d04123804121b201b468b4041848e006434484e908a618e4439881d0082053c43888a510ea1f9c3e4806d02a2129c81a816100e60a740918f310dfe152a091c2571eaa3cec23485dd1d423d84334812280e7091c00c868900da3d34123801908a601b47a0831500e613a48e7816902ba28420b4c16109d211a42c3827f048e006434484530c7221d43f3806d06c60d0400081678ca61c7a0b0c01902a2129c123815f80da3d220a8c019048e1a2427484530c7221cc40e8041029e01b47a1414f8a6e006423a95f51fce053c2604041848e006434484530c7221cc40e8151048e0064229806d1e8243640d8804082a313a429b801908ea054426084bf0b8e053c234820b252d053e7aa93050cb2053c7994041848e00642298361049a01b47a0824706c2093400c868909d2114c020815f0a6e11a412380190d12114c31c8873105e3a2c85d804701fa274427c8a5282bf152c348815e8083091c00c868908a613a41b0824d02a200640b086991eaa3d640208f5e82c301b486784691e81057eacf88bc82bb2b24136415180da413c7a0414f84fe3c820a2c19f1a2d03be7ea8fc1083a3c4a059c0e714de2f52057c021003e008c057835f0aea1c7a057c021004618b2023c0ef0165001600280471955001600280af1961035629c8018800b32ac023800517da1d3c658400581aa001465840d58036054406a80b1079e1cf42e393470032286401480cd243a32aa06ac14f19621d340a780d51976051465940d5800a05740a78cb507b2053c54b8b6b0492006c06a8bcd0fc621c400c868901fa3eb463787631971057600d814f000a2c420a8c0471615053e9a393370032006c0138a1916d200a464c8343026e068442387e700da0d920a6c27500010506085905e8253042c0ce4125aafe49bc72f41238c8e3322090c4a30031044603684d505390436086821c81e7060c0c291a51b4503160368029003202fc062868908aa03cc5179337142a20a40ae8a2c81e7006c0bf8b16818b115400d8b170d0205fc51040bf999a025e3968005017e51b405f80b3012e0404450886d0d1e0014396801b1c4203061239450817f0014524820f0036001461c80af028a040445087df017e091c0a740bf800a1cb424594528167001452440af87c200144a380bf1491025e00283b880ff1b04673407d980e09ba01dc71d1a9a5a04a8b4037879e006401d81350e7a00dc95d801b268e06140bd846911e20f64058824d1586021a01dc0370e764d8c9a2874317921a5c10d8ae0806f2f24272803b0e864d8c3a386e525fa086c01b403b89ca2f2439e803b00fa4e3c13585a9005a086c9a380c10d7501f658e873a80771cf401d83fb06ad00ee5e4803b21a6)))) (q (q (ReplayFast.packedGroup 6 0x6942fb8091220600ea048c2e9014a2e3203cc3d900f20ca437e901680f300942a4804107b2006c1f087310072023402b8ac30e761be43a190170c1a431406b807905d2029427e8b8d24c2328203cc01b22064fa40b8803b0aca08ac064403b80364f140c34025804a02347e8803900ba2e84564810b020a0ba41ec8d2b202e1be46274025807600e400d809700e6009201dc0570072006c1f085650ce24984ace85f700763132012c4690032025c02b801b004a264412793e905ce062492d80912206445403c80cf07c24e4492240918122408c1f081aa812f4a143828329202d01e6020801b27d2093c4c88469003200e488192e307b244541f08beb00f200c4056409191e23834001402588d200640468fd107b2024404491a511e2000c5f5802517925c740c383e1102d02461ec804105d20ca445d9016811b015c0208fd10072006c0468665282a095411a88590ae615c42b2856b1026008411482b101221d143a3860d1d0a4e4405983e102a60b7c4b28471012e00c400c88f1020e02b65458bbf00d727cc4fc89c313ea01ac4fd4097811a290c04b409180ae19942b2825510b20ac411480210ae250541ec901701220b5c16f846f0a16025e37c95f28123015c332825510b20ac41ec90170e824adc2b881890bf1015e7e886d11196098c364860d00ae253c98c86b301660c2c8128beb07b2578a02bc2630c1a1b244658fd10e32015c05980972bad015e131860d0d921f04048933b00ae017404bc3d917d5024621292d680af006c12687c100ae1b44040c3e7142101fe124912b0fc61f7444287ed068a03da02bc0391f8d010600d817f0082239c1ec80c0808305fc01c817900821f8c438867b256501060bf803902f2185c00d8057017e01fc0a1815902ba01b433a8729069618cc88d945110d60f6402087e910ee05941c3859f0c9901fe0bf806d172a01fa02bc03902f2015c33a806d2c3a01fe895812280af00e40bc86170036050c0ac815d00da19d4394834b039218cc088911b28a203d443583d90fd21fb443b811b04220e1c5d5864d1e0e167c03f403980361b4c9b690d30102025c04883f707f6006408e882902fe093447381250cda00e4020967b017e00149fc86191c4221ac439887510fe20bc3f3805708a6132c76f8f3709ee05d416480fd0319015e0b080ad02b500e601c86d3012e1c1201cc11d21a602441fb86451052006cb38803909ca0fec040936d145246241ed8b6700763f0c5c985df18a6015c0c395c52491049636980970e0504761ec80918da60204869936d0122580431185e523e638b2048c0810da6025c04887030d221c149b69503020a00641e9801b29da05fc2938e27023a08ec17481b10cca505415a411d827251444cd80cc8123025c3698091023a1c1c3488be2823b024406c80cb01021532048c0970da60204869936d01221c14087cac92311024600c801b105253b4473817f0102093404b90d326da1b4c0488135021e1a247a6410f803653b400c8a110ca61964b0b841f087600f48208fb1030d024600c8707012219645084097862a00e49b686d30032043c04b967b023a182c5218829024a19142458b52824b020400d817f29da239c05f813908a64bdc43a87db0fce5144097912b05a603341ea9482812f0014869936d021e1c5c04085ff0da61c043de866d02fe025cb1e9607017e04949b2886b215605a2092c01b02fe0064040803908a605840569255027e254c09c4097821e1ef40bf936d007219fc04b8612821f020436980cb01b21534380869102d502068698081060a043c01c936d024a06c40a280d90a5a25920a2ca432816184a092d0d301020c14087936d0da610944fe948f024a59ec1f58ea7077a578c2da86a2824b20a400d90d301020c1421288e7049a043ca478335021253b400c87d50121043604b817e81031b4c381869102fe00e4382854721a615249b6801b0102348429d89911c0a17ac309893f012d020636987030d2200e4382854721a615245378ea7017e05fc336810f00360ff4a6a94ed0102440c00482e90236495409240818da61c0c3488e0921a6006c18780d700721c142a3854914de043c0e9810d03620ba415a824f27d22e2c040410fa1a600e436980890f7a469408787051a4213f4187830b2c0222fc05f410fa1a60c1417284252279025e00d9451012e09240d8812e812f514cb1e8097021e27bc364826304ca122c2278c2102961a64adb88cc821f02fca29809729aa397400d9451003253b4344961d269605141a084052542434c117826c812f006ca289453019a025c05f89ef0d920f9408787f123c20a840a5410f80361f84a76912a812f0334087800500365144a2980190c3205bc0bc90d307ca025c3f887e110d2367ca0b863702621b54a0e4097803651440668345137254eca418097025d05be00d9451068a006433994ed2695043e00d945128a600648f9967b0c0e1ab405f86bd0da6043c1f28179019a51f4339886b1ee61fb4263912d03264cd2087c0bf003651441ea8015133205bca414097836a025a086c3d903ea043c1f0810c821f0f841ec83d303ea4ccc10e8cfb12ae043c38680a6831f3dcc2658138831715a41ac405f8042387c02f850a82df05bc498941c83034d740bc416982d23bac0af4097812e07020a1c097028504ce04b81328067) (q (ReplayFast.packedGroup 6 0x98c3648b670032382461b81050a4e421408786ff091602c4368866d0072006c4a782e92442065c38c823b2646503402d80370b2600b201bc7191716058c2c0403384c6232c368933b014e0b5c2969220805b226c01689d31376289c22b8d8c805b11a400c80b1000201bc0264011802200ae1e98002803f006403688f080230044009c00b00721a62008c3d30162002c01c8019036241749a3873d003e11a4008902701d6138c47891a501e62efc4fb401183624d1c00f84690072417400c80b11fa2004400e80cb0a9a415c478401183624d1c00f84690072417400c80b100260044082925f11e10046009802b1fa2002c1e9801103624d1c00f84690072417400c8e09016200b408586f9006651ac01b932321ee22fa01bce0b05d2107ca0a814c8067006c01a824f10b20ba2016c013019e00ac9a384690e7a00641e98e09016200e400d88f1014e05f451987410fee138401a824f1c3d007e0d89347001614ec021801f1fa200ac00980a70142017c2858c5923f5007e00593470a76010c70480390c621d2400f80a105ca2d0a00fc96513520faa008c0bf197e4d1c062400b8e7627bc00f8003016202fc0bf803300160044066807f025d004600f8003016227bc0198011005a2c9a005c01b00160f6ca28400b803600cc00f89ef02ea057412a800b000a00e48138119032a19ec76a403380360f64a28801f000602c41ec89ef017e05fc00d803902f200643398247006500b64f7802d003e000c1ec80b10072006c39d817902fe02fc33a80cd24aa5142019c0cd24865142016c73b0036007c18a80030162239c099400b803e000c704803900363f4400585651c0a004c067803311ee0cc40164033803e000c0058e0508b200e40c58013019e38246c5856500660f84384967d0a6e131c00c934702be06040bf4033803e000c704800b0aca00e4af4801b150657ca016d5e90171004e7e88e0901d9004600d80bf02fe053c490807f02d9002e00f800313de02c400d800b0362004c39d868b124202fc0bf925502d9002e008801f000600e400d802d2cf62d5c773856b0d7a1bf4093810b049a002a016c0130d16022400f89ef04aa004400d824d005a031c39d814e805b1bf402a40138022007c0018fd11c1200e4708802d0e8e18346908013024d00b600f80031c1200e42068bb51a42004e08580192bea11a46fd8c0e8023007c00189ef1fa2382401c87010e1200cc00986070c1a049c47b8103002253bcaf49697004200d4742906112ca11c2008c01b003e000c384802d00663f44009860d1c120042009c01f0006006c01689ef26c61cec0094033803e000c4f7802d04aa1c24380803326c6550a019c0b10e821cec08a402d8e121c0400f80031c1200e4015808b005a023c13685f90bf61d04a7b402b86623f445da8ce11485007e1e9801e804b4ccc0cd401f80720f3c00d80950e7619ec019401191ee02e2006c1ad207204ac84f4003807600ac006800316b6006c01c8025002202bc03e8aed003e006482e90570df238a400d803680574cdc0204025a68e010200fc00d01850046006800313c10036020873d0bba00e4561811f268a006c01283db00760064008800d01a6038c4d486d72c7a48d4a51853116864a1497e803f0a0a4694054802b003e5ca201fc01b249a570c6a58b651f3100369a2802500760044001811f003604f4368800d0df603fc1ff8ae912ca140c04e8037ab8611ba008c547002100961ed80410e76000c0209027007e0f6468684e30036009401b873d00720f9c03986f900af469423480190bb6060c032403f804a01042348019006e00e4561873d0006006c1ec8d0d0e76176c075905d0e0a00ac21697290e8207fcae6909900c50096020832f06661cec90d84250e89000e020873d004a3f4403480030e8a5a1401f867f25ad00fe012801b049a00e45618003007e0202015c24d010d000e02085dd00821cec0128041003600e402b803f00ba496c1268ac30db201a47e8802b01ce11a482e8019011a1be437d806b040a23c451a800306f61d04ae692bd0bf901ae56191a500f62e342fa8741006200040048bbf035229f2034c057007e0174811860d0bf10196545806b00da2efa02ec01b19b20622015c041007e11a40128039003600b400e802b01965a14773835f1f22017400c9057006223c201fd40b00f20104032804100f21524485803f003600941f1808d00ae1d0c5d9824d00e2006c1f184f5012201a40c2873c8123006c30683e301224af419393790a1249340c3409183b2487c034407183a201c40518ca0807f02d401f4079804a023402b8fd10072006c61480790e0a1b64561824d01220f6c05a80cf012e28fc04e842d171a1d0493085f6812f01e438280411852024405a80cf0e7a00e41ed85a522fa009400d824d15861b64046805710ba381c04b92610bee1d0405e4097819e57345c6807b1de50246012801b049a00e45618c29011a0f8c0488bc9204640845c695630146142a048c01b004a0f8c02080790e0a1b6461480571fa2039c60590c9013e570c4b28e85042652b46a593bc80f330a47e881e500761bec09e901680771cec0204025804a01041ec801b011a015c7e8803900f230a404b8ac30db222ec01d80e7181602844b2885d05d23a149f4822b168900ee1f080cf179219c4811971d0c1a) (ReplayFast.packedGroup 6 0x1d46a8404780da035403c804700960c6c7d9409581de3ecc20b8f0a808f011c014409380a2044a048cd0b02423c32008c045254e01ba005c0112691001e003800a801f003c005405380a6002a039c01100e502360088c54811700444eb408380222e9203fc0111e3101c600895b480df0044a1340698bb6002a032c01117c901460088336809700445fc4045802201ba011d4f32d19008600880830046008405b8fea8043002c010802301a6440c01585dd003611d4b2d80708047002c011800100ce008401585db0bba006cb2d824f049a3f8c24682c51fd60524218817d030646940c280511d0e395c6fb8f0f04a2045c025926d043e01a2011c00b004200ac2ee8023001622b400d873b0cb2596c0a4402380161cec113869680433d1c00d88e71e8e00ac16280211f72008c6fb8045051635640be8183030a3a1c72b8f0f037a077c9294023a34a22aa010c0211bee004400181e513ad008600582c51e8e00ac2ed804500fe20a4198832900ca05f40c18185249e415c7438e571e1e3f8c0108023022e49b413684910eea00047f5843101c90196005802b0bb617740e1800104da00d447f806480ff002c1628f470056176c2ee807f1ab20a4c0e18ffd00021a5c32c865700e20f4c16b805280ff0044015817d0306061478c95b51d0e395c787830506fe49c203bcf0d1a160174785406b8bba002a02fc8c3267101360368c6902e500567a18f4100ba345a008c3db002a01fc0188029079e03340018a23143a31a4008401580da0f3c0668015001600c4014800300fe1cf42e3812d05021124634804718e201dc01bc04d00be01aa00ac3d900160f3c06683db0e76000c01b807f19822a6400a8cbe806f01fc1a2866d006200dc06240878016000c9a74081a34a53f203fc3d7004d01f667681211ca901ee0908d1680f3035454f406b98ea152a032c4910291013e39d800a80634d1c005402b8e7a002e001814700ca006c013800b017e05fc341802a8017006c027800b07b20194005820f068a05440bf8e7702f25834018406580d6033202cd4a31169014eb16800f905223fc5b2873b07ba0f841ec965b2c56019402c8053001e20a403c82e9058603440708171232101e619e81711132061a032c46f2b861a44007402580ca30940908fef1dc2178c7f4400f8e7a171c39d866d266e11a403c800f00f62d34012400f801e388cb0586db009a1d1420688b4804b0f4c39e85c70e7619b499b8b65089202c403d84392546352c237802107b20f840379427135221649b282e910e6009419e88450356368c4ed875101e101ee23483d316ca1124a7d809b0876360c00283d900de509c9b28873108a22e4014407988d20f4c5b2801b09f6140486c83e107b258ac7ff80791c460ba403e927d10b1001e234873b1f52356c99b972d003601ec60a806f000e50ba03ec4390a0e5cb488684370e7601ec312802f030e0e343358157142101ee8da905a80f3006c1279347147101de026850280eb3f5402e8fd680e70edc4ed40719fc6356402e8fea80df000c632406b879e002a032c0651fe901a605d877480cb3fec2f18ee480c7149c45a405f8dc201043a1401988f2006202ec49d0031016e2f0857480af178486a40058bf6001202ac5fd0009013626d8004808717b400240418c16001201ec5f1000900ee2f78004806f01b41f840318dd6024a016c003182100ae0369254802b01b461d401380062a72008c06d2549003621d803c8017514c001c01301f6000c1f085770026006401c80768007000c01580391586083c5b680db1979000e00c802b0006003400a803b002200e400d802d006200dc0058bd301ba2cc201bca7d01ba2912005c01b00720044015803b0006003400a802d0062091c036800b0cda364c18d87c5053a2d441308c7280632b2c5798ab1177228da016c0190056004400d803b001619b4013845300da091c07e863910ea1f9c1b1871300ea292c49789c8801b004c01c81b90072004c01580030062102402086d1001a006c3a080df00161bec37c8011158600b402185dd03a6014c8fd83c700da00da021c019049a239c10285dd221e061428280568083004c0158003006210243a1804101b24cdc309404180261d0c008802b000600c4203840900764cdc5d89233168500c63a386c9008200ac001800b00721d1435e86f90086033c72e81f700aa01f4026800b0df61be40088039003600c482e873d049a000403388e729ba3bd479f8f471e623d0c07980f90a2204ea02ac00b0df21af49a3804d800a004400d803b001619b405f817f11ce063c24a8f728087528c309933700760432020c03903fa1b24006403b80560f3c001402b801600e401d86fb00820fec34c873d085a05ec01540418022006c20c403b803600443a2840527e20f8a01bc24d221e00ce0798009134900b601c800b0e7a1a62015ce09007228ca008c039002200ac0d880332bea00443688263119600ac0058033008600fc0d886c916ce122c016803718a200ec358961a807f1c64611403b802200ac131802d05b600cc465800b00861b2408781c6806f004436488cb005600cc13185270016010c842810f0da200dc359902523ee061a01bc02d002200ac01988cb0016010c0d8826316ce382424580390e321ac4b3e95e9185d00b6008802b0066232c00580430362))) (q (ReplayFast.packedGroup 5 0x23c06580d9122a154c5df895a800300ac034804f0016006c00b840b002a41740db86510cb2121c22091f7176a093c00c8001026200240cd8109030d00260158069002e005482e804f0cb206dc220800b0ca247dc01a840b090e2ed400d824f003241cc0358003005a2f440044035801610145db804a805b013c0158069002a417432c81b700362f7200cc003234a022c5084001805601a400a905d009e06dc005801b049e02c432c800100060064028804d0306284200cc02b00d2005482e804f036e121c00580170036093c0358bb50162196400084410ca247dc00c819b0212061c1f092da803300d400d804d05d25a9c96d4015810e002c0588019029210840018017080a00ac00d801502ee05ec016824d07c249641738da300e500b60058017003202c40a48421002a009e1c78a10802b002c00180b10292152c202801b004e00b400a88e70047013c0238003005601ac00d83e11c460234025818700460ba2016c01b10b60932013c04f008e002c00180b1029200ac035801b0a4650fc0c394f3004e09341f093c4804f00ac034800b081a02c40a48523004e000cb2b802d0029009eb0588b5004d00b600d800b080a012c17488e68033002c00b802b009e000c01b817d234a017c04380550a16002c202802b00d6013c001800900962334b0586db071200fc0b34017805601a4027800b01621d145f38017003205240be83972aaa433474f40198e8e00ac034800303d25cb403180270059005e0158069009e1d145f394a300d6000c00580b106ea49cc32b86db000253dc3a48725072e199403380e702fa05ec074814900ee01d421082fb03c2017403283ef002e1ff46aa80190155017600580b1005601a4027874517ce01d403b8155082e025402e8d4080c3013c0058c19008f2b64005401f805601ac00580b10036007cb2d8f42802f005c00580b1000209fc00d82d50a96154c5088105049e596c0f58046802f002c058800104fe006c0418a112cb63ecc00b805d004214947da400985d2002202fc07100fe0c141cb4055801600ac00d824f0201013600580b11c9609d4718404b801650541ca897b072d012600580210162024402481211aba59446724049801602c47f796511be500960128054807305f401540378006025a013c003006e152a005c0870072009c1f0801b0092014412688e700163cc4030804a8017006c0248051049a239c0058f30808f3ed402e8fb28013152c010806d008e002453d4027805601ac03680870056171c027866d00d2009c107804d00522db402f8c9e809b013401440278072006c03c8026812f04a40a0874280f300a409b807280eb) (q (ReplayFast.packedGroup 4 0x2c401591ff001a1d0cb0595f7044600649f1800f0872005c0038951249e020401940078002021cb05800b006223fc027874304464f8c00784390036596c0098009000602c401280070842008a00bc0150026000c00580b100560614a1f8024801f005400980310002000c00580b10056381ca9385cf004a50fc0c3400d800200548ff80310016101420680610036596c043800301621d0445a9617001a10ec02185cf24d6061c00791b50042239c03d801e802b00040188b650056528c00a860f23d614d40208087002e0184b0b843b00b5005e000803101a6493400180830036596c0058027294500560278003177a1d0a009c00100622d94224801d002626a40208099244a155c022804f0cda000c01585c700de16f40144013a04600040188b650016005c00994690355004e00b800100622d9400e902311fe0f541f0802d01321c6400a86b9002500b6000803108d2408c00480172aee039c04f83e10006325c21c85cf0396024a00bc00100622d9400e803b002d0076811805707aa576200bc001204600c45b2804f001600f400b8087002a194c39281aa802f00c401e800120462d940278003001626acae38697002b0004018846907c20024001800b24e6001caa980e680130004015801d005e01ac23740018006002c05880010112) (ReplayFast.packedGroup 3 0x8449009e19b4001800b005600c447f8013002a001cb8e8087002e00243a3874529ee16c445a86bd0db6001426380108013002400784210042000401884690006002c04392730116014400a819b11fe001c00b8725001a00ac0bb84e9009e02c41c5910d010a233403e88590362014c3a08048801f000401888ff000e005c007800d1421005e027800b04460e3c3a2400f8016001cb8e8013000200c45b288ff001200ac5a48b450e3a0e2c00287470b620162006c039000f000401888ff009e002c003874504460e5a003c02b00d200540058405010e49cc018801b0002596c00988ff009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39986 : (runProg 6 (evenMask 217) (s39986,get4 s39986 0) p39986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h48 h64 h76 h84 h92 h94 h100 h112 h114 h123 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u30 := (R u94 Z1500 94)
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
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s39986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,(R Z7764 u92 92),(R u1 Z3 1)⟩,⟨(R u71 Z749 71),Z5013,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1590,(R Z5640 u114 114),Z1590,Z1590⟩,⟨(R Z2423 u48 48),Z7015,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z977 20),(R (R Z5270 u48 48) u112 112),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1789,(R (R Z5754 u48 48) u112 112),Z1789,Z1789⟩,⟨Z2678,Z7246,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z362 71),Z4298,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),Z5382,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1963,(R Z6769 u92 92),Z1963,Z1963⟩,⟨(R (R Z2925 u118 118) u128 128),Z7436,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4666 u48 48) u112 112),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1361,Z5519,Z1361,Z1361⟩,⟨(R Z2160 u58 58),Z6884,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3384,(R Z7590 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3663,Z7825,(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z5038 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u64 Z1625 64),(R Z5667 u100 100),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 Z2525 57),Z7070,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z289,Z3859,Z289,Z289⟩,⟨Z1023,(R (R Z5296 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1824,(R (R Z5797 u48 48) u112 112),Z1824,Z1824⟩,⟨Z2735,Z7293,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4396 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1197,Z5408,Z1197,Z1197⟩,⟨(R u7 Z1997 7),Z6804,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7493,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z632,Z4926,Z632,Z632⟩,⟨(R u20 Z1399 20),Z5557,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2207,Z6900,Z2207,Z2207⟩,⟨Z3441,Z7624,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z869,Z5206,Z869,Z869⟩,⟨(R u65 Z1700 65),(R (R (R Z5689 u48 48) u100 100) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2620,Z7102,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z310 7),Z4062,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1074,Z5325,Z1074,Z1074⟩,⟨Z1841,(R (R (R Z5840 u48 48) u112 112) u114 114),Z1841,Z1841⟩,⟨Z2837,Z7327,Z2837,Z2837⟩⟩,⟨⟨(R u76 Z469 76),Z4464,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1235,Z5441,Z1235,Z1235⟩,⟨(R Z2054 u48 48),(R Z6829 u92 92),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u127 Z3257 127),(R Z7523 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4953,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u94 Z1478 94),(R (R (R Z5591 u48 48) u100 100) u112 112),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2239 u123 123),Z6933,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3503,Z7697,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,⟨(R u20 Z926 20),(R (R Z5240 u48 48) u112 112),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1737,Z5713,Z1737,Z1737⟩,⟨Z2658,Z7165,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4228 u48 48) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 Z1113 94),(R Z5354 u100 100),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z1920,Z6716,Z1920,Z1920⟩,⟨(R u127 Z2865 127),(R Z7355 u92 92),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z519,Z4570,Z519,Z519⟩,⟨Z1288,(R (R Z5474 u48 48) u112 112),Z1288,Z1288⟩,⟨(R u57 Z2102 57),(R Z6847 u92 92),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3326,Z7566,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z713 7),(R Z4991 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5614,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,⟨Z3566,(R Z7742 u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z7780,(R u1 Z7 1)⟩,⟨(R Z779 u12 12),Z5017,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1595 127),(R Z5653 u100 100),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2440,Z7051,Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z981 20),Z5275,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1805,(R (R Z5770 u48 48) u112 112),Z1805,Z1805⟩,⟨(R u20 Z2682 20),(R Z7255 u92 92),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4322 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R (R Z5390 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6782,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7444 u92 92),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4676 u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1378,(R (R (R Z5525 u48 48) u100 100) u112 112),Z1378,Z1378⟩,⟨Z2171,Z6888,Z2171,Z2171⟩,⟨Z3390,(R Z7594 u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,Z7851,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z5043 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R Z5672 u100 100),Z1640,Z1640⟩,⟨(R u121 Z2550 121),Z7074,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨Z1044,Z5303,Z1044,Z1044⟩,⟨Z1828,Z5814,Z1828,Z1828⟩,⟨(R Z2745 u61 61),Z7298,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z428 65),Z4411,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5420,Z1212,Z1212⟩,⟨(R u71 Z2013 71),(R Z6808 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z7499,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z644,Z4932,Z644,Z644⟩,⟨(R u20 Z1409 20),(R (R Z5567 u48 48) u112 112),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2216,Z6915,Z2216,Z2216⟩,⟨Z3447,(R Z7643 u92 92),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z882,Z5213,Z882,Z882⟩,⟨Z1712,(R (R Z5694 u100 100) u114 114),Z1712,Z1712⟩,⟨Z2634,(R Z7108 u92 92),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z317 7),Z4071,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5340 u100 100),Z1079,Z1079⟩,⟨Z1873,(R (R Z5845 u48 48) u112 112),Z1873,Z1873⟩,⟨(R Z2849 u63 63),Z7335,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4475 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1245 57),(R (R Z5448 u100 100) u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2072,Z6834,Z2072,Z2072⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7527 u92 92),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z680,(R (R Z4959 u48 48) u112 112),Z680,Z680⟩,⟨Z1485,(R Z5595 u100 100),Z1485,Z1485⟩,⟨Z2244,Z6938,Z2244,Z2244⟩,⟨Z3515,Z7707,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3763,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z961,Z5244,Z961,Z961⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5718 u48 48) u112 112),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2664 u123 123),Z7179,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z334,Z4248,Z334,Z334⟩,⟨(R Z1125 u118 118),(R Z5358 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1924,Z6733,Z1924,Z1924⟩,⟨Z2874,(R Z7360 u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u76 Z526 76),(R Z4627 u114 114),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5481 u48 48) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u121 Z2119 121),Z6859,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,Z7573,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4996 u100 100) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1564,Z5622,Z1564,Z1564⟩,⟨(R (R Z2319 u46 46) u61 61),Z6987,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3572,(R Z7748 u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3644,Z7801,(R u1 Z14 1)⟩,⟨(R (R Z784 u12 12) u48 48),(R (R Z5022 u48 48) u112 112),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1606,(R Z5658 u100 100),Z1606,Z1606⟩,⟨(R u127 Z2446 127),Z7057,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R u20 Z985 20),Z5287,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z1815 u100 100),(R Z5775 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2697,Z7265,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4342 u48 48) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5395,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1984 7),Z6788,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z7451 u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z4684 u114 114),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5529 u100 100),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R Z2186 u122 122),Z6892,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3417,Z7603,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z5052,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R (R (R Z5680 u48 48) u100 100) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7085 u92 92),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z298,Z3887,Z298,Z298⟩,⟨Z1050,Z5316,Z1050,Z1050⟩,⟨Z1832,(R (R Z5821 u48 48) u112 112),Z1832,Z1832⟩,⟨Z2764,Z7307,Z2764,Z2764⟩⟩,⟨⟨Z440,Z4430,Z440,Z440⟩,⟨Z1224,Z5432,Z1224,Z1224⟩,⟨(R u71 Z2021 71),Z6812,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u64 Z3088 64),(R Z7512 u92 92),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨Z650,Z4939,Z650,Z650⟩,⟨Z1461,(R Z5575 u114 114),Z1461,Z1461⟩,⟨Z2222,(R Z6922 u92 92),Z2222,Z2222⟩,⟨Z3456,Z7665,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3727,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z5219,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1723,(R Z5699 u100 100),Z1723,Z1723⟩,⟨Z2642,Z7126,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5344,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1897,(R Z5854 u114 114),Z1897,Z1897⟩,⟨(R u127 Z2853 127),Z7339,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z486,(R (R (R Z4487 u48 48) u100 100) u112 112),Z486,Z486⟩,⟨(R u121 Z1270 121),(R (R Z5457 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2080 u112 112),(R Z6839 u92 92),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7539,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R u94 Z686 94),Z4964,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5602 u114 114),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6949 u92 92),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3524,Z7718,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3780,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R Z5251 u48 48) u100 100) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1763 u114 114),(R (R (R Z5732 u48 48) u112 112) u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2668,(R Z7205 u92 92),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z338 7),(R Z4266 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R (R Z5366 u48 48) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z6741,Z1937,Z1937⟩,⟨(R u64 Z2886 64),Z7398,(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨Z545,(R (R Z4654 u48 48) u112 112),Z545,Z545⟩,⟨(R u94 Z1331 94),(R (R Z5491 u48 48) u112 112),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u121 Z2126 121),Z6865,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,Z7581,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z733 71),(R Z5000 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1579 u63 63),Z5629,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2336,(R Z6993 u92 92),Z2336,Z2336⟩,⟨Z3593,(R Z7752 u92 92),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7813,(R u1 Z18 1)⟩,⟨(R u76 Z796 76),(R (R Z5029 u48 48) u112 112),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u64 Z1615 64),(R Z5663 u100 100),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2512 57),Z7061,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z270,Z3840,Z270,Z270⟩,⟨(R u20 Z989 20),(R (R (R Z5292 u48 48) u112 112) u114 114),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1820,(R (R Z5789 u48 48) u112 112),Z1820,Z1820⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7281,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4347 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,(R (R Z5400 u48 48) u112 112),Z1191,Z1191⟩,⟨(R u7 Z1992 7),Z6798,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7463,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z621,Z4922,Z621,Z621⟩,⟨(R Z1393 u123 123),(R (R Z5544 u48 48) u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2194,Z6896,Z2194,Z2194⟩,⟨Z3425,Z7608,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨Z859,Z5198,Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5684 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7096,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z305 7),Z3939,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1064,(R (R Z5320 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1836,Z5833,Z1836,Z1836⟩,⟨(R (R Z2770 u118 118) u125 125),Z7318,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4442 u48 48) u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1231 u84 84),(R (R Z5436 u48 48) u112 112),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2042,Z6817,Z2042,Z2042⟩,⟨(R (R (R Z3118 u122 122) u123 123) u128 128),Z7518,(R (R (R Z3118 u122 122) u123 123) u128 128),(R (R (R Z3118 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z654,(R Z4946 u114 114),Z654,Z654⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5587 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2230,Z6926,Z2230,Z2230⟩,⟨Z3472,(R Z7692 u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z918 20),(R Z5235 u100 100),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1731,(R Z5705 u100 100),Z1731,Z1731⟩,⟨Z2649,(R Z7135 u92 92),Z2649,Z2649⟩⟩,⟨⟨(R u71 Z326 71),Z4192,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,Z5348,Z1105,Z1105⟩,⟨Z1903,Z5864,Z1903,Z1903⟩,⟨(R u127 Z2860 127),Z7345,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4508 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),(R (R Z5466 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2086 57),(R Z6843 u92 92),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,Z7550,Z3319,Z3319⟩⟩,⟨⟨(R Z700 u110 110),Z4981,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5609,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u76 Z2272 76),Z6965,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3531,(R Z7736 u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3786,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z973 20),Z5258,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1770,(R (R Z5736 u48 48) u112 112),Z1770,Z1770⟩,⟨Z2674,(R Z7217 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4287 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R (R Z5375 u48 48) u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6759,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2910,Z7412,Z2910,Z2910⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z4660 u48 48) u112 112),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1347,(R Z5509 u100 100),Z1347,Z1347⟩,⟨Z2145,Z6877,Z2145,Z2145⟩,⟨Z3375,Z7586,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),(R Z5006 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1585,(R (R Z5635 u48 48) u112 112),Z1585,Z1585⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6999 u92 92),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3606,(R Z7759 u92 92),Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3620,(R Z7766 u92 92),(R u1 Z4 1)⟩,⟨(R u71 Z751 71),(R (R Z5014 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1591,(R Z5641 u114 114),Z1591,Z1591⟩,⟨(R (R Z2425 u48 48) u63 63),Z7032,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z978 20),(R Z5271 u114 114),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1790,Z5765,Z1790,Z1790⟩,⟨(R u20 Z2679 20),(R Z7249 u92 92),(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z363 71),Z4303,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),(R (R Z5383 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6774,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7437,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4667 u48 48) u112 112),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1363,(R Z5521 u100 100),Z1363,Z1363⟩,⟨(R (R Z2161 u46 46) u58 58),Z6885,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3385,(R Z7591 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3665,Z7828,(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R Z5039 u48 48) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u64 Z1626 64),(R Z5668 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 Z2544 121),Z7071,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z291,Z3861,Z291,Z291⟩,⟨Z1025,(R Z5298 u114 114),Z1025,Z1025⟩,⟨Z1825,(R (R Z5798 u48 48) u112 112),Z1825,Z1825⟩,⟨(R (R Z2740 u54 54) u61 61),Z7294,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4399 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u20 Z1200 20),Z5413,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u71 Z2007 71),Z6805,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),Z7494,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z635,Z4927,Z635,Z635⟩,⟨Z1401,(R (R Z5559 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2209,Z6901,Z2209,Z2209⟩,⟨Z3443,(R Z7633 u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3712,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z875 20),(R Z5210 u100 100),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u65 Z1701 65),(R (R (R Z5690 u48 48) u100 100) u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2623,Z7105,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z314 7),Z4064,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1075,(R Z5328 u100 100),Z1075,Z1075⟩,⟨Z1842,(R (R (R Z5841 u48 48) u112 112) u114 114),Z1842,Z1842⟩,⟨Z2838,Z7332,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z470 76),(R Z4469 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1239 57),(R Z5444 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u48 48),Z6831,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z7524 u92 92),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4955,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1479 94),(R (R Z5592 u100 100) u114 114),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2240 u123 123),Z6934,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3505,Z7698,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z5241 u114 114),Z928,Z928⟩,⟨Z1738,Z5714,Z1738,Z1738⟩,⟨(R Z2660 u123 123),Z7168,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4232 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z5355 u100 100),Z1114,Z1114⟩,⟨Z1921,Z6717,Z1921,Z1921⟩,⟨(R u127 Z2866 127),(R Z7356 u92 92),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4594 u48 48) u112 112),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5475 u114 114),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2112 121),Z6851,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3327,Z7567,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z714 7),(R Z4992 u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u94 Z1547 94),Z5615,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2310,Z6978,Z2310,Z2310⟩,⟨Z3568,(R Z7743 u92 92),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7792,(R u1 Z9 1)⟩,⟨(R (R Z780 u12 12) u48 48),Z5018,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u127 Z1597 127),(R Z5655 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2441 127),Z7054,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z5278 u48 48) u112 112),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1808,(R (R Z5771 u48 48) u112 112),Z1808,Z1808⟩,⟨(R u20 Z2684 20),Z7260,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z367 71),Z4330,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5391 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6783 u92 92),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z7445 u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4679 u114 114),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1379,(R (R Z5526 u100 100) u114 114),Z1379,Z1379⟩,⟨Z2177,Z6889,Z2177,Z2177⟩,⟨Z3412,(R Z7595 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z5045 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u94 Z1646 94),(R (R (R Z5673 u48 48) u100 100) u112 112),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u121 Z2551 121),Z7075,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z295,Z3868,Z295,Z295⟩,⟨Z1046,Z5305,Z1046,Z1046⟩,⟨Z1829,(R (R (R Z5817 u48 48) u112 112) u114 114),Z1829,Z1829⟩,⟨Z2757,Z7299,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z430 65),Z4416,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,(R (R Z5424 u48 48) u112 112),Z1217,Z1217⟩,⟨(R u71 Z2016 71),Z6809,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3034 57),(R Z7502 u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z646,Z4933,Z646,Z646⟩,⟨(R u20 Z1412 20),(R (R Z5568 u48 48) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2217,Z6918,Z2217,Z2217⟩,⟨Z3449,(R Z7647 u92 92),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z911 u84 84),(R (R Z5215 u48 48) u112 112),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1715,(R (R Z5695 u100 100) u114 114),Z1715,Z1715⟩,⟨Z2635,(R Z7118 u92 92),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z318 71),Z4072,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,Z5341,Z1082,Z1082⟩,⟨Z1879,(R (R Z5847 u48 48) u112 112),Z1879,Z1879⟩,⟨(R Z2850 u63 63),Z7336,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4476 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1248 57),(R Z5451 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2077 u100 100) u112 112),Z6835,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z7528 u92 92),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨(R u94 Z681 94),(R Z4960 u114 114),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1487,(R Z5596 u100 100),Z1487,Z1487⟩,⟨Z2245,Z6939,Z2245,Z2245⟩,⟨Z3517,Z7708,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3775,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z964 u84 84),Z5245,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1760 u100 100),Z5723,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2665 u123 123),Z7185,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z335 7),Z4254,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1129,(R Z5359 u100 100),Z1129,Z1129⟩,⟨Z1925,Z6734,Z1925,Z1925⟩,⟨Z2878,(R Z7361 u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z4650 u48 48) u112 112) u114 114),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u94 Z1319 94),Z5486,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u121 Z2121 121),Z6860,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,(R Z7578 u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4997 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1574,Z5623,Z1574,Z1574⟩,⟨(R (R Z2320 u46 46) u61 61),Z6988,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3574,(R Z7749 u92 92),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,Z7806,(R u1 Z15 1)⟩,⟨(R u76 Z785 76),(R Z5023 u114 114),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1611,(R Z5659 u100 100),Z1611,Z1611⟩,⟨(R Z2449 u112 112),(R Z7058 u92 92),(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨Z267,Z3833,Z267,Z267⟩,⟨(R u20 Z986 20),Z5288,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1816 u100 100),(R Z5777 u114 114),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R Z2713 u100 100) u114 114),Z7267,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩⟩,⟨⟨Z386,(R (R Z4343 u48 48) u112 112),Z386,Z386⟩,⟨(R u71 Z1175 71),(R (R (R Z5397 u48 48) u112 112) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1986 7),Z6793,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z7453,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,(R Z4688 u114 114),Z599,Z599⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z5530 u100 100),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6893,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3420,Z7605,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z5054,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R (R Z5681 u100 100) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7090,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z302 7),Z3898,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1053,Z5317,Z1053,Z1053⟩,⟨Z1833,(R Z5825 u114 114),Z1833,Z1833⟩,⟨(R (R Z2766 u118 118) u125 125),Z7308,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z446,Z4431,Z446,Z446⟩,⟨Z1228,Z5433,Z1228,Z1228⟩,⟨(R u71 Z2022 71),Z6813,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u64 Z3089 64),Z7514,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨Z651,(R Z4940 u100 100),Z651,Z651⟩,⟨Z1464,Z5579,Z1464,Z1464⟩,⟨Z2224,Z6923,Z2224,Z2224⟩,⟨Z3469,(R Z7689 u92 92),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z915 u114 114),Z5220,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1724,(R Z5700 u100 100),Z1724,Z1724⟩,⟨Z2643,Z7127,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4095 u48 48) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5345 u48 48) u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1899,(R Z5855 u114 114),Z1899,Z1899⟩,⟨(R u127 Z2856 127),Z7340,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z491,(R (R (R Z4488 u48 48) u100 100) u112 112),Z491,Z491⟩,⟨(R u121 Z1271 121),(R Z5458 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z6840 u92 92),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u64 (R (R Z3289 u48 48) u63 63) 64),Z7541,(R u64 (R (R Z3289 u48 48) u63 63) 64),(R u64 (R (R Z3289 u48 48) u63 63) 64)⟩⟩,⟨⟨Z689,Z4974,Z689,Z689⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5603,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2266 u12 12),Z6955,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3525,Z7732,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3782,Z141,Z141⟩,⟨Z969,(R Z5254 u100 100),Z969,Z969⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5733 u48 48) u112 112),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2669,Z7207,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z339 7),Z4283,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5368,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6754 u92 92),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2888,Z7400,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z573 76),(R (R Z4655 u48 48) u112 112),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5492 u48 48) u112 112),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u121 Z2128 121),Z6867,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,Z7582,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),Z5002,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1580,(R (R (R Z5632 u48 48) u112 112) u114 114),Z1580,Z1580⟩,⟨Z2339,(R Z6994 u92 92),Z2339,Z2339⟩,⟨Z3594,(R Z7753 u92 92),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,Z7815,(R u65 Z19 65)⟩,⟨(R u76 Z801 76),Z5033,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u64 Z1616 64),(R Z5664 u100 100),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u57 Z2516 57),Z7063,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z272,Z3841,Z272,Z272⟩,⟨(R u20 Z990 20),(R (R Z5293 u48 48) u112 112),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1821,Z5791,Z1821,Z1821⟩,⟨(R (R Z2717 u84 84) u100 100),Z7284,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z398 1),Z4364,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),(R (R Z5401 u48 48) u112 112),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u7 Z1993 7),Z6799,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2962 121),Z7469,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z624,Z4923,Z624,Z624⟩,⟨Z1395,Z5549,Z1395,Z1395⟩,⟨Z2196,Z6897,Z2196,Z2196⟩,⟨Z3427,Z7610,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z864,Z5200,Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5685 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R Z7097 u92 92),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z3946 u48 48) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1070,(R Z5321 u114 114),Z1070,Z1070⟩,⟨Z1837,Z5835,Z1837,Z1837⟩,⟨(R Z2771 u125 125),Z7320,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4443 u48 48) u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1232,(R Z5437 u114 114),Z1232,Z1232⟩,⟨Z2043,Z6818,Z2043,Z2043⟩,⟨(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),Z7520,(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3119 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z657,Z4947,Z657,Z657⟩,⟨(R u94 Z1474 94),(R Z5588 u100 100),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2233,Z6927,Z2233,Z2233⟩,⟨Z3475,(R Z7693 u92 92),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3738,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z919 20),Z5236,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1734,Z5709,Z1734,Z1734⟩,⟨Z2651,Z7145,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z327 71),Z4196,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1107 94),Z5350,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z1905,Z5866,Z1905,Z1905⟩,⟨(R u127 Z2862 127),Z7347,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4528 u48 48) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R Z5467 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2089 57),(R Z6844 u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7555,Z3321,Z3321⟩⟩,⟨⟨Z705,(R (R Z4984 u48 48) u112 112),Z705,Z705⟩,⟨(R u126 (R u94 Z1542 94) 126),(R (R Z5610 u48 48) u112 112),(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R u76 Z2278 76),Z6966,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3534,(R Z7737 u92 92),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3787,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z974 20),(R (R Z5261 u48 48) u112 112),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1773,(R Z5738 u114 114),Z1773,Z1773⟩,⟨(R u20 Z2675 20),Z7222,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4288 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),(R Z5376 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,Z6760,Z1951,Z1951⟩,⟨Z2911,(R Z7413 u92 92),Z2911,Z2911⟩⟩,⟨⟨(R u76 Z579 76),(R (R Z4662 u48 48) u112 112),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1349,Z5512,Z1349,Z1349⟩,⟨Z2151,Z6878,Z2151,Z2151⟩,⟨Z3376,Z7587,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z745 71),Z5007,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u127 Z1586 127),(R (R Z5636 u48 48) u112 112),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7010,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3609,(R Z7760 u92 92),Z3609,Z3609⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7768 u92 92),(R u1 Z5 1)⟩,⟨Z758,(R Z5015 u114 114),Z758,Z758⟩,⟨(R u127 Z1592 127),Z5643,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7037,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z979 20),Z5272,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1791,(R (R (R Z5768 u48 48) u112 112) u114 114),Z1791,Z1791⟩,⟨Z2680,(R Z7250 u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z364 71),Z4308,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),Z5386,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1973 u118 118),Z6779,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7439,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4668 u48 48) u112 112),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1364,(R Z5522 u100 100),Z1364,Z1364⟩,⟨(R (R Z2162 u46 46) u58 58),Z6886,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3386,(R Z7592 u92 92),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3668,Z7838,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R (R Z5040 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u94 Z1634 94),(R Z5669 u100 100),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u121 Z2547 121),(R Z7072 u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,Z3862,Z292,Z292⟩,⟨Z1030,(R Z5300 u114 114),Z1030,Z1030⟩,⟨Z1826,(R (R Z5799 u48 48) u112 112),Z1826,Z1826⟩,⟨(R (R Z2741 u54 54) u61 61),Z7295,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4400 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u20 Z1201 20),Z5415,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u71 Z2010 71),Z6806,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3022 57),Z7495,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z638,(R (R Z4930 u48 48) u112 112),Z638,Z638⟩,⟨(R u20 Z1403 20),Z5564,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2210,Z6905,Z2210,Z2210⟩,⟨Z3445,Z7639,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z877 20),Z5211,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u65 Z1703 65),(R (R (R Z5691 u48 48) u100 100) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2630,Z7106,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z315 7),Z4065,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R (R Z5333 u48 48) u112 112),Z1076,Z1076⟩,⟨Z1844,(R (R Z5843 u48 48) u112 112),Z1844,Z1844⟩,⟨(R Z2846 u63 63),(R Z7333 u92 92),(R Z2846 u63 63),(R Z2846 u63 63)⟩⟩,⟨⟨Z476,(R Z4473 u100 100),Z476,Z476⟩,⟨(R u57 Z1242 57),(R Z5446 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u48 48),Z6832,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z7525 u92 92),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4956,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1481 94),(R Z5593 u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2241 u123 123),(R Z6936 u92 92),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3509,Z7700,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,Z5242,Z943,Z943⟩,⟨Z1743,Z5715,Z1743,Z1743⟩,⟨(R Z2661 u123 123),Z7172,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u71 Z332 71),Z4238,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1116 94),(R (R (R Z5356 u48 48) u100 100) u112 112),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1922,(R Z6721 u92 92),Z1922,Z1922⟩,⟨(R u127 Z2868 127),(R Z7357 u92 92),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4596 u48 48) u112 112),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5476,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u121 Z2115 121),Z6856,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,(R Z7568 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R Z4994 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,(R (R Z5618 u48 48) u112 112),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z6980,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3569,(R Z7746 u92 92),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3641,Z7798,(R u1 Z12 1)⟩,⟨(R (R Z781 u12 12) u48 48),Z5019,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R u127 Z1598 127),(R (R (R Z5656 u48 48) u100 100) u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2443 127),Z7055,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z983 20),Z5283,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1813 u100 100),(R (R Z5772 u48 48) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u20 Z2685 20),Z7262,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z368 71),Z4334,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z5392,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1977,Z6785,Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7446 u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4680 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1381,(R Z5527 u100 100),Z1381,Z1381⟩,⟨(R (R Z2183 u110 110) u122 122),Z6890,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3413,(R Z7596 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),Z5047,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1657 u92 92) u128 128),(R Z5677 u100 100),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨(R Z2556 u114 114),Z7077,(R Z2556 u114 114),(R Z2556 u114 114)⟩⟩,⟨⟨Z296,Z3875,Z296,Z296⟩,⟨Z1047,Z5307,Z1047,Z1047⟩,⟨Z1830,(R (R Z5819 u48 48) u112 112),Z1830,Z1830⟩,⟨Z2758,Z7300,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z431 65),(R Z4422 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,Z5428,Z1222,Z1222⟩,⟨(R u71 Z2018 71),Z6810,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7508,Z3071,Z3071⟩⟩,⟨⟨Z647,Z4934,Z647,Z647⟩,⟨Z1447,(R (R Z5569 u48 48) u112 112),Z1447,Z1447⟩,⟨Z2219,Z6919,Z2219,Z2219⟩,⟨Z3451,(R Z7648 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3725,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u114 114),(R Z5216 u114 114),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1717,(R (R Z5696 u100 100) u114 114),Z1717,Z1717⟩,⟨Z2637,Z7120,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z319 71),(R Z4074 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,Z5342,Z1088,Z1088⟩,⟨Z1893,(R (R Z5848 u48 48) u112 112),Z1893,Z1893⟩,⟨(R Z2851 u63 63),Z7337,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4484 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),(R Z5452 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6837,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u64 (R u62 Z3275 62) 64),(R Z7529 u92 92),(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z683,Z4961,Z683,Z683⟩,⟨(R Z1499 u125 125),Z5598,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2250,Z6941,Z2250,Z2250⟩,⟨Z3519,Z7710,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3776,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z966 u84 84),(R Z5247 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5727,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2666,Z7186,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z336 7),Z4256,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),(R Z5360 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,(R Z6738 u92 92),Z1928,Z1928⟩,⟨Z2884,Z7367,Z2884,Z2884⟩⟩,⟨⟨Z531,(R (R (R Z4651 u48 48) u112 112) u114 114),Z531,Z531⟩,⟨(R u94 Z1320 94),(R (R (R Z5488 u48 48) u112 112) u114 114),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u121 Z2123 121),Z6861,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z7579,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R Z4998 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1577 u63 63),(R (R Z5625 u48 48) u112 112),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2332,Z6990,Z2332,Z2332⟩,⟨Z3589,(R Z7750 u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3647,Z7808,(R u1 Z16 1)⟩,⟨(R u76 Z790 76),Z5025,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1612,(R Z5660 u100 100),Z1612,Z1612⟩,⟨Z2507,Z7059,Z2507,Z2507⟩⟩,⟨⟨Z268,Z3835,Z268,Z268⟩,⟨(R u20 Z987 20),Z5289,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1817,Z5779,Z1817,Z1817⟩,⟨(R (R Z2714 u84 84) u114 114),Z7270,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩⟩,⟨⟨Z387,(R (R Z4344 u48 48) u112 112),Z387,Z387⟩,⟨Z1182,(R (R Z5398 u48 48) u112 112),Z1182,Z1182⟩,⟨(R u7 Z1987 7),Z6795,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z7454,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,Z4716,Z609,Z609⟩,⟨(R (R Z1391 u92 92) u123 123),(R (R Z5535 u48 48) u112 112),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6894,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3422,Z7606,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z5193,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z5682 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z7093,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z303 7),Z3915,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1056,Z5318,Z1056,Z1056⟩,⟨Z1834,(R Z5826 u114 114),Z1834,Z1834⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7310 u92 92),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z457,Z4439,Z457,Z457⟩,⟨(R Z1229 u84 84),Z5434,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2023 71),Z6814,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u64 Z3090 64),Z7515,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨Z652,Z4942,Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z5582,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2226,Z6924,Z2226,Z2226⟩,⟨Z3470,(R Z7690 u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z916 u84 84) u114 114),(R (R Z5228 u48 48) u112 112),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1726,(R Z5702 u100 100),Z1726,Z1726⟩,⟨Z2645,(R Z7130 u92 92),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4096 u48 48) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R Z5346 u114 114),Z1103,Z1103⟩,⟨Z1900,(R Z5857 u114 114),Z1900,Z1900⟩,⟨Z2858,Z7341,Z2858,Z2858⟩⟩,⟨⟨Z493,(R Z4494 u100 100),Z493,Z493⟩,⟨(R u121 Z1274 121),Z5462,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z6841 u92 92),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3317,Z7544,Z3317,Z3317⟩⟩,⟨⟨(R u94 Z692 94),(R Z4979 u100 100),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5604,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R (R Z2268 u12 12) u48 48),Z6957,(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3527,(R Z7733 u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3783,(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R u20 Z971 20),(R Z5255 u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1765,(R (R Z5734 u48 48) u112 112),Z1765,Z1765⟩,⟨(R u20 Z2670 20),Z7210,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z340 7),Z4284,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5369,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6756,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2897,(R Z7401 u92 92),Z2897,Z2897⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4658 u48 48) u112 112),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1341,(R Z5494 u114 114),Z1341,Z1341⟩,⟨Z2131,Z6874,Z2131,Z2131⟩,⟨Z3372,Z7583,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),Z5003,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1581,(R (R Z5633 u48 48) u112 112),Z1581,Z1581⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6995 u92 92),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3595,(R Z7754 u92 92),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3658,Z7817,(R u65 Z20 65)⟩,⟨(R Z808 u112 112),(R (R (R Z5036 u48 48) u112 112) u114 114),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1623,(R (R (R Z5665 u48 48) u100 100) u112 112),Z1623,Z1623⟩,⟨(R u57 Z2518 57),Z7068,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z286,Z3854,Z286,Z286⟩,⟨(R u20 Z992 20),(R (R Z5294 u48 48) u112 112),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1822,Z5793,Z1822,Z1822⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7285,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4376 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u20 Z1194 20),(R Z5404 u114 114),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u7 Z1995 7),Z6800,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7490,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,Z4924,Z625,Z625⟩,⟨(R u20 Z1396 20),Z5551,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2198,Z6898,Z2198,Z2198⟩,⟨Z3428,Z7613,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z866 20),(R (R Z5201 u48 48) u112 112),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5687 u48 48) u100 100) u112 112) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2618,Z7099,Z2618,Z2618⟩⟩,⟨⟨(R u7 Z308 7),Z4060,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1072,Z5322,Z1072,Z1072⟩,⟨Z1838,(R (R (R Z5838 u48 48) u112 112) u114 114),Z1838,Z1838⟩,⟨Z2825,(R Z7322 u92 92),Z2825,Z2825⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4444 u48 48) u112 112),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R Z1233 u84 84),Z5438,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2052 u48 48),(R Z6819 u92 92),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),Z7521,(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u92 92) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z663,Z4948,Z663,Z663⟩,⟨(R u94 Z1475 94),(R Z5589 u100 100),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2236 u123 123),Z6931,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3500,(R Z7695 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3739,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z922 20),Z5237,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1735,(R (R Z5710 u48 48) u112 112),Z1735,Z1735⟩,⟨Z2652,Z7158,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z328 71),Z4200,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z5352 u100 100),Z1108,Z1108⟩,⟨Z1914,Z6713,Z1914,Z1914⟩,⟨Z2863,Z7348,Z2863,Z2863⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4562 u48 48) u112 112),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u121 Z1280 121),Z5469,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z6845 u92 92),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3323,Z7559,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z707 7),(R Z4985 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5611 u114 114),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u76 Z2284 76),(R Z6972 u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3563,(R Z7739 u92 92),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3789,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z975 20),Z5263,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1787,Z5745,Z1787,Z1787⟩,⟨(R u20 Z2676 20),Z7225,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4291 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),Z5377,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,Z6764,Z1954,Z1954⟩,⟨Z2914,Z7418,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4663 u48 48) u112 112),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1353,Z5513,Z1353,Z1353⟩,⟨(R (R Z2157 u46 46) u58 58),Z6879,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3380,(R Z7588 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z746 71),Z5008,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1588 127),(R Z5638 u114 114),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2347 u125 125),Z7011,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3610,(R Z7761 u92 92),Z3610,Z3610⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7774,(R u1 Z6 1)⟩,⟨Z761,Z5016,Z761,Z761⟩,⟨(R u127 Z1594 127),Z5645,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2439 127),Z7040,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3808,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z980 20),Z5273,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1803,(R (R Z5769 u48 48) u112 112),Z1803,Z1803⟩,⟨(R u20 Z2681 20),(R Z7252 u92 92),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z365 71),Z4320,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),Z5388,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1974 u110 110) u118 118),Z6780,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R Z2929 u128 128),Z7442,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4674 u114 114),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1365,(R Z5524 u100 100),Z1365,Z1365⟩,⟨Z2164,Z6887,Z2164,Z2164⟩,⟨Z3388,(R Z7593 u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,Z7844,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z5042 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u94 Z1635 94),(R Z5670 u100 100),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u121 Z2548 121),Z7073,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z293,Z3864,Z293,Z293⟩,⟨Z1032,(R Z5301 u114 114),Z1032,Z1032⟩,⟨Z1827,(R (R Z5800 u48 48) u112 112),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7297 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z4407,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,(R Z5419 u100 100),Z1210,Z1210⟩,⟨(R u71 Z2012 71),Z6807,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z7496,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z641,(R Z4931 u114 114),Z641,Z641⟩,⟨(R u20 Z1405 20),(R (R (R Z5566 u48 48) u112 112) u114 114),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2214,Z6909,Z2214,Z2214⟩,⟨Z3446,Z7641,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z879 20),Z5212,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u65 Z1704 65),(R (R Z5693 u100 100) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z7107,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),Z4069,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,Z5338,Z1077,Z1077⟩,⟨Z1871,(R (R Z5844 u48 48) u112 112),Z1871,Z1871⟩,⟨Z2848,Z7334,Z2848,Z2848⟩⟩,⟨⟨(R u76 Z478 76),(R Z4474 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1244 57),(R (R (R Z5447 u48 48) u100 100) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2059,Z6833,Z2059,Z2059⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R Z7526 u92 92),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z679,Z4957,Z679,Z679⟩,⟨Z1484,(R Z5594 u100 100),Z1484,Z1484⟩,⟨Z2242,Z6937,Z2242,Z2242⟩,⟨Z3512,Z7705,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3757,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z958,Z5243,Z958,Z958⟩,⟨Z1756,Z5717,Z1756,Z1756⟩,⟨(R Z2663 u123 123),Z7173,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u71 Z333 71),Z4240,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 Z1119 94),(R (R Z5357 u100 100) u114 114),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1923,Z6732,Z1923,Z1923⟩,⟨(R u127 Z2869 127),(R Z7358 u92 92),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4624 u48 48) u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5479,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6858,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3335,Z7570,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4995 u48 48) u100 100) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1554,Z5620,Z1554,Z1554⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6982 u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3570,(R Z7747 u92 92),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3642,Z7799,(R u1 Z13 1)⟩,⟨(R (R Z783 u12 12) u48 48),Z5021,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1600,(R (R Z5657 u100 100) u114 114),Z1600,Z1600⟩,⟨(R u127 Z2444 127),Z7056,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3829,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z984 20),(R (R Z5285 u48 48) u112 112),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1814 u100 100),(R Z5774 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u20 Z2686 20),Z7263,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z369 71),Z4339,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1172 71),Z5394,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),Z6786,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),(R Z7448 u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4683 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1384,(R Z5528 u100 100),Z1384,Z1384⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z6891 u92 92),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3415,Z7600,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z5051,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R Z5678 u100 100),Z1659,Z1659⟩,⟨Z2576,Z7082,Z2576,Z2576⟩⟩,⟨⟨Z297,Z3881,Z297,Z297⟩,⟨Z1049,Z5310,Z1049,Z1049⟩,⟨Z1831,(R (R Z5820 u48 48) u112 112),Z1831,Z1831⟩,⟨Z2761,Z7302,Z2761,Z2761⟩⟩,⟨⟨Z436,(R Z4424 u100 100),Z436,Z436⟩,⟨Z1223,Z5429,Z1223,Z1223⟩,⟨(R u71 Z2019 71),Z6811,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u64 Z3077 64),Z7510,(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨Z649,Z4935,Z649,Z649⟩,⟨Z1459,(R (R Z5570 u48 48) u112 112),Z1459,Z1459⟩,⟨Z2220,Z6920,Z2220,Z2220⟩,⟨Z3454,(R Z7650 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3726,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z5218,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1718,(R Z5698 u100 100),Z1718,Z1718⟩,⟨Z2640,Z7122,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z320 71),(R Z4076 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5343,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1894,(R (R Z5850 u48 48) u112 112),Z1894,Z1894⟩,⟨Z2852,Z7338,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z482 76),(R (R (R Z4486 u48 48) u100 100) u112 112),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1268 121),Z5454,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2079 u100 100),Z6838,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7530 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u94 Z684 94),Z4962,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u126 (R u94 Z1530 94) 126),(R (R Z5601 u48 48) u112 112),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨Z2256,Z6946,Z2256,Z2256⟩,⟨Z3521,Z7713,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3778,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z967 u84 84),(R Z5248 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5730,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2667,Z7200,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z337 7),Z4263,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),(R Z5361 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,Z6740,Z1931,Z1931⟩,⟨Z2885,Z7375,Z2885,Z2885⟩⟩,⟨⟨Z535,(R (R (R Z4652 u48 48) u112 112) u114 114),Z535,Z535⟩,⟨Z1322,(R (R Z5490 u48 48) u112 112),Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z6864,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,Z7580,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4999 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1578 u63 63),Z5627,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2334,(R Z6992 u92 92),Z2334,Z2334⟩,⟨Z3591,(R Z7751 u92 92),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3649,Z7810,(R u1 Z17 1)⟩,⟨(R u76 Z795 76),Z5026,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1614,(R Z5661 u100 100),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z7060,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z269,Z3837,Z269,Z269⟩,⟨(R u20 Z988 20),Z5290,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1819,Z5781,Z1819,Z1819⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7273,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4346 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u20 Z1187 20),(R (R Z5399 u48 48) u112 112),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u7 Z1990 7),(R Z6796 u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7461,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z620,Z4921,Z620,Z620⟩,⟨(R (R Z1392 u92 92) u123 123),Z5540,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2189,Z6895,Z2189,Z2189⟩,⟨Z3424,Z7607,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z5197,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),(R Z5683 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7095,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z304 7),Z3931,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,Z5319,Z1058,Z1058⟩,⟨Z1835,Z5828,Z1835,Z1835⟩,⟨(R (R Z2769 u118 118) u125 125),Z7314,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z459,(R (R Z4441 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1230 u84 84),Z5435,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2030,Z6816,Z2030,Z2030⟩,⟨(R Z3095 u58 58),Z7516,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨Z653,(R (R Z4945 u48 48) u112 112),Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),Z5584,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2228,Z6925,Z2228,Z2228⟩,⟨Z3471,(R Z7691 u92 92),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z917,Z5233,Z917,Z917⟩,⟨Z1729,(R Z5703 u100 100),Z1729,Z1729⟩,⟨Z2646,(R Z7132 u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z325 71),Z4116,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u94 Z1104 94),Z5347,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z1902,(R Z5860 u114 114),Z1902,Z1902⟩,⟨(R u127 Z2859 127),Z7342,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z506,(R Z4500 u100 100),Z506,Z506⟩,⟨(R u121 Z1276 121),Z5465,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z6842 u92 92),Z2083,Z2083⟩,⟨Z3318,Z7547,Z3318,Z3318⟩⟩,⟨⟨(R u94 Z695 94),Z4980,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5606,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨Z2271,(R Z6961 u92 92),Z2271,Z2271⟩,⟨Z3530,(R Z7734 u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3784,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z972 20),(R Z5256 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1767,(R (R Z5735 u48 48) u112 112),Z1767,Z1767⟩,⟨(R u20 Z2673 20),Z7213,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4286 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5371,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6757,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2901 u54 54),Z7409,(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z4659 u48 48) u112 112),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1346,Z5504,Z1346,Z1346⟩,⟨Z2136,Z6876,Z2136,Z2136⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5005 u48 48) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u127 Z1583 127),(R (R Z5634 u48 48) u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6996 u92 92),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3596,(R Z7757 u92 92),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7823,(R u65 Z21 65)⟩,⟨Z811,(R (R Z5037 u48 48) u112 112),Z811,Z811⟩,⟨(R u64 Z1624 64),(R (R Z5666 u100 100) u114 114),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 Z2522 57),Z7069,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z288,Z3858,Z288,Z288⟩,⟨(R u20 Z994 20),(R (R Z5295 u48 48) u112 112),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1823,(R (R (R Z5796 u48 48) u112 112) u114 114),Z1823,Z1823⟩,⟨Z2719,Z7290,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z418 65),Z4391,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u20 Z1195 20),(R Z5406 u114 114),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u7 Z1996 7),Z6801,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7491 u92 92),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z629,(R Z4925 u100 100),Z629,Z629⟩,⟨Z1398,(R (R Z5552 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2204,Z6899,Z2204,Z2204⟩,⟨Z3430,Z7616,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z868 20),Z5204,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u65 Z1698 65),(R (R (R Z5688 u48 48) u100 100) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2619,Z7101,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z309 7),Z4061,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1073,Z5323,Z1073,Z1073⟩,⟨Z1839,(R (R (R Z5839 u48 48) u112 112) u114 114),Z1839,Z1839⟩,⟨Z2826,Z7326,Z2826,Z2826⟩⟩,⟨⟨(R Z466 u12 12),(R Z4448 u114 114),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R Z1234 u84 84),Z5439,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2053,Z6824,Z2053,Z2053⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z7522 u92 92),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R Z673 u30 30),Z4950,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u94 Z1476 94),(R Z5590 u100 100),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2238 u123 123),Z6932,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3501,(R Z7696 u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3750,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z924 20),Z5238,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1736,Z5712,Z1736,Z1736⟩,⟨Z2655,Z7162,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4227 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1110 94),(R Z5353 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z1919,Z6715,Z1919,Z1919⟩,⟨Z2864,(R Z7353 u92 92),Z2864,Z2864⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4564 u48 48) u112 112),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1282,Z5473,Z1282,Z1282⟩,⟨(R u57 Z2100 57),(R Z6846 u92 92),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3324,Z7562,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z710 7),Z4987,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5613,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6974,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3564,(R Z7741 u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z194,Z3801,Z194,Z194⟩,⟨(R u20 Z976 20),Z5266,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1788,Z5748,Z1788,Z1788⟩,⟨Z2677,Z7243,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z361 71),(R Z4292 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5378,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z6765,Z1957,Z1957⟩,⟨Z2923,(R Z7434 u92 92),Z2923,Z2923⟩⟩,⟨⟨(R u76 Z583 76),(R (R Z4664 u48 48) u112 112),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1358,(R (R Z5514 u48 48) u112 112),Z1358,Z1358⟩,⟨(R (R Z2159 u46 46) u58 58),Z6883,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3382,(R Z7589 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z748 71),Z5012,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u127 Z1589 127),(R Z5639 u114 114),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2401,Z7012,Z2401,Z2401⟩,⟨Z3611,(R Z7762 u92 92),Z3611,Z3611⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39986 ok39986)
