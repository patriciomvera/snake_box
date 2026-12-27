import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s39366 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 936856486981271620) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 15033172040) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 62128917192783) (lf 1026932871938015304) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090855) (lf 828747003226963980) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112159649513604) (lf 17046683659) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466533) (lf 963870381587251254) (lf 1466533) (lf 1466533)) (node (lf 1108007568553951430) (lf 8486484170782192386124) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523800663) (lf 1044925283435839508) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (node (lf 139650795946142) (lf 9150620988537844842550) (lf 139650795946142) (lf 139650795946142)) (node (lf 9371954918371161129118) (lf 9150593986731289870426) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211535) (lf 1044939577489866778) (lf 3211535) (lf 3211535))) (node (node (lf 4228128799) (lf 9371909843336049639448) (lf 4228128799) (lf 4228128799)) (node (lf 44535120437257) (lf 1144040757645852730) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 828744803935240200) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539285) (lf 828759099599880230) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1089541) (lf 83572212318232) (lf 107764890763326) (lf 1089541)) (node (lf 95668988559498) (lf 139651667968076) (lf 95668988559498) (lf 95668988559498)) (node (lf 132505178579089) (lf 1008923970718318664) (lf 132505178579089) (lf 132505178579089)) (node (lf 9372026984762366017710) (lf 90169349013516) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574581133446) (lf 139647305891898) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015777091751) (lf 1080963973643763766) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 9150666036628746534988) (lf 122610245066907) (lf 122610245066907)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 819738699360550936) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 136347495432250) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 9150666047623862812768) (lf 1859683) (lf 1859683)) (node (lf 3490077) (lf 855785095008075808) (lf 3490077) (lf 3490077))) (node (node (lf 14966841503) (lf 8855491081263790243864) (lf 14966841503) (lf 14966841503)) (node (lf 129207314800843) (lf 136347495497792) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 7231862342004387381256) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490145) (lf 1044942876830105638) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221798021) (lf 12214255627) (lf 1044949475913236548) (lf 13221798021)) (node (lf 16040468655) (lf 136353804124246) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1053965465221333064) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367650955440) (lf 1044939576550342668) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11879587985) (lf 954875280517398604) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 8043699250522946633782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761941) (lf 8486511196778003169364) (lf 761941) (lf 761941)) (node (lf 1007709) (lf 6494019608349008805910) (lf 1007709) (lf 1007709))) (node (node (lf 101715631349897) (lf 83567716073496) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747289283) (lf 1053954470104891450) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 891797396467007514) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 111061412429856) (lf 3440955) (lf 3440955))) (node (node (lf 123156108132504) (lf 131953610063926) (lf 123156108132504) (lf 123156108132504)) (node (lf 100344827939109294114897932) (lf 1117009263874179136) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 109412288176133265261412394) (lf 936849886690279432) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457387) (lf 111062083518506) (lf 3457387) (lf 3457387)))) (node (node (node (lf 79174032212100) (lf 14630871130) (lf 130855843250256) (lf 79174032212100)) (node (lf 16107577518) (lf 131956697071716) (lf 16107577518) (lf 16107577518)) (node (lf 14295908548) (lf 1117024657037197384) (lf 14295908548) (lf 14295908548)) (node (lf 2023651) (lf 7231817312605183361044) (lf 2023651) (lf 2023651))) (node (node (lf 12013756563) (lf 1053962168632688730) (lf 12013756563) (lf 12013756563)) (node (lf 35738356244535) (lf 8486466144289054965814) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 9150666041026793046100) (lf 123710025195727) (lf 123710025195727)) (node (lf 140203706269886) (lf 828750302701420570) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 119857371897994) (lf 1080947480969412632) (lf 119857371897994) (lf 119857371897994)) (node (lf 56630151028807) (lf 1008926169741606970) (lf 56630151028807) (lf 56630151028807)) (node (lf 127558718357668) (lf 999903578733396030) (lf 127558718357668) (lf 127558718357668)) (node (lf 3227975) (lf 891813892295540772) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 589888) (lf 15235113123) (lf 15235113123)) (node (lf 6375989323) (lf 1144037459110920256) (lf 6375989323) (lf 6375989323)) (node (lf 13429734148749317144652) (lf 1044949471886704648) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3252619) (lf 8781505959779352690736) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1071964475802632260) (lf 1335429)) (node (lf 3288653861) (lf 16107044936) (lf 3288653861) (lf 3288653861)) (node (lf 62127843418129) (lf 1117004865827602504) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 7674539165976971395084) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1302673) (lf 981884783653765174) (lf 1302673) (lf 1302673)) (node (lf 1515669) (lf 1035927976698921014) (lf 1515669) (lf 1515669)) (node (lf 1108007568553853078) (lf 8855446073854818779212) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986667575) (lf 828759098391920660) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546408279781031942) (lf 112160387203096) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 175926223028272) (lf 9150666024534118629430) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051105) (lf 8855473103149164445786) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326223) (lf 6125057710773940551712) (lf 3326223) (lf 3326223))) (node (node (lf 4228112407) (lf 9371927857734559154200) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 1117024657037197370) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 5903651732698609958920) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359067) (lf 1044931881713664038) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 954846692946640920) (lf 1044943977952362558) (lf 4630585349)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (node (lf 1080978823360118928) (lf 1080981565829988424) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1974385) (lf 7010555458514021908492) (lf 1974385) (lf 1974385))) (node (node (lf 2214731785) (lf 119855827861568) (lf 2214731785) (lf 2214731785)) (node (lf 135802102669479) (lf 954863182198407222) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489244826) (lf 8265105231896812109908) (lf 122060489244826) (lf 122060489244826)) (node (lf 25233924212) (lf 8781541973183208931348) (lf 25233924212) (lf 25233924212))) (node (node (lf 18143619751945) (lf 8412535036313332006936) (lf 18143619751945) (lf 18143619751945)) (node (lf 8338874188302428700867) (lf 119852807815226) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913024067) (lf 9150639028225121796196) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 999900283084193824) (lf 3195179) (lf 3195179))) (node (node (lf 4362346527) (lf 9372062965723380514840) (lf 4362346527) (lf 4362346527)) (node (lf 8634058124478226456714) (lf 981896874993221696) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 136355080093924) (lf 7305658325498614562824) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424613) (lf 122056931524646) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 1138746) (lf 1044957172494745668) (lf 188423)) (node (lf 12819226791) (lf 126458467762266) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 1035953265466703944) (lf 14430134419) (lf 14430134419)) (node (lf 958547) (lf 114358605185036) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 1144026464867303500) (lf 1204243) (lf 1204243)) (node (lf 136901614297241) (lf 9150503894947532996662) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034767) (lf 8486529211176512684116) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089087) (lf 12349259798) (lf 2089087) (lf 2089087))) (node (node (lf 828746454143238280) (lf 981868287690801176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747289221) (lf 963886874261880890) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382426148) (lf 101166210834470) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277119) (lf 122056528871456) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 589882) (lf 1335331) (lf 1335331)) (node (lf 114912724033677) (lf 1117010363385823296) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411765419) (lf 7231979435594699227144) (lf 131407411765419) (lf 131407411765419)) (node (lf 3309935) (lf 855785096081817648) (lf 3309935) (lf 3309935)))) (node (node (node (lf 221195) (lf 15435874315) (lf 221195) (lf 221195)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 14295793812) (lf 8265096220299510841420) (lf 14295793812) (lf 14295793812)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 5704425491) (lf 1035951068658057312) (lf 5704425491) (lf 5704425491)) (node (lf 69823350956087) (lf 8412697182392592056374) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862871) (lf 9150566962934502342742) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260675) (lf 7674566195271317061658) (lf 3260675) (lf 3260675))) (node (node (lf 2214813709) (lf 9371864807339775852568) (lf 2214813709) (lf 2214813709)) (node (lf 98531217821735768159698950) (lf 1144034160575987770) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13208400242012121219142) (lf 5682227753418909384712) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457353) (lf 1071957877390688292) (lf 3457353) (lf 3457353))) (node (node (lf 6778298373) (lf 14630469696) (lf 6778298373) (lf 6778298373)) (node (lf 14027448523) (lf 1117018059967332416) (lf 14027448523) (lf 14027448523)) (node (lf 62129856929871) (lf 1071984263790706696) (lf 62129856929871) (lf 62129856929871)) (node (lf 3449251) (lf 114361021104176) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597575) (lf 83571943604235) (lf 127556906319946) (lf 1597575)) (node (lf 162730942447652) (lf 117661435084876) (lf 162730942447652) (lf 162730942447652)) (node (lf 101553310987325458780586000) (lf 1008922871206674504) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 140203773485287) (lf 6272613637970259607564) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1433739) (lf 1116992771199516679) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 100060390490166) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 8855464088253328293964) (lf 52232909905995) (lf 52232909905995)) (node (lf 16712130743) (lf 855785094202769428) (lf 16712130743) (lf 16712130743))) (node (node (lf 100615985488019) (lf 123155503644696) (lf 100615985488019) (lf 100615985488019)) (node (lf 4765294659) (lf 112155286831162) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 9150639022727563657306) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3293463) (lf 6272640670563140157472) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 8855446045267516456984) (lf 10805829783) (lf 10805829783)) (node (lf 99739700883462732043010058) (lf 116553870278720) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076870068535266394278) (lf 6125039683181291503624) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 936849888703545382) (lf 3490139) (lf 3490139)))) (node (node (node (lf 10000343173) (lf 1008889888743620632) (lf 122058542137406) (lf 10000343173)) (node (lf 4228243499) (lf 136353669906516) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1026940568519524424) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171696) (lf 882806691430170636) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 5436219409) (lf 116553870278663) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 1026920777310076982) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 9371909876321398472788) (lf 6510321755) (lf 6510321755)) (node (lf 16712122552) (lf 7010456384819777716246) (lf 16712122552) (lf 16712122552))) (node (node (lf 88520954929301) (lf 9371765728147973521432) (lf 88520954929301) (lf 88520954929301)) (node (lf 46734412161093) (lf 128649974579258) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789635) (lf 9150639029324633423974) (lf 15369789635) (lf 15369789635)) (node (lf 3326251) (lf 7453340377673756033056) (lf 3326251) (lf 3326251))) (node (node (lf 6509830169) (lf 112162400469046) (lf 6509830169) (lf 6509830169)) (node (lf 51132727140427) (lf 1117004865827602496) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030211084387) (lf 7010528434717234380808) (lf 61030211084387) (lf 61030211084387)) (node (lf 3408231) (lf 7010555475006696325162) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 1138760) (lf 122059079008326) (lf 1237127)) (node (lf 1450033) (lf 139652607492186) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 1144039658134208584) (lf 46734814781461) (lf 46734814781461)) (node (lf 974931) (lf 828744804740546580) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 1080980467862077524) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115739) (lf 8265096208204882935862) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825498701903) (lf 9371972926716181774420) (lf 69825498701903) (lf 69825498701903)) (node (lf 14093884496544902398014) (lf 1044942875756363798) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3959676955) (lf 1080947480969347096) (lf 3959676955) (lf 3959676955)) (node (lf 954875284410613892) (lf 1035944469373550650) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108474425541) (lf 936845487368699952) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408193) (lf 91270471270436) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 14630469690) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 1035947767908483136) (lf 112713499443340) (lf 112713499443340)) (node (lf 129207784521898) (lf 1044939576281907208) (lf 129207784521898) (lf 129207784521898)) (node (lf 3482023) (lf 12349472816) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1269899) (lf 16107044871) (lf 1269899) (lf 1269899)) (node (lf 1499315) (lf 139653681234026) (lf 1499315) (lf 1499315)) (node (lf 12618104422856248672326) (lf 8855392030659290234956) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 958565) (lf 7010483405318030360596) (lf 958565) (lf 958565))) (node (node (lf 117108257235091) (lf 1117019160485757030) (lf 117108257235091) (lf 117108257235091)) (node (lf 96111964126363120197550110) (lf 9371927874227233570870) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612375) (lf 9371972927815693402198) (lf 140202699612375) (lf 140202699612375)) (node (lf 3482023) (lf 7010555466210603302938) (lf 3482023) (lf 3482023))) (node (node (lf 6241394709) (lf 8634031073187070640152) (lf 6241394709) (lf 6241394709)) (node (lf 963883583311200390) (lf 1144037459110920250) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108608643271) (lf 1044912088490803208) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490125) (lf 8781505953182282924068) (lf 3490125) (lf 3490125))) (node (node (lf 1368103) (lf 15704342592) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 1117021358502264896) (lf 13893198023) (lf 13893198023)) (node (lf 69826438324303) (lf 828743704692031500) (lf 69826438324303) (lf 69826438324303)) (node (lf 3187075) (lf 130853695766576) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 10200743947) (lf 1900728) (lf 1335443)) (node (lf 58827831861283) (lf 126457528238156) (lf 58827831861283) (lf 58827831861283)) (node (lf 132505178595533) (lf 1080980466318344264) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485231) (lf 7305631306099873546252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1695879) (lf 123154631229498) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 981884780365217846) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 9150621000632472748108) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577781975) (lf 7231979442191768993812) (lf 16577781975) (lf 16577781975))) (node (node (lf 7895918115861830975622) (lf 131951596797976) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13624713411) (lf 123151745286202) (lf 13624713411) (lf 13624713411)) (node (lf 15101313184) (lf 9372063002007264231514) (lf 15101313184) (lf 15101313184)) (node (lf 3522841) (lf 93469226123296) (lf 3522841) (lf 3522841))) (node (node (lf 12819095707) (lf 8634112137980363456536) (lf 12819095707) (lf 12819095707)) (node (lf 120410282221763) (lf 125351037042752) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870067985174806694) (lf 7674566185375712411656) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3342687) (lf 104464745218086) (lf 3342687) (lf 3342687)))) (node (node (node (lf 11074117765) (lf 1080947482513244184) (lf 1044943978355015748) (lf 11074117765)) (node (lf 7449600047) (lf 125358687682646) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1117012562409111624) (lf 6107619411) (lf 6107619411)) (node (lf 132507191877809) (lf 127555697999884) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940557) (lf 131948912115719) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 1116992771199664182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 8855419056655101018196) (lf 6510321749) (lf 6510321749)) (node (lf 1007723) (lf 87970996813846) (lf 1007723) (lf 1007723))) (node (node (lf 101715631349911) (lf 1053925882802421784) (lf 101715631349911) (lf 101715631349911)) (node (lf 55531042086981) (lf 954875276826345530) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 9372063010803357253738) (lf 15504007331) (lf 15504007331)) (node (lf 3473719) (lf 1044942876427452448) (lf 3473719) (lf 3473719))) (node (node (lf 53330676293649) (lf 123157516910646) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535388872717) (lf 1008922871206674496) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564976683) (lf 1044931879700398088) (lf 59930564976683) (lf 59930564976683)) (node (lf 3539303) (lf 104465013653546) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4899151881) (lf 14227767307) (lf 15570911306) (lf 4899151881)) (node (lf 7583834161) (lf 131956428636256) (lf 7583834161) (lf 7583834161)) (node (lf 12544308434414017740820) (lf 1144040757645852744) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 811091) (lf 6125012668180596998164) (lf 811091) (lf 811091))) (node (node (lf 14161191059) (lf 1117010364392734806) (lf 14161191059) (lf 14161191059)) (node (lf 11585104751532957909018) (lf 9150539923744552026166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364451407) (lf 9371981933915436531796) (lf 69825364451407) (lf 69825364451407)) (node (lf 140203773386943) (lf 130851950936086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 50031738707987) (lf 963853888912949272) (lf 50031738707987) (lf 50031738707987)) (node (lf 1026937276964839556) (lf 1144030862041055290) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 127558718603460) (lf 108864000188486) (lf 127558718603460) (lf 127558718603460)) (node (lf 3522881) (lf 7305703376888051138596) (lf 3522881) (lf 3522881))) (node (node (lf 11476983971) (lf 15704342586) (lf 11476983971) (lf 11476983971)) (node (lf 5436465223) (lf 1035951066443415616) (lf 5436465223) (lf 5436465223)) (node (lf 7315742797) (lf 108860778528776) (lf 7315742797) (lf 7315742797)) (node (lf 3424627) (lf 7453340386469849055280) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9887797105876965343236) (lf 16643981319) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 100059853570102) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 9150548943038434689100) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 87970862596116) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295441557) (lf 1117021359777448042) (lf 14295441557) (lf 14295441557)) (node (lf 140200551833759) (lf 8855464076158700388406) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699579551) (lf 9150666042126304673878) (lf 140202699579551) (lf 140202699579551)) (node (lf 3178761) (lf 12349292570) (lf 3178761) (lf 3178761))) (node (node (lf 1279072873855795212) (lf 8043744270026546003992) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 8486466157489704943750) (lf 1144039658134208570) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407277777063) (lf 7010429355525432049672) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391829) (lf 122056797306916) (lf 3391829) (lf 3391829))) (node (node (lf 100617059360931) (lf 13690830920) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040714439) (lf 954875276826345544) (lf 16040714439) (lf 16040714439)) (node (lf 110620845065368920025317422) (lf 5682272791614206427148) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3416479) (lf 936853188446388286) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 1106053) (lf 3359103) (lf 13154844740) (lf 1106053)) (node (lf 1035927981061849222) (lf 15301640264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395977) (lf 1035940071326974024) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 7010456379322219577356) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 81605370723245044590002182) (lf 100064886734902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466517) (lf 981884780365168694) (lf 1466517) (lf 1466517)) (node (lf 999917328870719638) (lf 9150566957436944203852) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8523800631) (lf 7010510426915794632724) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 10201022488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019320927797406) (lf 9371981917422762115126) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371954918370892693662) (lf 8486529214475047567450) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244303) (lf 1044942876024799258) (lf 3244303) (lf 3244303))) (node (node (lf 6375612447) (lf 8265123213309972791320) (lf 6375612447) (lf 6375612447)) (node (lf 1477220814650114056) (lf 1080992560946430010) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 131407143526567) (lf 82472499068936) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359063) (lf 7010555472807673069606) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 83571943931928) (lf 1044942878440718398) (lf 872488965)) (node (lf 1053937981793255562) (lf 117661971955796) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 1026938369496236104) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 828753600296828940) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187857) (lf 9060286528) (lf 1187857) (lf 1187857)) (node (lf 105015777091735) (lf 1116992771199598646) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 9372026965513663807564) (lf 122610245001371) (lf 122610245001371)) (node (lf 206716307161204) (lf 107762072190996) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143619768341) (lf 819738699897421848) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 112155286896698) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 9372063005305799114848) (lf 6913040483) (lf 6913040483)) (node (lf 3522845) (lf 882806692772347936) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627843104918) (lf 9150638986443679940632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 129207314768067) (lf 139646433034304) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117024664621465828) (lf 90169080578056) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3514795) (lf 108862791794726) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 12214951990) (lf 122058944790596) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 139652339056726) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1080987063388209224) (lf 14295916691) (lf 14295916691)) (node (lf 132507124760752) (lf 107761535320076) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027071633) (lf 981896878281670732) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 8265060179407863906358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761933) (lf 8634085149367948017748) (lf 761933) (lf 761933)) (node (lf 958573) (lf 96767089967126) (lf 958573) (lf 958573))) (node (node (lf 6789122479188201341064) (lf 918817891968090136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 125907840311491) (lf 1080976068271767610) (lf 125907840311491) (lf 125907840311491)) (node (lf 59930162520133) (lf 855771897982861344) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473723) (lf 114359947362336) (lf 3473723) (lf 3473723))) (node (node (lf 123156108132496) (lf 136351656640566) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912724082885) (lf 1144030862041055296) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288167125515646877738) (lf 12349145096) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3178861) (lf 122057199960106) (lf 3178861) (lf 3178861)))) (node (node (node (lf 83572078723204) (lf 15033171979) (lf 15571075166) (lf 83572078723204)) (node (lf 131953275027600) (lf 136354743648356) (lf 131953275027600) (lf 131953275027600)) (node (lf 14295908500) (lf 1144046255204073544) (lf 14295908500) (lf 14295908500)) (node (lf 2023635) (lf 7305604288900155785236) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 1053962168901124186) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244527) (lf 9150548930943806783542) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862875) (lf 9372026969911710318676) (lf 140202833862875) (lf 140202833862875)) (node (lf 1148553160883421374) (lf 7010483408616565243930) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 119857170497674) (lf 1116976278525247512) (lf 119857170497674) (lf 119857170497674)) (node (lf 56630687899719) (lf 1026940568519524410) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 1071961172771455038) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 936849888569327652) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 13690830912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 1035953265466703936) (lf 6375989319) (lf 6375989319)) (node (lf 1957999) (lf 122054918258696) (lf 1957999) (lf 1957999)) (node (lf 3375481) (lf 107763951239216) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 936857586492899398) (lf 1597573)) (node (lf 2617548809) (lf 16643981384) (lf 2617548809) (lf 2617548809)) (node (lf 62128917192777) (lf 1144026463994478664) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058031) (lf 84671790792716) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433745) (lf 1008906381149601846) (lf 1433745) (lf 1433745)) (node (lf 12416491669) (lf 1080963973643714614) (lf 12416491669) (lf 12416491669)) (node (lf 9076798001593970114710) (lf 9150593979034708475980) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114800375) (lf 7010555462912068419604) (lf 17114800375) (lf 17114800375))) (node (node (lf 100615582834835) (lf 116558433779736) (lf 100615582834835) (lf 100615582834835)) (node (lf 175926223028256) (lf 9372026953419035902006) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 9150621008329054142554) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 6493992592248802672672) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 8412724187497681911832) (lf 6375596055) (lf 6375596055)) (node (lf 50033081294923) (lf 1144046255204073530) (lf 50033081294923) (lf 50033081294923)) (node (lf 131407143297191) (lf 828747002958528520) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 855785095410728998) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483134469) (lf 954846693215076376) (lf 111063425695806) (lf 2483134469)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898670224) (lf 1117010363385823304) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 62129856716849) (lf 96766418878476) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 119856096297024) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669463) (lf 963870381587365942) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489179290) (lf 8486466160781729382484) (lf 122060489179290) (lf 122060489179290)) (node (lf 136905775456441) (lf 114359142055956) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1261021641035644936) (lf 8486322012608304431128) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1613893) (lf 123151745351738) (lf 1613893) (lf 1613893)) (node (lf 6913024035) (lf 9150666049822886068324) (lf 6913024035) (lf 6913024035)) (node (lf 3244331) (lf 127555698163744) (lf 3244331) (lf 3244331))) (node (node (lf 6509830175) (lf 12214288438) (lf 6509830175) (lf 6509830175)) (node (lf 8634058123378647646346) (lf 1008918473160097856) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136355549880550) (lf 91268592222216) (lf 136355549880550) (lf 136355549880550)) (node (lf 3457381) (lf 15570616358) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 524299) (lf 1071984267817238596) (lf 319495)) (node (lf 16040452263) (lf 128657491050586) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 1053967664244621384) (lf 14698569923) (lf 14698569923)) (node (lf 958515) (lf 122055186694156) (lf 958515) (lf 958515))) (node (node (lf 1543675923) (lf 963886877818667092) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 9371864823832450269238) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701915) (lf 8634103163766457532500) (lf 69825498701915) (lf 69825498701915)) (node (lf 69826438225983) (lf 127555698081814) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 828750302635278472) (lf 1026904284635594776) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 125907840311429) (lf 981901273039798330) (lf 125907840311429) (lf 125907840311429)) (node (lf 13134604253569890156580) (lf 101166881873968) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309887) (lf 15570567200) (lf 3309887) (lf 3309887))) (node (node (lf 2885984291) (lf 13690830906) (lf 2885984291) (lf 2885984291)) (node (lf 114362968260804) (lf 1144031961552699456) (lf 114362968260804) (lf 114362968260804)) (node (lf 130857656139978) (lf 7453340364479616499720) (lf 130857656139978) (lf 130857656139978)) (node (lf 3342703) (lf 882806693846089776) (lf 3342703) (lf 3342703)))) (node (node (node (lf 352267) (lf 15704342535) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 139653412798566) (lf 3959873587) (lf 3959873587)) (node (lf 1761367) (lf 8412670172889455689804) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 6125039689778361270292) (lf 1728691) (lf 1728691))) (node (node (lf 5704458261) (lf 1117015862219309152) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956079) (lf 8634058111277509328950) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025162911) (lf 9150593984532266614870) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326211) (lf 87971265249306) (lf 3326211) (lf 3326211))) (node (node (lf 6241394715) (lf 8265096191712208519192) (lf 6241394715) (lf 6241394715)) (node (lf 118211393151171) (lf 1026943867054456890) (lf 118211393151171) (lf 118211393151171)) (node (lf 13208400242012121219110) (lf 5903588682303826657288) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490121) (lf 7231979450987862016036) (lf 3490121) (lf 3490121))) (node (node (lf 15369281699) (lf 15033172032) (lf 15369281699) (lf 15369281699)) (node (lf 14027448519) (lf 1144039658134208576) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929839) (lf 6051198665889813790732) (lf 62129856929839) (lf 62129856929839)) (node (lf 3473785) (lf 1044949474571059248) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204363) (lf 117656804573195) (lf 13960151120) (lf 1204363)) (node (lf 162730942431240) (lf 119860458373196) (lf 162730942431240) (lf 162730942431240)) (node (lf 101553901283135817486237712) (lf 1026937269984591944) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 131407411994831) (lf 828750301761896460) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695883) (lf 1116992772475125814) (lf 1695883) (lf 1695883)) (node (lf 30239992635415) (lf 918834384642506806) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 9150611993433217990732) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114783975) (lf 936849887495585812) (lf 17114783975) (lf 17114783975))) (node (node (lf 118209782145171) (lf 125354526933016) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033746499) (lf 116553870213178) (lf 5033746499) (lf 5033746499)) (node (lf 1585320401323032608) (lf 9371999951612480929882) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3326231) (lf 6494001599448057430048) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 9150593950447406153752) (lf 12819112095) (lf 12819112095)) (node (lf 113813212455107) (lf 117653516124224) (lf 113813212455107) (lf 113813212455107)) (node (lf 8781695141208057757862) (lf 6493974564656153624584) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3539291) (lf 12349390886) (lf 3539291) (lf 3539291)))) (node (node (node (lf 11074084997) (lf 1026904287253135384) (lf 15570812990) (lf 11074084997)) (node (lf 7449468971) (lf 139652204838996) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1035947767908483144) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792527724592) (lf 891813890684928012) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 9731940489) (lf 116553870278667) (lf 9731940489) (lf 9731940489)) (node (lf 105015642742935) (lf 1035927976699035702) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 8265123246295321624660) (lf 6241869909) (lf 6241869909)) (node (lf 136905708339384) (lf 1044919786011836438) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 84122774184073) (lf 83567179153432) (lf 84122774184073) (lf 84122774184073)) (node (lf 55530505183301) (lf 131948912115770) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789603) (lf 9150666050922397696102) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 7674701306558673305632) (lf 3359031) (lf 3359031))) (node (node (lf 4362346513) (lf 116560447045686) (lf 4362346513) (lf 4362346513)) (node (lf 44535388921869) (lf 1144026463994478656) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030211084363) (lf 828759097586614280) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424615) (lf 96768432144426) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 13690830855) (lf 15570878534) (lf 1368199)) (node (lf 4362477615) (lf 125359358771296) (lf 4362477615) (lf 4362477615)) (node (lf 51132995510293) (lf 1053968763756265544) (lf 51132995510293) (lf 51132995510293)) (node (lf 974899) (lf 82473304375316) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 1117009265149542484) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 8412670160794827784246) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 8634112170965712289876) (lf 69825498701855) (lf 69825498701855)) (node (lf 140204310388959) (lf 108861718052886) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3959644179) (lf 1116976278525181976) (lf 3959644179) (lf 3959644179)) (node (lf 1026932878448541828) (lf 1053958868151468090) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108474425509) (lf 127555160989744) (lf 128108474425509) (lf 128108474425509)) (node (lf 3440961) (lf 1044926384021225508) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 15033172026) (lf 11476967587) (lf 11476967587)) (node (lf 114362968211596) (lf 1117012562409111616) (lf 114362968211596) (lf 114362968211596)) (node (lf 1071985919098699946) (lf 8781505937789120135176) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3539313) (lf 127555698294832) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1400971) (lf 16107233392) (lf 1400971) (lf 1400971)) (node (lf 1466531) (lf 136355548954736) (lf 1466531) (lf 1466531)) (node (lf 12618104419007622332438) (lf 9150539935839179931724) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 958549) (lf 7231844334202947633172) (lf 958549) (lf 958549))) (node (node (lf 14295408787) (lf 1117019160754192486) (lf 14295408787) (lf 14295408787)) (node (lf 96114251527134608588390430) (lf 9150593966940080570422) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612367) (lf 9150621006130030886998) (lf 140202699612367) (lf 140202699612367)) (node (lf 3514795) (lf 1044931880908357658) (lf 3514795) (lf 3514795))) (node (node (lf 6241394701) (lf 8855392002071987912728) (lf 6241394701) (lf 6241394701)) (node (lf 1035941177349128326) (lf 1053967664244621370) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108608643239) (lf 5682263782215928414216) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178833) (lf 107763145932836) (lf 3178833) (lf 3178833))) (node (node (lf 3691307043) (lf 16107044928) (lf 3691307043) (lf 3691307043)) (node (lf 14966972619) (lf 1117024657037197376) (lf 14966972619) (lf 14966972619)) (node (lf 69826438324271) (lf 7010429357724455305228) (lf 69826438324271) (lf 69826438324271)) (node (lf 3219847) (lf 1071984266475061296) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597587) (lf 10201686040) (lf 15973417070) (lf 1597587)) (node (lf 10994520702000933650442) (lf 128656551526476) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 132506252353743) (lf 1117009263874179144) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 7674566187574735667212) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433759) (lf 128652189450298) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 1008906378532094006) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 9371981929517390020684) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781943) (lf 7305766418486741418004) (lf 16577781943) (lf 16577781943))) (node (node (lf 7896026202252887867526) (lf 136349643374616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14161584323) (lf 125351036977210) (lf 14161584323) (lf 14161584323)) (node (lf 123709957996704) (lf 9150612004428334268512) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375389) (lf 7010555469509138186272) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 8855473066865280729112) (lf 14966579355) (lf 14966579355)) (node (lf 129206375243971) (lf 126450682888256) (lf 129206375243971) (lf 129206375243971)) (node (lf 132506789404901) (lf 87970057289736) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375457) (lf 1044939578295173158) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 1116976279532273688) (lf 111063828348996) (lf 13221601413)) (node (lf 11879702699) (lf 126458199326806) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 1144034160575987784) (lf 6107586627) (lf 6107586627)) (node (lf 132506789224625) (lf 7231979437793722482700) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805715081) (lf 131948912115723) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 1144014369366540342) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 9150566961834990714964) (lf 6510321741) (lf 6510321741)) (node (lf 1007707) (lf 1044923084546768918) (lf 1007707) (lf 1007707))) (node (node (lf 101715094462601) (lf 1080947480969297944) (lf 101715094462601) (lf 101715094462601)) (node (lf 55530505150469) (lf 981896874993221690) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772442819) (lf 9372063014101892137072) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 108862389141536) (lf 3522871) (lf 3522871))) (node (node (lf 123705863954585) (lf 125356540198966) (lf 123705863954585) (lf 123705863954585)) (node (lf 51132458639373) (lf 1026937269984591936) (lf 51132458639373) (lf 51132458639373)) (node (lf 61030076604459) (lf 855785093397463048) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 8781505956480817807402) (lf 3359083) (lf 3359083)))) (node (node (node (lf 79791760533807327459983364) (lf 14228217940) (lf 130855440597066) (lf 79791760533807327459983364)) (node (lf 7583703057) (lf 136354475212896) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726246480931749908) (lf 1080992560946430024) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 6272586620770541846548) (lf 811059) (lf 811059))) (node (node (lf 10403111059) (lf 1117010364661170262) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957843482) (lf 9371900852629469298742) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 105784551419033653416149022) (lf 8855491114249139077204) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 140204243271902) (lf 6051252716781923729434) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 120407194820755) (lf 981868287690866712) (lf 120407194820755) (lf 120407194820755)) (node (lf 1630279) (lf 1053959967663112250) (lf 1630279) (lf 1630279)) (node (lf 127558718603428) (lf 15570763893) (lf 127558718603428) (lf 127558718603428)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567))) (node (node (lf 12013854883) (lf 16107044922) (lf 12013854883) (lf 12013854883)) (node (lf 6376005711) (lf 1053965465221333056) (lf 6376005711) (lf 6376005711)) (node (lf 7584194661) (lf 1044943974328483848) (lf 7584194661) (lf 7584194661)) (node (lf 3473779) (lf 104465416306736) (lf 3473779) (lf 3473779)))) (node (node (node (lf 79174300680324) (lf 16643981323) (lf 79174300680324) (lf 79174300680324)) (node (lf 1515699) (lf 100060390441014) (lf 1515699) (lf 1515699)) (node (lf 135804653068487) (lf 9371909871923351961676) (lf 135804653068487) (lf 135804653068487)) (node (lf 8121147479) (lf 1044923084412551188) (lf 8121147479) (lf 8121147479))) (node (node (lf 14295408773) (lf 1117024658043895920) (lf 14295408773) (lf 14295408773)) (node (lf 105015575691422) (lf 9150611981338590085174) (lf 105015575691422) (lf 105015575691422)) (node (lf 9371954918371161194702) (lf 9372062999808240975958) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3178765) (lf 127555698114586) (lf 3178765) (lf 3178765))) (node (node (lf 1279072873453092876) (lf 8265105198911463276568) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 44535120453701) (lf 1053968763756265530) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805324288199) (lf 81372987424776) (lf 135805324288199) (lf 135805324288199)) (node (lf 3424597) (lf 15570599972) (lf 3424597) (lf 3424597))) (node (node (lf 127005875298467) (lf 14227767368) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 963882476215304264) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567638062) (lf 6051225687487578062860) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3441021) (lf 12752191550) (lf 3441021) (lf 3441021)))))) (node (node (node (node (node (lf 1138821) (lf 3383707) (lf 999906881764573252) (lf 1138821)) (node (lf 1035927981531652230) (lf 15435874376) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 62127843418185) (lf 1053954470104891464) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 7231817308207136849932) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187979) (lf 100064618348598) (lf 1187979) (lf 1187979)) (node (lf 12013838485) (lf 1008906378532044854) (lf 12013838485) (lf 12013838485)) (node (lf 1108007568553951382) (lf 9371927886321861476428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798679) (lf 91269397528596) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 10201071640) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1144019320927797406) (lf 8855491097756464660534) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 9371950412022486253726) (lf 8634103167064992415834) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3260687) (lf 122056126218266) (lf 3260687) (lf 3260687))) (node (node (lf 2080595991) (lf 8412697165899917639704) (lf 2080595991) (lf 2080595991)) (node (lf 1477224663142154248) (lf 1117021358502264890) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 127008828350631) (lf 8191029983444245594120) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 7305703377987562766374) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1409359877) (lf 83571943997464) (lf 108864402407486) (lf 1409359877)) (node (lf 128654538793098) (lf 119860995244116) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069898670284) (lf 1035945568885194824) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 9372026984762097385646) (lf 1044926382410612748) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3288473613) (lf 9328721984) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 1144014369366474806) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410684874907) (lf 9372062994310682837068) (lf 120410684874907) (lf 120410684874907)) (node (lf 206716307161204) (lf 1044942875622146068) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13745439023113) (lf 7527091320773662916632) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 116553870278714) (lf 14161633475) (lf 14161633475)) (node (lf 7181475939) (lf 9150621013826612281444) (lf 7181475939) (lf 7181475939)) (node (lf 3457321) (lf 891813892027105312) (lf 3457321) (lf 3457321))) (node (node (lf 1318945) (lf 9150666008041444212760) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 954875276826345536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 1044925282630533128) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375461) (lf 1044943976341749798) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 475143) (lf 15570862148) (lf 1105927)) (node (lf 12819226795) (lf 123159932829786) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 1117015860944044104) (lf 14698602707) (lf 14698602707)) (node (lf 132506722107568) (lf 1044942875085275148) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 14027202705) (lf 1008918476045942860) (lf 14027202705) (lf 14027202705)) (node (lf 12416639129) (lf 8412634131997808754742) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 8855446078252865290324) (lf 1826911) (lf 1826911)) (node (lf 893021) (lf 1044931880639922198) (lf 893021) (lf 893021))) (node (node (lf 720660063086346376) (lf 954846689523925016) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377182403) (lf 1117004865827602490) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930162274341) (lf 10738376736) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506491) (lf 8191291205416773091360) (lf 3506491) (lf 3506491))) (node (node (lf 1008894837821472912) (lf 139650191573046) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082829) (lf 981902372551442496) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407411962059) (lf 127555697967112) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342701) (lf 15570649130) (lf 3342701) (lf 3342701)))) (node (node (node (lf 83572548509830) (lf 15301959780) (lf 15973810286) (lf 83572548509830)) (node (lf 131953275027600) (lf 139653278580836) (lf 131953275027600) (lf 131953275027600)) (node (lf 117112082825364) (lf 1144050653250650184) (lf 117112082825364) (lf 117112082825364)) (node (lf 2023603) (lf 7674539170375017906196) (lf 2023603) (lf 2023603))) (node (node (lf 7748434236364146507923) (lf 1080983766396960858) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356244511) (lf 9371909859828724056118) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195679) (lf 9372062998708729348180) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195139) (lf 7231844337501482516506) (lf 3195139) (lf 3195139))) (node (node (lf 981871590588432522) (lf 8412634115505134338072) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217785703672605851654) (lf 1080983764853276730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 1900667) (lf 65428391780423) (lf 65428391780423)) (node (lf 3293511) (lf 12349374500) (lf 3293511) (lf 3293511))) (node (node (lf 1351717) (lf 14227767360) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 1053967664244621376) (lf 7449731143) (lf 7449731143)) (node (lf 62129856929895) (lf 15570370568) (lf 62129856929895) (lf 62129856929895)) (node (lf 3408249) (lf 108863462883376) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 13289062470) (lf 1204359)) (node (lf 3288653833) (lf 17046683720) (lf 3288653833) (lf 3288653833)) (node (lf 53331750363153) (lf 963886874261880904) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 6051252709085342334988) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695889) (lf 1035927978913873974) (lf 1695889) (lf 1695889)) (node (lf 1351829) (lf 1116992771199549494) (lf 1351829) (lf 1351829)) (node (lf 1794139) (lf 9371954907919625748556) (lf 1794139) (lf 1794139)) (node (lf 16712130791) (lf 96766955749396) (lf 16712130791) (lf 16712130791))) (node (node (lf 100615985504407) (lf 117657945423896) (lf 100615985504407) (lf 100615985504407)) (node (lf 1441187619047604256) (lf 9372062982216054931510) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1585320401457348688) (lf 9371981937213971415130) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227927) (lf 90170691190816) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 8486511163792654336024) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 1144050653250650170) (lf 58829979623499) (lf 58829979623499)) (node (lf 135805189808295) (lf 84671522357256) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440987) (lf 882806693175001126) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630618117) (lf 963853892201398296) (lf 114361960628286) (lf 4630618117)) (node (lf 7449485359) (lf 128657088397396) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898653840) (lf 1144031961552699464) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129722499121) (lf 1044931879968833548) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 3288604689) (lf 136348770959424) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 981884780365283382) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 8855401042256591503444) (lf 120410617757850) (lf 120410617757850)) (node (lf 16712122600) (lf 15570468884) (lf 16712122600) (lf 16712122600))) (node (node (lf 1261025489527685128) (lf 8855256894083166552088) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 55530505150531) (lf 125351037042746) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504023779) (lf 9372063007504822370404) (lf 15504023779) (lf 15504023779)) (node (lf 3260715) (lf 7231979448788838760480) (lf 3260715) (lf 3260715))) (node (node (lf 2214797329) (lf 12214337590) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 1026932871938015296) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549880548) (lf 1044926382142177288) (lf 136355549880548) (lf 136355549880548)) (node (lf 3506533) (lf 1071984265803972646) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 1138752) (lf 114362497499206) (lf 581639)) (node (lf 16040583343) (lf 131956025983066) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1080989262411497544) (lf 14698569875) (lf 14698569875)) (node (lf 1007735) (lf 15570403340) (lf 1007735) (lf 1007735))) (node (node (lf 1812111379) (lf 1008922874092453972) (lf 1812111379) (lf 1812111379)) (node (lf 136351858475160) (lf 7896161326730020814902) (lf 136351858475160) (lf 136351858475160)) (node (lf 53332690034719) (lf 8855464092651374805076) (lf 53332690034719) (lf 53332690034719)) (node (lf 14093884496544902529118) (lf 104463671476246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 828750302635262088) (lf 1035911484024553496) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 125908377182341) (lf 1008922871206674490) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076771388835266596) (lf 101166881923120) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 828753601907441700) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 14227767354) (lf 2886000675) (lf 2886000675)) (node (lf 936861435992506508) (lf 1008926169741606976) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 130857656139946) (lf 104462731952136) (lf 130857656139946) (lf 130857656139946)) (node (lf 3408241) (lf 891813893100847152) (lf 3408241) (lf 3408241)))) (node (node (node (lf 614411) (lf 15704342539) (lf 614411) (lf 614411)) (node (lf 3691405347) (lf 131957099724906) (lf 3691405347) (lf 3691405347)) (node (lf 52232641470535) (lf 8486457149184428113996) (lf 52232641470535) (lf 52232641470535)) (node (lf 135255098540210) (lf 6272613642368306118676) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5704425477) (lf 1080990363466727526) (lf 5704425477) (lf 5704425477)) (node (lf 69823216705591) (lf 8855419040162426601526) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 8486529212276024311894) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 828752501724708890) (lf 3350935) (lf 3350935))) (node (node (lf 1812111373) (lf 8412670144302153367576) (lf 1812111373) (lf 1812111373)) (node (lf 127008023044291) (lf 1080987063388209210) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400238163494748198) (lf 828739306377019400) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342667) (lf 104464611000356) (lf 3342667) (lf 3342667))) (node (node (lf 15369281669) (lf 15301640256) (lf 15369281669) (lf 15369281669)) (node (lf 14966989007) (lf 1117019159478976576) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 6124985642184786214924) (lf 69826572574823) (lf 69826572574823)) (node (lf 3506553) (lf 122057602613296) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335435) (lf 126452897726475) (lf 127557308973136) (lf 1335435)) (node (lf 1400875) (lf 123158993305676) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 1035944469373550664) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 131407411994799) (lf 7010483400919983849484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1302663) (lf 1144014369366392839) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 954863182198341686) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 9371972922318135263308) (lf 52232909840411) (lf 52232909840411)) (node (lf 17114783959) (lf 12349243412) (lf 17114783959) (lf 17114783959))) (node (node (lf 118209782210711) (lf 126454038577176) (lf 118209782210711) (lf 118209782210711)) (node (lf 6644392003) (lf 117653516058682) (lf 6644392003) (lf 6644392003)) (node (lf 123710025113761) (lf 9150666044325327929434) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424537) (lf 91270202834976) (lf 3424537) (lf 3424537))) (node (node (lf 14966595743) (lf 9371954879332323426328) (lf 14966595743) (lf 14966595743)) (node (lf 120410416455883) (lf 119852807815232) (lf 120410416455883) (lf 120410416455883)) (node (lf 9076843046387410583718) (lf 828750301493461000) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277151) (lf 127555698212902) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221568645) (lf 1035911486239457304) (lf 130854635290686) (lf 13221568645)) (node (lf 4228243495) (lf 119861129461846) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 1053962166686400584) (lf 5704933443) (lf 5704933443)) (node (lf 132507192074449) (lf 936849886958714892) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10805715085) (lf 123154362794056) (lf 10805715085) (lf 10805715085)) (node (lf 135802505322647) (lf 1053942375476953142) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869901) (lf 8412697198885266473044) (lf 6241869901) (lf 6241869901)) (node (lf 16712007864) (lf 828750302432985110) (lf 16712007864) (lf 16712007864))) (node (node (lf 101715094462613) (lf 83567716024344) (lf 101715094462613) (lf 101715094462613)) (node (lf 55531042054213) (lf 136347495497786) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772475619) (lf 9372063008604333998182) (lf 15772475619) (lf 15772475619)) (node (lf 3408183) (lf 104464342564896) (lf 3408183) (lf 3408183))) (node (node (lf 6510092321) (lf 117659958689846) (lf 6510092321) (lf 6510092321)) (node (lf 59928551710789) (lf 963886874261880896) (lf 59928551710789) (lf 59928551710789)) (node (lf 61030211084331) (lf 7010555456314998652936) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457383) (lf 12349423658) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 13690830859) (lf 114362765934666) (lf 1630343)) (node (lf 7583703087) (lf 126458870415456) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262509879364) (lf 1080990361923141704) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007715) (lf 1044917586854330388) (lf 1007715) (lf 1007715))) (node (node (lf 10403094675) (lf 1008923973335646294) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 8486457137089800208438) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 8855473099850629562452) (lf 52232909938767) (lf 52232909938767)) (node (lf 140204310388927) (lf 114359276273686) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6107389979) (lf 1143997876692058136) (lf 6107389979) (lf 6107389979)) (node (lf 1026937276495052932) (lf 1080980466318344250) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 125909316706469) (lf 104465953628222) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473729) (lf 828755800930730020) (lf 3473729) (lf 3473729))) (node (node (lf 12013838499) (lf 15301640250) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 1144034160575987776) (lf 1695823) (lf 1695823)) (node (lf 7584194667) (lf 107761266884616) (lf 7584194667) (lf 7584194667)) (node (lf 3359091) (lf 1071957878195994672) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1663115) (lf 16107044875) (lf 1663115) (lf 1663115)) (node (lf 1466515) (lf 139654083887216) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 9371900864724097204300) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023543) (lf 7305631310497920057364) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 1080992562489983082) (lf 10268876933) (lf 10268876933)) (node (lf 96114251522628260181950494) (lf 9371954895824997842998) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612319) (lf 9371981935014948159574) (lf 140202699612319) (lf 140202699612319)) (node (lf 3547567) (lf 855785094605422618) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888104259596) (lf 9150539907251877609496) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 1035945575395639430) (lf 1080989262411497530) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 135805726957799) (lf 5903624711100845686792) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342673) (lf 108862657576996) (lf 3342673) (lf 3342673))) (node (node (lf 6912598055) (lf 16643981376) (lf 6912598055) (lf 6912598055)) (node (lf 16040714443) (lf 1144046255204073536) (lf 16040714443) (lf 16040714443)) (node (lf 69826438291535) (lf 7305577262904345001996) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375485) (lf 882809992917844030) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1597603) (lf 819738704125280280) (lf 127558248497246) (lf 1597603)) (node (lf 10994736874783047434250) (lf 131955086458956) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 132506252353741) (lf 1144030862041055304) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773452463) (lf 87970325725196) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695903) (lf 131950455947322) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 1026920777310011446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584816600607743361050) (lf 8855491109851092566092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16577650871) (lf 104463537258516) (lf 16577650871) (lf 16577650871))) (node (node (lf 7896026205551489900678) (lf 139648178307096) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 15235326147) (lf 126450682822714) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 9150621011627589025888) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391773) (lf 96767761055776) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 9150620972045170425880) (lf 12819095703) (lf 12819095703)) (node (lf 129207314784459) (lf 128649974579264) (lf 129207314784459) (lf 129207314784459)) (node (lf 136904835916005) (lf 1044923083607244808) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408225) (lf 8781505954281794551846) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 1116976279800709144) (lf 1044946177378304068) (lf 11074183301)) (node (lf 11879702695) (lf 128657222615126) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1026943867054456904) (lf 14430150867) (lf 14430150867)) (node (lf 132507124957392) (lf 7305766414088694906892) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11879456905) (lf 131950724382792) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 7822338321638029361206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794717) (lf 9371927890719907987540) (lf 794717) (lf 794717)) (node (lf 1007675) (lf 90170020102166) (lf 1007675) (lf 1007675))) (node (node (lf 88520954912905) (lf 1116976278525132824) (lf 88520954912905) (lf 88520954912905)) (node (lf 55531042021381) (lf 1008918473160097850) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442787) (lf 855758703843328008) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 8191246169420499304480) (lf 3359035) (lf 3359035))) (node (node (lf 123705863905425) (lf 126456051843126) (lf 123705863905425) (lf 123705863905425)) (node (lf 59928551661581) (lf 1035944469373550656) (lf 59928551661581) (lf 59928551661581)) (node (lf 109412288176133265261609034) (lf 882806691161735176) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391851) (lf 107763548586026) (lf 3391851) (lf 3391851)))) (node (node (node (lf 684626317392527492) (lf 14362435670) (lf 122059750096976) (lf 684626317392527492)) (node (lf 62126769446929) (lf 139653010145376) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544308438262509764628) (lf 1117021358502264904) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 679987) (lf 828747003763834900) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 1008926172627337306) (lf 12013723795) (lf 12013723795)) (node (lf 11585104749883086422042) (lf 8043744286519220420662) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424395685918) (lf 9150639019429028773972) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 140204243271870) (lf 6125039693076896153626) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 86871821664394) (lf 1008889885857742872) (lf 86871821664394) (lf 86871821664394)) (node (lf 56629748359235) (lf 1117010363385823290) (lf 56629748359235) (lf 56629748359235)) (node (lf 1044961022799544484) (lf 15570763899) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3178821) (lf 1044931881579446308) (lf 3178821) (lf 3178821))) (node (node (lf 15235080355) (lf 16643981370) (lf 15235080355) (lf 15235080355)) (node (lf 7449747535) (lf 1080987063388209216) (lf 7449747535) (lf 7449747535)) (node (lf 7584194637) (lf 111059801817096) (lf 7584194637) (lf 7584194637)) (node (lf 3506547) (lf 8191210149419573297200) (lf 3506547) (lf 3506547)))) (node (node (node (lf 918813498284261508) (lf 16644137080) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416606373) (lf 918834384642457654) (lf 12416606373) (lf 12416606373)) (node (lf 122609976533143) (lf 8265123241897275113548) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147447) (lf 7010501419716539875348) (lf 8121147447) (lf 8121147447))) (node (node (lf 954846693886673028) (lf 1144046255808168048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650796011694) (lf 9371972910223507357750) (lf 139650796011694) (lf 139650796011694)) (node (lf 8265145767599913156766) (lf 8412724223781565628506) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326221) (lf 7305766421785276301338) (lf 3326221) (lf 3326221))) (node (node (lf 2214846491) (lf 8634040080386325397528) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 1080990361923141690) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288167) (lf 1044916486537379848) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473749) (lf 130852890460196) (lf 3473749) (lf 3473749))) (node (node (lf 127005875364007) (lf 14362001480) (lf 127005875364007) (lf 127005875364007)) (node (lf 1712209) (lf 981896874993221704) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332299202606) (lf 6125012663782550487052) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473789) (lf 127556101013566) (lf 3473789) (lf 3473789)))))) (node (node (node (node (node (lf 1204357) (lf 3408255) (lf 127556503666756) (lf 1204357)) (node (lf 8486322024707295297670) (lf 15704342600) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192781) (lf 1080976068271767624) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 7305604284502109274124) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187975) (lf 100064618414134) (lf 1187975) (lf 1187975)) (node (lf 1515685) (lf 1026920777309962294) (lf 1515685) (lf 1515685)) (node (lf 1108003719927611542) (lf 8412724216084984234060) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986798647) (lf 1044926382947483668) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279848181766) (lf 10201137176) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 35738356162593) (lf 9150639002936354357302) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 9150612001129799385178) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 15570518042) (lf 3293455) (lf 3293455))) (node (node (lf 4228112411) (lf 9150566928849641881624) (lf 4228112411) (lf 4228112411)) (node (lf 1477224663142137864) (lf 1144042956669141050) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 135805726941383) (lf 1044917586049024008) (lf 135805726941383) (lf 135805726941383)) (node (lf 3490135) (lf 96768163708966) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 918817895927611416) (lf 8191246185913173721150) (lf 2483101701)) (node (lf 128654337392778) (lf 123159530176596) (lf 128654337392778) (lf 128654337392778)) (node (lf 1008921229322190992) (lf 1053959967663112264) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9372022478413690945710) (lf 828759097855049740) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5435957261) (lf 117656804573248) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 918834384642572342) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 8043744303011894837332) (lf 122060489244874) (lf 122060489244874)) (node (lf 206716307161204) (lf 108861583835156) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 18143619768329) (lf 7822239225953552613400) (lf 18143619768329) (lf 18143619768329)) (node (lf 15235375299) (lf 117653516124218) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 8855491123045232099428) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 12349341728) (lf 3522857) (lf 3522857))) (node (node (lf 2214846489) (lf 9372026936926361485336) (lf 2214846489) (lf 2214846489)) (node (lf 8634004080183119200394) (lf 963882476215304256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131957033582820) (lf 828753600028393480) (lf 131957033582820) (lf 131957033582820)) (node (lf 3391845) (lf 114360350015526) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 475147) (lf 130855037943876) (lf 73735)) (node (lf 16040452267) (lf 125358956118106) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1144037459110920264) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 108861046964236) (lf 974965) (lf 974965))) (node (node (lf 7674638256168252833928) (lf 1080976069815566412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 8486421108292781178934) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034775) (lf 9150593983432754987092) (lf 53332690034775) (lf 53332690034775)) (node (lf 1711434936395595868) (lf 855785094336987158) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 828750302635278484) (lf 963853888912883736) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 125908377247941) (lf 1144026463994478650) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604257418382426180) (lf 1071944680097038368) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522875) (lf 8781587015776552484896) (lf 3522875) (lf 3522875))) (node (node (lf 123156108083344) (lf 524346) (lf 123156108083344) (lf 123156108083344)) (node (lf 112713566560397) (lf 1026938369496236096) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411962027) (lf 1071957875511640072) (lf 131407411962027) (lf 131407411962027)) (node (lf 3285391) (lf 130853293113386) (lf 3285391) (lf 3285391)))) (node (node (node (lf 106507) (lf 15435874311) (lf 106507) (lf 106507)) (node (lf 16107577488) (lf 131956831289446) (lf 16107577488) (lf 16107577488)) (node (lf 117112082825364) (lf 8043735291414593568844) (lf 117112082825364) (lf 117112082825364)) (node (lf 1859795) (lf 84672327663636) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1117012563684425818) (lf 1220629) (lf 1220629)) (node (lf 69823350956091) (lf 8265123229802647207990) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 8634058128869695373398) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227907) (lf 7305631313796454940698) (lf 3227907) (lf 3227907))) (node (node (lf 2214813717) (lf 9150503878454858579992) (lf 2214813717) (lf 2214813717)) (node (lf 98531217821735768226848774) (lf 1117012562409111610) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 5460866824533992112136) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 127555698196516) (lf 3342663) (lf 3342663))) (node (node (lf 6778298403) (lf 14362001472) (lf 6778298403) (lf 6778298403)) (node (lf 7449862223) (lf 1080989262411497536) (lf 7449862223) (lf 7449862223)) (node (lf 69826572574827) (lf 130851011411976) (lf 69826572574827) (lf 69826572574827)) (node (lf 3424633) (lf 1044943977012838448) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1335431) (lf 3539327) (lf 127556637884486) (lf 1335431)) (node (lf 3288637449) (lf 116561923440716) (lf 3288637449) (lf 3288637449)) (node (lf 62128917192721) (lf 981901273039798344) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203907735727) (lf 6125039685380314759180) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302667) (lf 1080963975187660854) (lf 1302667) (lf 1302667)) (node (lf 101167016476820) (lf 1144014369366425654) (lf 101167016476820) (lf 101167016476820)) (node (lf 52233044189211) (lf 8634103159368411021388) (lf 52233044189211) (lf 52233044189211)) (node (lf 16712130775) (lf 1044931880505704468) (lf 16712130775) (lf 16712130775))) (node (node (lf 118209782161559) (lf 119856968712216) (lf 118209782161559) (lf 118209782161559)) (node (lf 175926222913568) (lf 4832362554) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457348640) (lf 8855491117547673960538) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3277079) (lf 1044925284241145888) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 8634085116382599184408) (lf 10805829787) (lf 10805829787)) (node (lf 58829979639883) (lf 112155286896704) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266394310) (lf 6051252706886319079432) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473755) (lf 891813892429758502) (lf 3473755) (lf 3473755)))) (node (node (node (lf 9463472261) (lf 1008889888475185176) (lf 8191291221909447508030) (lf 9463472261)) (node (lf 3154468903) (lf 131955623329876) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1008926169741606984) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171728) (lf 855785093665898508) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5436088337) (lf 112159514787912) (lf 5436088337) (lf 5436088337)) (node (lf 105015642841239) (lf 1008906378532159542) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 9150548947436481200212) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 136905708339384) (lf 5903651740395191353366) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1261025489527668744) (lf 9150404799263056248856) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 55531042021443) (lf 126450682888250) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 8855491124144743727206) (lf 15772459235) (lf 15772459235)) (node (lf 3309867) (lf 7305766425083811184672) (lf 3309867) (lf 3309867))) (node (node (lf 4362346521) (lf 12214403126) (lf 4362346521) (lf 4362346521)) (node (lf 1679437) (lf 1035940071326974016) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 828755799051681800) (lf 1925227) (lf 1925227)) (node (lf 3359079) (lf 828759099868315690) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1122439) (lf 1105992) (lf 1044949476047454278) (lf 1122439)) (node (lf 8781505959783715651750) (lf 136354072559706) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043744303020015894674) (lf 1117018059967332424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974947) (lf 5682272796012252938260) (lf 974947) (lf 974947))) (node (node (lf 5570207763) (lf 1035944471588290644) (lf 5570207763) (lf 5570207763)) (node (lf 34638576115755) (lf 8043735279319965663286) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701911) (lf 9150611997831264501844) (lf 69825498701911) (lf 69825498701911)) (node (lf 14093884496544902529086) (lf 107762206408726) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 1053925882802470936) (lf 1269787) (lf 1269787)) (node (lf 1026937276964839618) (lf 1026937269984591930) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13134604257418382180388) (lf 855780694075883568) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3375425) (lf 7305658340891777351716) (lf 3375425) (lf 3375425))) (node (node (lf 3422904355) (lf 14362001466) (lf 3422904355) (lf 3422904355)) (node (lf 114362968260748) (lf 1026940568519524416) (lf 114362968260748) (lf 114362968260748)) (node (lf 130857655943338) (lf 8191210127429340741640) (lf 130857655943338) (lf 130857655943338)) (node (lf 3457393) (lf 936849889374634032) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1155211) (lf 15704612970) (lf 1155211) (lf 1155211)) (node (lf 3691405331) (lf 136355146301546) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 8634031101774372962380) (lf 52232641372183) (lf 52232641372183)) (node (lf 991349) (lf 828750302298767380) (lf 991349) (lf 991349))) (node (node (lf 10268876947) (lf 1080990363735162982) (lf 10268876947) (lf 10268876947)) (node (lf 69823216672815) (lf 9150566945342316298294) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862815) (lf 9150611998930776129622) (lf 140202833862815) (lf 140202833862815)) (node (lf 3449251) (lf 828759098794573850) (lf 3449251) (lf 3449251))) (node (node (lf 2214764557) (lf 8486457120597125791768) (lf 2214764557) (lf 2214764557)) (node (lf 127008023109831) (lf 1117015860944044090) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777123) (lf 76974940848136) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457357) (lf 1044939578160955428) (lf 3457357) (lf 3457357))) (node (node (lf 125355399856260) (lf 15435874368) (lf 125355399856260) (lf 125355399856260)) (node (lf 16040730831) (lf 1144040757645852736) (lf 16040730831) (lf 16040730831)) (node (lf 69826438324327) (lf 6272559594774731063308) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539321) (lf 15570698288) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597579) (lf 131950455947275) (lf 14899675230) (lf 1597579)) (node (lf 58827831894059) (lf 125358016593996) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573325) (lf 1053958868151468104) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 7231844329804901122060) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1433735) (lf 9328656442) (lf 1433735) (lf 1433735)) (node (lf 11437260579116744491030) (lf 963870381587300406) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584825608357357961290) (lf 8855473095452583051340) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17114783927) (lf 127555698065428) (lf 17114783927) (lf 17114783927))) (node (node (lf 6715326495144419672198) (lf 128653061865496) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 13356277955) (lf 119852807749690) (lf 13356277955) (lf 13356277955)) (node (lf 15101313232) (lf 9372026973210245202010) (lf 15101313232) (lf 15101313232)) (node (lf 3490073) (lf 1044926383752790048) (lf 3490073) (lf 3490073))) (node (node (lf 10671579287) (lf 9150611964845915668504) (lf 10671579287) (lf 10671579287)) (node (lf 129206509478091) (lf 123151745351744) (lf 129206509478091) (lf 129206509478091)) (node (lf 9076870068535266164902) (lf 7010483398720960593928) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 7231979452087373643814) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 1053925885017407512) (lf 108864805060676) (lf 10000375941)) (node (lf 7449468967) (lf 123159664394326) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1080983764853276744) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074417) (lf 12349177868) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879456909) (lf 126452897726536) (lf 11879456909) (lf 11879456909)) (node (lf 135801968320663) (lf 1080963973643829302) (lf 135801968320663) (lf 135801968320663)) (node (lf 761947) (lf 8486484175180238897236) (lf 761947) (lf 761947)) (node (lf 1040507) (lf 7010483406417541988374) (lf 1040507) (lf 1040507))) (node (node (lf 88520954929289) (lf 981868287690752024) (lf 88520954929289) (lf 88520954929289)) (node (lf 55530236715013) (lf 139646433034298) (lf 55530236715013) (lf 55530236715013)) (node (lf 15504007363) (lf 9150666053121420951658) (lf 15504007363) (lf 15504007363)) (node (lf 3424567) (lf 107762877497376) (lf 3424567) (lf 3424567))) (node (node (lf 53330676293657) (lf 119858981978166) (lf 53330676293657) (lf 53330676293657)) (node (lf 59928551710733) (lf 981901273039798336) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930565173291) (lf 96766150443016) (lf 59930565173291) (lf 59930565173291)) (node (lf 3506535) (lf 127555698245674) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1122313) (lf 13691347020) (lf 122059347443786) (lf 1122313)) (node (lf 4362477585) (lf 128657893703776) (lf 4362477585) (lf 4362477585)) (node (lf 12544308438262509879316) (lf 1117019159478976584) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007699) (lf 6051225691885624573972) (lf 1007699) (lf 1007699))) (node (node (lf 12013707411) (lf 1080981567373705302) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909034) (lf 8855392018564662329398) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451415) (lf 9150621005030519259220) (lf 69825364451415) (lf 69825364451415)) (node (lf 140204310257855) (lf 15570485270) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 50031738740763) (lf 954846689523990552) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 1117009263874179130) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108474179749) (lf 104465953677374) (lf 128108474179749) (lf 128108474179749)) (node (lf 3506497) (lf 828759099465662500) (lf 3506497) (lf 3506497))) (node (node (lf 15235063971) (lf 15435874362) (lf 15235063971) (lf 15235063971)) (node (lf 5436465227) (lf 1026943867054456896) (lf 5436465227) (lf 5436465227)) (node (lf 7315742821) (lf 1044942874816839688) (lf 7315742821) (lf 7315742821)) (node (lf 3391859) (lf 7231979457584931782704) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155085) (lf 16107266160) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 139654620758136) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 8412679180088710447180) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 7674566191972782178324) (lf 8523817079) (lf 8523817079))) (node (node (lf 117108257235077) (lf 1080992562758418538) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551833775) (lf 8486529194683838267446) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699579599) (lf 9150639020528540401750) (lf 140202699579599) (lf 140202699579599)) (node (lf 3383707) (lf 909828290133966874) (lf 3383707) (lf 3383707))) (node (node (lf 1279072873855795220) (lf 9371900836136794882072) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 1035945575865442438) (lf 1117018059967332410) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 131407277777095) (lf 828743704423596040) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375445) (lf 114360215797796) (lf 3375445) (lf 3375445))) (node (node (lf 6912663591) (lf 17046683712) (lf 6912663591) (lf 6912663591)) (node (lf 14966972615) (lf 1144050653250650176) (lf 14966972615) (lf 14966972615)) (node (lf 69826438291503) (lf 81373255860236) (lf 69826438291503) (lf 69826438291503)) (node (lf 3391869) (lf 891817192172601406) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 7158066364012550996100) (lf 819738704393715736) (lf 130857454469230) (lf 7158066364012550996100)) (node (lf 129204361715875) (lf 136353133035596) (lf 129204361715875) (lf 129204361715875)) (node (lf 123709085556881) (lf 981902372551442504) (lf 123709085556881) (lf 123709085556881)) (node (lf 9372026984762366017742) (lf 8781370831999322030092) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1695919) (lf 131950724382778) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503480342) (lf 1035927976698970166) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066955) (lf 9150639015030982262860) (lf 122610245066955) (lf 122610245066955)) (node (lf 9372063017957162926262) (lf 1044939577087213588) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 7896026205551422750854) (lf 819738698957897752) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 13624729795) (lf 131948912050234) (lf 13624729795) (lf 13624729795)) (node (lf 15101198496) (lf 9150639026026098540640) (lf 15101198496) (lf 15101198496)) (node (lf 3440925) (lf 1044931881311010848) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 9371981900930087698456) (lf 14966579351) (lf 14966579351)) (node (lf 129206509461699) (lf 131948912115776) (lf 129206509461699) (lf 129206509461699)) (node (lf 136905372803303) (lf 828752500516749320) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440993) (lf 107763280150566) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 12214255623) (lf 114362363281476) (lf 13221666949)) (node (lf 12819243183) (lf 131955757547606) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1035951066443415624) (lf 14698586323) (lf 14698586323)) (node (lf 132507124957360) (lf 104463000387596) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 14026940553) (lf 136348770959432) (lf 14026940553) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 7896125297933001785398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 8412724220483030745172) (lf 6241820749) (lf 6241820749)) (node (lf 1007725) (lf 91269531746326) (lf 1007725) (lf 1007725))) (node (node (lf 101715094446217) (lf 1143997876692008984) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681079912863791333380) (lf 1026932871938015290) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8634112179769926238370) (lf 720658411603361814) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 8781541979780278698016) (lf 3391803) (lf 3391803))) (node (node (lf 88521290481808) (lf 128655075131446) (lf 88521290481808) (lf 88521290481808)) (node (lf 100344827939109294114947140) (lf 1053958868151468096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 109412288176133265261609002) (lf 891813890416492552) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3441003) (lf 1044942877098541098) (lf 3441003) (lf 3441003)))) (node (node (node (lf 684626317392527492) (lf 14630469643) (lf 15570960464) (lf 684626317392527492)) (node (lf 11879694480) (lf 128658162139236) (lf 11879694480) (lf 11879694480)) (node (lf 117112149942421) (lf 1144042956669141064) (lf 117112149942421) (lf 117112149942421)) (node (lf 111830139851395718072385586) (lf 7010456383720266088468) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 1026940571136852058) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 8412679167994082541622) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 9371999948313946046548) (lf 123710025195735) (lf 123710025195735)) (node (lf 140204243140798) (lf 6272613645666841002010) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 981871590588432522) (lf 1026904284635660312) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 47834058006599) (lf 1144031961552699450) (lf 47834058006599) (lf 47834058006599)) (node (lf 125909249589412) (lf 130854232744046) (lf 125909249589412) (lf 125909249589412)) (node (lf 3162439) (lf 855785095276511268) (lf 3162439) (lf 3162439))) (node (node (lf 12013887651) (lf 17046683706) (lf 12013887651) (lf 12013887651)) (node (lf 5302214727) (lf 1117015860944044096) (lf 5302214727) (lf 5302214727)) (node (lf 7315693645) (lf 114358336749576) (lf 7315693645) (lf 7315693645)) (node (lf 3539315) (lf 1044939578966261808) (lf 3539315) (lf 3539315)))) (node (node (node (lf 112159850864778) (lf 17046683655) (lf 112159850864778) (lf 112159850864778)) (node (lf 12416606357) (lf 954863182198292534) (lf 12416606357) (lf 12416606357)) (node (lf 135804653068439) (lf 8412697194487219961932) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 90169885884436) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1144050654123114616) (lf 1237015) (lf 1237015)) (node (lf 139650796011678) (lf 8855473083357955145782) (lf 139650796011678) (lf 139650796011678)) (node (lf 9371954918371161194654) (lf 8855446081551400173658) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162383) (lf 104463939911706) (lf 3162383) (lf 3162383))) (node (node (lf 2214846487) (lf 9150548914451132366872) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 1117019159478976570) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608413863) (lf 6124994647185017716744) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490133) (lf 1071984265669754916) (lf 3490133) (lf 3490133))) (node (node (lf 819750800901554310) (lf 14630469704) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 53331750412361) (lf 1008918473160097864) (lf 53331750412361) (lf 53331750412361)) (node (lf 110621361574202983892762670) (lf 6272586616372495335436) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3506557) (lf 891820490707484740) (lf 3506557) (lf 3506557)))))))
set_option maxRecDepth 524288 in
private def p39366 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc03f411b80a2046a08cc0510231057e038815e82bb01c40ae416380e2058a1bac05506e90dde02a837686e301541b850f58d1a43d2862c31f218901860198060a37702fc8a8506f80a641ba8b6c24d22d946e602881910272045a89fc19100a204c489f51678a76007a03dc06f00f51d2e34786ac80c7013c09f80628e93048486c44d98072135603780b500f50bd626a916702121364388874b05e9135626b84d50e920bd21bcc05506f146de0ca8504a36b140428191b3888a12b28d8c6030dc11d2e3cb874aa35f133c51a476d8e9a1db28d6c0cb0246040a8d5c01b06ad46a60e881eea11701cc8454705963e2fd41768aa081071c1404151a7818a0fb40505159a2b201e237cc75f0df146963e9875b0eb20c3a8d1c073047602821d4c0750751452e041914b020946861598304a33f02dc8ce43ad80ea0eb28cec053047a02828cdc3ed0a091dce3b984128e131c24041519985160af237fc6ff01051d263a480828faf1fe43eb865ea32f0bb458b5195858a0af2899c09b012a44ca8c9c2e715051d2638287018f8e1d22131c63b04c51b9600080830e021b92397c7970e5d46461208626a14b18dc85247678e9a1d9a8acd1590105463e120863ca31b45f4187514583a245128c5c4b10872131c24c5189847e0c0210dc06b0435461e8bb918584221c943f551778cde45da8c1c2e706114606403873f8ff21cfa37ec7750e9a1bf28bfc0b704bd456e03780b722b545f63f387528ddb1bb43ba46a58d4a45ee36387e50ff21fda392c7d10e491a9e337843309661a9a379c6f30efd45e6216850ea2ef19dc3525121900e1e2e3fc878a8e570964184470d8e1a1caa39ec73d100a44823f3c7e90fcd1c1e38380828ef31fe43bc46f786121bdc39e5175883a190a368c681099e1b428b9c26b05da0b628b8c0b5228d200e4028803223145be52784d7148145b61f780a0a2af02cc8ab51378112023c89b516b80a2067415181168e53087404187010e5145a601990d8a2cf0124041914b02114596402873ca2c70274182405f8062017a846c65f0d8e42343ea51618da2457e363908d1005457683d87a4a27b197c89e87a4a2b700e403d47f38fe61ca28acc6ff0fe21bea8abc06f005e01ea8aac7670ddb020c37687088e071c0c041476181060d9438187e10ec1454e1f98504a2a300cc853514f80ea0fa4050514da296020a8a4d14901051c363f0870ca2971c343f08702a2931c143878102a28f01bc89b51458492014c15081fea2870614081405d809e01723afc7f10ebd1c063f9870082c301c40b051418112097a89fc0d3022d44f640287d4a27301cc89c50c380ea430a89dc8070f7b1fe43de5139848a08920b2c07101b6059289bc03700f544d6044808b060944ce0e881fea263014c12481d104011f3e31886f18de21f3a897c6770d9e44b683e86a2a25700d484f512980e2059283fc67720fd0bfe1fb851685fb0bfc04d82fca24f0274180473b8c121b7237ac6f50e7544960ed81dd0cd91a9e22b877f0d4e1bce37987eca24712f40d8850ea2431d3c185511f821e0afa88ec6790d45446e0aa8176a23319dc88050f7a1ee1cf2377c7e70dde1d4c18451178186070a88ac68506c611c2889c1a10602027c28151118d220b1c358510f8eae0c2a886c1d5003d1bde37b874ea21709645305109807207ba883c6830da14416185829b22071d3c399c8050e65440635b86d0a1ff03e423150fd82020a6a3ecc7d90cbd1c7e38f877b8fd21dea6d7c68b0db9362e6dd8daf05a6362a38bc6f30e2d43ee3c887a30e8943e63bb8789900a1e2287bc8050fc543d62cf86aca1e7030412f50f18dde1cdc14d50ef8932197c3c687e90fb143b623890eb8eee1e0e4028782a1d319b4873c019003614fa872c2450441438e1a383ca8f3f0e741e5442d8fce1fa43cf4425884a023421650e18d060ba414c50df8ce610c422a50dd800e006c1a850db83a6088286cc04f00c5428e18f90a2a1af01d41f8831f075943561fb819f08fa13f2869c05506e61a641b8405f809e02ec09e805ea1a31d8c387c7c70e1d433e1b990cd8ae215ec33650cb8126026400f50c98ce2153c863c6c70f521fa43fd41d583aa075c33644838d32120c02a83f106e5431602a83f106e1430e1f983aca18302ec0c88137037d42fe31e8645048242f61fd80a0a177036422750b98cc2199c24250b78176013c0a0805ca16b04c406980fca167021c0e3c095038507060e38089038142c634586b0a15f1454856c3ed085542ae04d81c2a1531a343584061809e02f403050a7809e0182852c0c104c9428e03a83f10749122624486630905426603a8319213142861f584ff80aa0c5c1b944fb89fe027427d509f809e02fc030509d87da140284dc04f07d60dca84cc3c307d20e9284bc3eb06e1425636383090fee1fe43a8509383da07ac00f5091896a1aec1c685d9211f125c3638789211b20143fa508b848e0892844c1d90441421e33786a50a9242163f287a78ff21e9a841c6bb096a0e3424e50818962126283fc6a50d9e41f63f1907b900a200a83cc66f0cf61a9a83bc2c90d61057e071815ea0eb19bc33e86a6a0e71104221801ea0e31af413582e105ad41be0ec8243040d41b625886bb098e10e424b506b8bba12ec1df506983ee0842351c66f0d45419e202840b1915) (ReplayFast.packedGroup 6 0x4b762188456a5b71e8440652d98ef6202296bc6770d4d4b5622284a8a5a7179c36752d1887e1182967c24721b54b3618f8372a5970a2435847bf8f461efa1acc68f25710d3e1a7800b06b14b263ee86f10c654b1e05c807ca58b0c641a852c38d5a4b06330855aa57f0a1c2ad52bd851e19a42af52bb8efe1fda95cc2cb0d614ade21f8462a56b1de43d385470cb21152959c43f08cd4ac617382daa54b19dc297839d094e4a942e552af887e4ab61a38466a5571a7424552a98d3a0af2953c43d08c94a962f184c50d99170e3ee87c10b854a8e333855b0ab2010418d8350a54310f4231529f868e11a294ec271051d4a6e1a3855ea53303540ae5297883a147a94ac69d021e0af2949c77b0e814a4629785caa51f0e74253528d8d3a043c242528b8a66007a944c77b08ad4a1e1228300a50b1f9435152838a6614c400f5281887e129a93fc663094d1706036806b0baa170293ec17924f7069428c52518966494293cc60f014149de8be830aa4eb107428b527387fa49c60d2851aa4df0934311526ba4d612aa936c32b079549ae33186df24d30664919526785be0c2a38dd1650e354996297855aa4c71dbc3c752618fce1efa92fc1b502f149768c5925b8f1a49663f386a2a4af0fb421180a0a4ab14942e1525387ea188a928c4330939493e34a86e2a49b01bc05a80a0a4970c5c1b847c58ad61ed43e251c187520eb418c83d28df3030c8e040478a6a172a014c02906fa0d9437c8046a4930df47f15247847e482a017c02f00f9491603884ed09c6028400691288943065c06d815c82bf12840af524381c20572920c0bd247f00d4853523d888a137c253523b829a045a91cc0d5246f063c0ae5235862e11f48f0523382ba058407184a6a46302f4032522f818a09928b3c53d22cd48b612092248b0f16042c3866ca45714fc3365229818206fa913c09b037d489631c8264a4471a5c36d522189d2145a90fc0c1037e026c12f521d86460c84336521ba19e0d4290cc3eb06e5485e21e8460a42b1ecc3c68496a427050403252118c1a1b6a907c433092d450604d9140a41b02f412f520b818a098a904c3f706f1481e05b9146a40b01440ce80a0a40714540e252018d2a13a436f51db8322476a8ffc19f022d47f630b86daa3a302f48e851fb8a5e15628fcc6030b9d474601891d0a3ef08fc87951f5813e109a8f9c1a105f547c611f81a1234d42f60d090bca3df14d42e851ed8c0a02828f5c23f04bd47a6069811ea2db0674028916ca3cf433c1aa42b5856a4796157866ca17b093485e51e38a5e17428f0c3f706e1018e0188062a3bf00c486c474980621d228eec1050dd31c3c37451db827206fa8ecd1650fbd475e00e8352a3ab07540f747738dfe1dca8e9c7470cbd474609f805c8bf71e5c2fd51c5a38a0bea8e7c4c3225d473616a908ca3970fe427f51c9806601728e3c2fd05f61a548e2c24d0db5470e1888364a38314540e151ad8d2a1b6a8b9c5db0eb545862ab8354a2b31e2424b51438dea197a1e4c0b9079201f2897c6c7220f1d6418550cf863a0c6c3365081832606fa83fc69509d21b6a835c03100b920163fb87a10a19200609091688fff0b0408c47fd8ee21fda3fdc12722851fe605c807a85831a7415d42b985721994160472d816a06fa178c72d0e020bc217ac18d05e91fd603391588fe31adc8b047e980aa433a241c48309091f8635b907e8fb305fc8d647d18d7a45ca3e5c6b7225d016e35b9106808f011c02d45c18d7217022e1c6b90b8516fe35c85be8b7b1ae42de449b8d76126a24bc6bb092d152e338854a8a9b19c42a6407980ce01e210ec06b04390d96026836486d301341b44367809a0d9a084c049021104160248104820f012408341038092040a1c8c06d07211f26203906a88b319cc22c445d8ce6117222dc67308b5115e33984568d9b1adc36642d78d7a0b5a24ec6bb0939126635d84988f871aec84042dd8d7a0b7216dc6bd05b50b6635e82d88d5319bc35444558ce61152367c6b70d9d153e338854e8a8f19c42a345498ce215223d9c7e90fb11ea63f487b28f0b1fa43c247378fd21cda38ac7e90e291e8e3f487a88eb71fe43fa471d8ff21c72373c7e10dcd1bfe3f886fe8eb31d6c3ac47478eb61d1a393c75b0e4d1c8e3ad87228e331d6c38c47a18f461e823c8c7a30f211e1e3d187868eff1e8c3bf47718f461dc23b5c7a30ed51c863d187208f831f443e047b58fa21ed23b7c7d10edd1da63e887688f571f443d547bb900a1f0a3d7c8050f751d3640287ae8dd71d3437547c78e9a1f2a3ccc74d0f311dd63a687748f2f1e5c3e447958f8e1e52363c8010d8d1fde3ff86c68feb1fdc36347df8fea1b1a3eec7fd0d8d1f6e3fd86c68cbf1f7c32f47d58fba197a3e2c7db0cbd1f0e3ea865e8bc31f0c2f046eb8f8a1782000c6eb00011ba637480008dcf1b9c000514381a201248a151bf816600bc02e518b8d76462a368c6b70da146f634786b0a1cb01cc87250db80e6436a84bc055212d42be06190ae874b01d41d2408180de02020ffc05303fd0e9e03a83a6875701d41d5420780a6081a101c053040508060298200840b014c102422180e60882111c073044508960398224a11301cc844422780e6089a1b9c05506e5045e0288116823b014408e411f80a2047a032c04f00c901f6037807c80ff)) (q (ReplayFast.packedGroup 6 0x21ce43b867527424804274907f049a0abc2d782f90c46479433787430bc621cc52693a5143921ce902841f10e60282902c51b079e21cc92651e5875a435c29b844723ca122a157d3a1240241fc12682df09d2194c96a814f03320b6439f875105f60abc28d81a5061627ca582caff0c222c123a1d3a124020b7c27486790cfa194c33a864f0d8a44fc65c848d25aa053c16c87430e7e1f043a889f327360abc938830a855f4e8433a8dff088a13a496a907f247a0fd49008199049a0abc245938700aa0c7c30880a1083e0e9a157d3a120fe0fd4900824d0cea0abc902841f0cda4ea61fa85c5064e0e9a9b1c4a1090944fe274907f24024a849a393630a2e44fc157843d0902118485085810cd932e625b84c119714d46329864f0952129c0a7838905b24d442de53a78a6a194c32880470b9a0e2410a849721f60b5a9d2c64d0c9e0e342ec93a38fba1f042de53a18cf628fa3c7c7c10f1d4e7e08c82c2a73b053c16c539ba0fe178c57f8aed0c2248f458283890b794e660298201002a02829cbc7e50f4e151a877c4b70d7609ac0aa90eea72b18249c9c6930db54e4621e938f8d3a19b29c2c5df27094e3634885a70d594e2e19a93898a4a151a9c3c445094e4b3424553858666151a9c1c43f0a2a12a491c92b6a70316f489d86cc88a31964228854ca59f14bc8f192cf0b954dfe1ce83d0a58b156c2ac804125890f063ee876f07814df634e84808ffb12c426584968f9312ec3fe87c8a6f7179429385bca357001c8d5537985d20c2a9bbc03b010147be03a807323dd4dd60fb8f9491431adc35c88a1267e226a9b9c66f097a1a929b8c2df0e771a4c39d536f8a4619c4846536d8d1a1aba9b5c3130dc94da631a842aa6cf0cc499e5365a602143a9b1c43d09d21a5424253618bc61b829afc7d526bb1dfc22a535b8bc61b3a72ec6010c7d37c67378e5d02d237c27dac07500e6177c2ec886523c621ba6f7c4c3096e230a444cdef1f6a0b4c44453578bfa1e5c3834deb9cd205a46f547e18cde0bb43f0488980de01c44448fb4a6ab01d4037841d079d39b633786a49c2314942a44dff80ea01c427184aa9bdf01cc6ff8def02d205b47364def9bfe01bc0398def02ce384287ec38d092d393e2198456912701d403888929bf31a2487e48e78d7a4aea449c43f095922269ab82951c9e3abc0b78df8910703fc14d435986b222244418013011e045c08f809105f6224c9aa88e6a6b3168435651b38ade19b2473d1bd04d601d403893590e8e0b640aa91b311cd4d66038880f26b2239c0aa8ef4a6b301d40388445268212bc47f84c500b5224e009808f022e047c44991bd26ab04e409a8fb486b322244418013011e045c08f835926a94d5e03780711dba39640b78dfca6ab224c17088aca6a71f74378862ea6a31f043a147cf8f9e1f7276fc7dd1cb71eac2a34dff80de01cc0388dff1dbe05bc72d515fa2be1b3a9a0c07500e2111427884aea67f01d403991f8a66f21bc2ea8876a20b4cfc77a4fb580de01c4701cdf31c0522260478013023e4d047da9337111139c674e816d1c7d37ce6f98e7102da3852444c883111219f413580ff0122023c03782fb11560b84882829b1be60b649a4c73f0e694cde7da8883002605549a491b9266d43c687888089c07380c771534fa6960a6a9a4c06f00e24d24733534d85361a8c9a5c6f50fdd4d26775816f1c153ed6047809105f63ed28ecc15523b20b629a3c4e90a313ed6009808f022e04d47da8882a68b10ac1e75343899612629a0c07500e246ca7dac07300e23be47da82d31ff5441633e826b05c24412748c6f308ad220e4418e909c1305bc0b38e08a5134a243ed533da576115299dc6030c854cde0378071266d397e33786a30fca22663d3875b0caa152244bc7ef0d45220e009808f022e04d409c8883023e0244037807105f6225c99d81b51132480445082e91be6380e72f816f1c0537ce0b381691be54cee037933b1cf238760b68e1ca67701c47754e91912e220c009808f023e024417d933b112e220c0478013023e024417d808500de01c489f81c3240222841748ef51c5e05b4748533b80de4cec99f82e126794cfe71781691e414cf617488a1240222640da8f26a67701c47708ef5036a0b8417488992402228299cc6950dbd4cde74a8ef902da38da99ac24303b20802999c3f70fd14cc60ef81e10cd94cbe03582290e0d4cb60e88200a65703448a55329a5aa0eb2052c0a5015a35aa993d0430a163cda992c67f0d9d4c8e0c980a0a64318ec130531f81824c760ca80a0a6370fe41bb53198476436a98bc19325f14c5600d92eb20e603f2989c5db25bd200e40187e2a6234214351447b888e11ec191866ca60f0144983530f8082479a986c66f22f641d2985c63126131bc43f55121a2421262000c76d00014c1e02a8488853f0fe436d4297852e194c14f530587023b3a398c7c70e614c0e12482faa6031e843fb52ff80e6091405052fd8b9a435a97dc24903fd4be611f82faa5ef038489452f583260bea979c08b05f5452e024914aa5e3010400f52ef8396086a976c4e905f94bae29b92e98d3619b2973c09f011a080400490a6a5cb065c06d811ea5c70fdc1bb52cd87e24b328a6c17f229a041a970c199048a0bea133c0b700f90986133808b04c141f6176907520fa440296fc5230a91) (q (ReplayFast.packedGroup 6 0x16b42d58f858a5a157a7a7c5230a8d394e729820b041e3e9c31d8f869ca73d447bb820d0c763d6a2cbc6992759164e2cb86610b2538661068e8c9c0f08347e84d89a00e0df48074d85a01635fe1be900091fb00440019160886f22dc9c343ff886e01541ff804f1b7e221402780551b7e403c0298f8f04163d8447dc55726d123962ab81ee918f129c89444378512231c21b47678ece3b9c0b68e188ecf05bc0b38e06886f0a243b3843707020ffc40e8099012a015402893bb1da63a9c27e8125256e20ec41688290d5212e446bc6f321bd23460938e52918f01440278839a166051240bc43d255920561ce85ca8ecf10dc1c083ff103a0154008800320a640dc40a83550ece0d4a40ac05500a63e8c2ab820b1ee91d9e9d683470d3216a221bc3ff081b013c02a8dd887ff0ffc206840b103a0dfc1bd881511f61aa43f287e30fda1de483d87a11b12231c46884b921be117422a850f0ca210dc21a843311ca205c09187671071205e46b881700a6014402780451b0a35fc27888fd22021b340c082350ace45541b44767824205fc08287130ece0da42b185aa918f100c2058815118e362440e837b06fe013c6ea83470b5936261bf8d6b809e379240ac37f009e20546f248f18d264eba467c2e72231205640a804f06f60dfc6ea488d86260e42411c1852655205600880031ad60d542ab859b06fe0ffc206840b103a026404a805300a2013c9dd8d831b56368c40a8fed0a061a744118dcd052a22346c493b89047025c04a8302902b013c0298dab00a2360c36488231e9e1b649dc88cf102a23c46ba86a902fe1fb43d088a29e9f014c0278dab0dba362631b82091b6d35ae1bf8099012a013c9dd8dc31ad635cc6b484fc9aeb014c0278dab008a379c9dc823726ad208e029804f1b5601446c186970da61a4c36b93b9104637326b9c695275935ae04c80950a0235a614492b69acf35a46ba8d6702d235ca6b4cd691ad605b46c44d6982de059c6b44eb5910a36fa476c43121d64452451c4b90a1d222e36c82c2910f1a2c357488586fe0e047ff48258bb64d92411c2951119207647680951e9e021c0e28823103a014444293b7104a228c9e08eb9110e04941458e78910b02547a78087038a20744518f48904720747a78095010e013c0e288a31b3520767a7882327764edc75a86ad058e025404381c500aa014c028804f0022000c7c28d831bb236ac6cd837b1baa2074442888b02020d549e388a7036a23527c2c05500a60dfc9d08fa3103b3e1487a881ca77701540278de306fe41429d0c05500a20dfc76981271e753e16417840b10713d3e7a78f84910f025c043820b041a3d6c44382649f0b0b2c80b4f4f85964eda476c691058e4e82447c259061d222e2ce85a12776222c205888f03ee23b2014c311005136a602a8053009e36a47a7820f1f094f1e34793ac910f43d444353bb8b3a221a411d3bb0596208a9e2c209041636da9e1c1b51e754ee602a804f1bce159c6ec4823a7764f0c4114fed8132025402a80510a064ee42804823904620bc04a8087038a014c16393c51fda06d478a4fed812e021c40e820d21ea09947f68fe8a78b014c0278ddf1b563fb440e53c3812a021c0e293bb00a2013c16393c1278a360c6ef8d9b024622146bd8295051637349e182091b6e491c6f253c5812a021c0e293c100a24f1409381290416394c14593c2a78b4f040288eb9024a39e4145820b278701440278ebd9d7a368c0938f0ca783014c028804f1b564efe75f81271e294eb602a8051087a121a75ac099012a1a3c75a4fed8132021c87a842a91d3418c9058fec9117222c0fb88e8903b4eb440e53bd809e378a9ddd3b7202d4ee62228486a76f026404a86b1237a3ad634585029b03048c6c04e519d6a049c0948e509d6b39bc0928eb4a76b0ba402d93b386124ec63ac880e916b08246dc4885911606dc44248a3916a20940db88a29cab049c0948e54a75f015402986090b2d4eb60fb8834a44b025c043922496fb2df46ce50eba1d611529d5c0591b294e1e029804f1b4e4e1c7c053a58d0e43ba45bc20d04163d5a443c88703ee22da9d0c05300a209c415f539b8a5a16529c3c20f1e994da6001800f03dd4d9e04c808726d149f600481fea4e3013c8538065000a06ec0505205a2060c2a8f2c6670cd6078a8d0c03521b134be0058011002e0074687d07308c934261fc8372992f14d42e94b838afe4cb25becf1f041a3c5a582c249234124ee18c83a491ef1a5c36e48f5a24a07fa084c18501a20422477c04903161c1a44fc447113b0c9c3364873826204623a1c1b7076f49dc35442af8cf219f433a86510cde4e84900907f09d20b7c12682af227e2df444f889d15162c7c5aa861b0c220be40508b8316661d0c5a1841f0a3606940de893b09820eda3a1c6510c9a12fc2ec9366876f03ac18584570ef61d4a157d3a1240241fc126867911ea23bc33e8873160a0be44768d2f0c2e02841578d090e860b7c27486530ca21934337815505b21d143a387210f221b1c24e8389076e479464b48f5a742480433e867920fe21cc58282f9055e1d0c16f86530ca21934337861b0c22343c0aa82d90e8a1d1c39087910d8e12741c4920120fe093447a88f7014213a41db8c9d23cb107c28d924d079d0ede1db927c90e719f44e093a120fe19e4439861b14cd) (ReplayFast.packedGroup 6 0x2c160ce8b049ec717549bd40a5815602927acc2e900b53bfe25c92dc8df3065437c47d980921f6217ac57305e93afe12290da91431af4450415f8336057a738c243211138761d483a7087e0c642334e19848e0282705c6f320f137762ce86ac9b5307440ff4d918d021b326c2c23d040935d6069800700364a841aa4d7383a2080a6b5c5db0a8d349e93086a2993b19ac15f4c91823a47a40a64c8f817201fa47ec695088a13c424048fb89e24b52474d011203e16ec7db48d991b223a42ee85db191d23a646c8d270bbe327246cc5d50bb2175c6484473886211ca46ace711dfd229e0228e1d1dd520ee342867b0d0234d241cc69d0d360dd241ac37f1b5120be4168c590bca317a416c5ed0bce314a414c69b0a5a163a413cde5276e414a059c69d08fa0afa017c0b3005d207601880d3026603f2409c1d303dd204621f84a88eaf066c94c46ef814e0f743fa4621896e446a30fc66d219e165e29c801e812f19dc04b45118aee342226ec0bb00c910de180922305f5103616586ae87ff14ec1cd85ca86bf187c04f8620860717b436788090e6e1ea414c865b0ad50bd63308667224a08f41004265807601ea131c06521b202340058370838f177c2a340518cf2148c9cb86a28007014c028840d0006071c1bf8ebf1daa3b5c132820d1d85071e028804f1b0502be143855e813312cc2198454812f44b4366409584123642043c6ef0d5101569808512802305fc056914a801f113c336400380aa1034001837f001e025c28f801121e63fa2008c053041a3e9a007c003081a0df402980111c32000c007809700a63d640438f4b1e2a482c1068f1c810f4f4c022c16f02ce382a007c055081a000c70c81250a2a4c1c007882d08de021a008cf9f275a4462007ce1900aa145498381a50a0e103400181250196003c022808703160f8c23793d50022204c45387130f321aa426d84dd0fde1d64185830f05d20bac17380ab05e9021e206837f012e014c7d4820d11d10046237801080ab38640018125081a003c02a8087098a11bc98380111059021e02a80031c3204940738051009e207441c883a80ab000c70c812501ce02540438051009e015441781c30289015602a840d000638641bf86a90fda1e8404c93b91eb239340b781c68133026404380550856000c206837d00a618ec0579249041a3e7a057c40d00061aa43f687a10132021c02a842b1c320dfc07380951eb202bc95b92a109fa098c2378e4b02de1442057c05311fa394a02ace19000610341bf837d01ce35ac81f835f0606014402a848901320254057430380a60c0c7d3435f881a000c1bf837d207e014c7d38d6b1c32039c04c809504c611bc82e84fd256e0c0e47e916084c738640018125081a0dfc0738051009e235441686a9028a1fb40d287a1038f12f428940afa56e35cc280407d84120c3a008c2cb11b1000e70c840d01ce014402784370006366c0a2807d07b20d841af83df1bbe20d44168ddd0b2e00444148dd50662209c0b783c51add01f621b804f1c32039c0288003028a20446cd80531b56103403e8291052a37340e380af1bc9071e0278e1901ce01440a28d9b1bbe0ffc28f882e815f05fc029804f1b56032c04c8095010e491c6db822b015a452c235846f277a02bc21593670a0618a43648d74815f025c04a8087009e059c18192451b1901f6408817f009e032c04b8087008a01f48a480af015a377c6db82631bc901f6029804f1b5608ac11b8db71bce48949b48d6a800710dc2068e19009e000c6b58ddf06f60f646ea807d038e23ec3ab80cb009e01148a4806700da35bc6ee83c7274123ee02780b11fda36da3abc04f030a4f4c6c641c7809e014c6d58097012a0a4414a82fb1b9901f6029804f1b56025c11582371b6e42946f34003810e386420684370006071a006c30f0a261e843ab400381960254043804f001a000c28385151bc6062c1f1846f27aa1c4c3cc84db091a44a46c6816d092a35bc6ee83c500f910de0278e190242048c9e88d9a801f013c6e1840d06fe01540298003001e10dc6c28f91202a082c4728f62886f10341be8097010e015402984371b123e3410682631f9510de9eb826511f610da9ebc0531f2a08347f68fd2a7ab062c2378104881b0154206900ca743021c001807c8023004400183c321324adc1a84f5980060f226d4d0390702413a1ffc50707fd103620682871fda4e8402a8da904163d621ffc50b07fd4f4e04a800d02b94f4604a8087037d4f3e3318462a79b199c23353cb868e4f1a132c63b04c94f2620e8f8ea78f14b42ac53c18fd61aa2376c4db0f321c4a20ac6ed08294da631b8264a22b17b42b44eab8de61aa270cceab222a4da49e082891c314f0602982891d094da688a8eab00a6381e7038f92a22b013c6e1828922293aae9b48eab012e482c7564eab80aa4454753837f1d554da69e0828926d14f0604b8289241640629b4c05526d240349ddc37f202535ae9db8d6aa7730df482253b786fe417a9d7c20b1f554eb604b920b20894e86128820d1b514e1e10a907091d323a482e4803900645da9b4c04f1b854d5e34586ac84cb025c04382649c9f12cc727532b8b92088a8b0c20b1eed44661069248a22b013c6bd50eb84f619b2859c5250bae1522800c52d0ab53ffe3338661090d3fb604b808704bd22d645a8dac9f1f)))) (q (q (ReplayFast.packedGroup 6 0x96431855278eb6201c3664d398d6e1ae469c552587e60e9aa91c33121bd548622294ceaa3f178c36d455d8a5a1572a36c4c50dbd31a6a368c68aa3b131424b476f88660e34198840308aa0efc3b7877caa370cc404c5519941e1764516551788661f0aa8ac009003a0d42a89c4770cd931a663484bb0962319a634cc69096a32caa88c65126794ba629692e89a271ae4689550f898a51ca9a1c4332685543652b85d91429542e51685d5145d542633e867915a9541e86b84809d57149c2b543038d060c0a22cceab08b1541625c84b31a01540e1f98502a68b01bc03a808501264d12a80c431267953fe29385e528c943e625990f8a9fb417c7a5850b20c553ee2588cbaa7db16ac9f654f986e2164aa7bd12b079d53d633b867d0cf22c0aa79c3f307ea515aa78c43d283153be04684fca81b50341e854ed817210aaa75c23b044553a604f84fca9cf1f7c3c49082a9cb0c641d354e394e2176451054e194e2175453a47858f0a17642ea8a1ca9bf29342ea8a4aa9bb29bc2ea8a72a9b729bc2ec8a1ea9b3167435954d78baa2702a6ad3b30d9d364626b8d90a9a74c2c8bb54d18bda18baa67c5950b2253361fc8370a9974fec17493b2a82310e4a084d138d6e1aec68954c98d7651c2a63c75b0ea20c3aa62c3270ab1530e349861e8f0b1e1453654c186320eaa3c2c5dd143511c623887850f1952fe53685db14bd52f62f1863ea44b12f491254bb8b521912a5cc439092d52de17486d0a96b1a6ca59c5390cd952c605b807aa95f135c2658ceaa95b12f425b8d00a9571f9c88e54a58cce198ca5254a993d627a483689e6a94f100c28654a583f61662a51c32b08cd528621f8461256e0c64a4fc03f06a5527625e8bdea93714b42cd8558a93319dc33c8c9aa92f149ca3254958d3219b2a49c5d713d9443e390910ea923130c25e8c8a8a130ba483a94030fc6142483d805aa91f12f4a474bab897a130c5d5548f8986321a646c4bd09863232a26c43f008200f4233532585d2425289dc5ef289a44ec992548d896e12f4659548b8bc6094432154898bae4c449c4547d896651f2a43c335290b4d749c45483866a3ea49aed35d0f595206219947f886233a2a3ec33921f151ee3cb8764a8f3177c19c933ca8ef0cd422a546b87d251aaa3ac04106a951ce2f7867f0d9951c6219933ca8df0ce495a546d896612fc25c8c7ca8d710741d45425a31e5092a1ad4350f5951a626786cca8cb0d8ca3286a2a8cf1d343f154658fd61ed42b45267834a499aa31c5230cf2421a9d0c5270bde4e82945c5610ab60d2c945518fa31e19129ebd3b327f546468c886448f0f1e843c3877f0d0210c426793d6a8c31a6c15f53598d1e4d62a2fc7530e2a04ba96dc4cf25b54df6222937ca67b19cc99e545d883a146aa2dc59f0d5d1c663c08719025d516620e863ca8af1a2c36d53a38bc64e8aa2ac6870ce21a92a21d443074d514e01c8080913b0c9444e54518fba1f04a26544f8b4218f2a22c5d72889510e04f808d2885513629385ef0b79512e31e863f047a5126062825ea88f297c2ef8a1aa88b176450b544384be50b2a20c3510abd50fe26084bd098631a2a1ec4c318e52e962618ba4a87706d4897543985d244baa1bc3e90a2d50d63bf845ca8670ff428b5431829e4b52a17c52d0b36156aa16c3e907ea190aa15c3e9074d170e2ec85c2a5774aec22e5429863e0fc41d35427a05a40941bd9020a84b0fd43135107a20e203aa11c43327ed508635c85250bae507e8638548a83b0934321541b8d7214942eb93a2a8331a54336541787d210aaa0ac68d0b31262e0da81af1315504e34c8598a823135c24b540f8d02135c3f8540d875a0fa41e9540ba4721462a04c1b5280f0b8493b5405836a500e1749276a8033e3c2b053ff8cf61a929fec5db27c549563e09254a31b463435152558bae49529fdc68305d21b3a9fcc32707594fde35c85270cf21f5c94253f58d2614b42cc53f38efe1eb29f5c3f5048e4faa9f8c6930b314fbe19383190ab14fb60f081d30ab54fae111801d0759349e33c8d271ec54fa6333866109014f9e2f687ca82cb065c0b253e5818610aa938c6b724e14f8e3ad93e18fca1aa244fc89f07594f7e3bf845aa7bb148c2ed8edea78f16749e345c38a4e170a9edc2090ad5334e66d85ed19a54f662f385ef18a933562f385ef19a9329e26584cf194d1ff621987fca7af1154238837b0a194f5685d866ca7a7112433650f98866494487c8454a7a317bc3e553bd81621dca9dcc5d717ad4ede3c4879a8d4f03ac3534c919922052a216c42d0d514eb62f28cd88c5b1e843ac85130c5a0c3a9d0c3630ad14e5e26782e7036a4b6e36892db11454e2e19a90dea6f70dc42cc53698efe1fb48bb482d905a316a9b3c1b524ef49dc83a53078bda4c92980c18f014149c63ad87e522ed4536024914c8b871ae42e15261836a0152924c5db0d8d491e2ea8d2aa48b19dc843523b8362252a4ccc671133148960da8176a447091c31f51618d161b7a8a5c1b517e544fe17687d123021b3a896c5d50bae33324ccc6b90bae44b24bec99906c625f2896c5250b85446e69b85db1a5141f6341907ca233067c91d51158cfe4452852c0bb24e1422606081c288e719ec239483587fa20d27f6d3b920a53ea62eb938a9f2302dc1324873832221ca7c6c695227d) (q (ReplayFast.packedGroup 6 0x3792b36d2cd24320f2ab35c1131ffd59a608984872c161212b33c113057d57b6af095ec854b0a94336566582160afab31c6630cca0392b30c531068a1562b2fc5610ab614c41a854c989665322b2ec6690cc20af22c4c5890cd9596e2628518923f0b9c48f5659ab7e050a7bec69b0b293de67b68f791ef9329ea578ca71a01581eb038bf69f173e2c1058dbaac3b14ccb0e565783ee2ebaa9ac69d2a6933d641d8cf4a75f3dec9d78de4acab5794321478d8f1a1ff2b29c1d1223d594613892eaac9f0aac3364e518c0e58e43214d8189be4b526bbce511b2a36046bb438380b20e0ab26c36319f5592e10a814f05b5592635e86b9170d591e35d86bd16d134be1a28d2eac8b18042e656438ca644029e9c69927a5585610a96149f873f0c7dc5043a086331c25d8c72a08712e425f8c8aa013410c81050059fea40143659008ac4701d4b11505b85d20b9c4d55057a0b6415ab20c2e705b13de63658f78a0b7416c365902aac7f12e42895047810a024412f5043a0861b2c82355218cc65482b1ec5932b4e4312b1dc23b04494e3e222938ea9f3569ca7c51b5a36a12aab16c09f2c5958e611d82410b9958de297942f0c024c642e65635a58a4a42b19c23b044158c61668ffaaa870224aa14197832e046272ec59b1cb958beaf791eaac5b023412f562b83a6089ab14c19701b6045ab13c4270c855676674959d19ed5896192844eac470c6400f5621898a200a1d5c3ab0a620c642af561d80120074a2048d1ac3a39e44688d7aac3f032c082561dac3a360c0948eb8ac3b048c0928d9aac370c941d25619857e0aec0ce8118ac2f57f4a9fd5ed2a7d381e7038dc2ab1b0224ac656158bc61732249c73f0fae124c16c5613821e447c954961184920802a81d5030959583e9669525090158361268626ac170fdc1b956099bca3fbc1068faa9f873f1c3658fc2ac0f2e341708b0cac0b027c18056038cde4f8ab00c2e7061557fe29792910ba2074caf555fd84e24e3aafdc3a325211ffe3ff82b88c8348646848640ab0b5494256547fab0a51fc65d40298ace00a29a7c677269e45da4bdc97b1d39575e34d95e10cd9571eae395d6abf357a433655f785ce29ea88cd1190285367e11395eb252122de45b8d9eabeb2f041738b56abe70afcaf8c0df0cd957be0458089060157b634e93d2a84719bca1155eb8ba2181c11055e984e609d400f55e184ee57821e4c03b0791579e0cf814aabcb022c0468626aba319bc9fb48b7aba222daaf1d06520661b2c83155e184f2007aaefc3ed084d57767ef8dd1041a3e6aaedc24b040157667e2903305a63c1aaeac4bb2ba9575e59082ed154557562018512994f133c6744989994e2622ae9cf931eca082c6e1476f8bb21dbaae8c20f0412369aae7cdc51fa608347ca55cd8d3a112413c866cab97131404b511f8d3a447aae4c66b05752a0617382e9150125ee4bd8ecc9f033fec659cfd1060e3c9a654c2e705ad24fe170893e931332a426b8cb292f704946e6497992f2260c26b897a930326242638980916f3e0445b8db2952b2c4c1768a94ab8f0ba41738a8cab8b2b6c5ac907117854aae08a92aaab872d2426b8b4aab831cdc40440d781ae036433655918cee5642adfc193060156f60fb90e0ab772c2c1708b8aab7309649da55b781ba121aad8c4032b6156d66a892c899eb19e467a55b38bba39b2ad8c331207d56be22583a687270f3c8e08393218556b62f395ab85d21f2aad4c433096654c2ad3c6990b2156969728144ab47121c8ff8480ab4314949c2559f8cee19f4585484f8b5a4062001c003109d105631584149eaf0c5c1ba4f4d8a4a16f26cfcd9f1e9a08347ab559d871a31e2acdc2e90611566621984311789565e33893fcab2b0cac028558986725622ac9c4e9272954c6a9887deab231a043418ae2ab1f4ec4367510785d2441c9fd558d811a1412ac5d58b096612d4639558b997612fc6415589866a3022ac3c339066a2ff2ac2c433087232baac1c41f082e0282ac0c66f27fd539e35c84b529cd55fe34c866d0b2f14dc2cb557da96a007aabdc34108cd55e621e84672aef01041a99575803a07ba9e0d3c10a91547e262951eaae701042334e118bae3842ab8c04123a955be2eb8a6eaadb18249ca863f23e218f29e0c7ab278142162eb8a2c9c231a8c8428e10aad70ce419a8c06aad30ce419a8bfea4c7498c1df5159a2b21e929ebc2e90bce4f5a3cac0830f2a136a890c6810872135c8909100aacf1e8c989556586725402ab1c6890f65516e34882c728b5558601e91a8aabf101c02a54bfa97e17542eb8a60a35f132c8d749798996133c4bc50c78d72431c9c45545aa8a18caaaec6bb0d72292a8d2d1a50c65556eaa28308aab3096453655578a4e1a1c2f2955583ee15aaaa9c3f309f955461fa889d0759553e928878f8f1e16f2aa6c01d089d511e22d93f327115116a229446aa9748741bc54218ce25082aa4c339290923d612588f4a9ff19eca7f5547811a140aaa2c6f10ea9497633d925caa87027421355418bc61314a2b553f888e424aa9ec0df023554ee34986dcaa7309644f05537888e5062984d3090c650ea61f983a8aa6b111c3365533871249b2a98c78909311e363c6877b013154be26282df22c1420e1c690830936196426285bd0bc6515aa96c32b013154ae2f393faaa53) (ReplayFast.packedGroup 6 0x55477b4c9780ea01cc64b4e578cca19a42c74deb9bd6395a706ce0d1db605b47344e0f87be4daa0a9c4bd0d7a06d4a63415182a2054c3724df582da383a3b3c7671be9498625e9260aec3024404782faae331a4c29a9718aebf02440478300895f1114257575da59a48641e753cd868e4f3494d575b8d721764261875aa9671a4ca5957598cf65222babc4bd09822d32baac01b08965d4e25696dd094d5d4625e8bb8ae9f12dc2608b4a96c312dc25e8b60ae9b12f425b8bccae9701cc03a91e2ae931ae42ea8e6cae8f13c48d6558f85ce563cb0047cf8cde1f3aba2d33505ea1732ba1c33927115d062b682972e7f1bd43dc475fa27a151a3aec75f0eb95cf62918edea74b148c9d2573b837613ac28c57398bae431ab9bc4f72421265621189948dd314ac374531fa63e18f24cac1bd0a3d26064bc898113295cd634d82c2ab4f16b4ad357338d061adc176915eae6314d42e655558d0e5552b83c5a1289e5c1c31f572fad86361431f572d8a6a5cae30885ccae53068427e57278d7a4252b92d5b72b455c8e17c8118ae430c9424f83acae3f0aec15f819d2be64e4408c571d887e118c3abc4ad0eae129a95ad2b525095c6e3368599055b449415657198c22163a8ebc00923ad0ab612482ad03fd5c5e01b8080ad0b167cb425715880a18cab89c3811fc55c461a38460abdb57b400f56878c12166cb43863ca63f0fec98f570f887e4a3ab52c61128ad3e2634a84f90dbd3d76176867d1b4a4d2c8bb4f538d2618442c84da583ee5a9245acf53116a36927a9cf53041a082c7ae4f539ea6083c7c44d9981563662b86c259145d5c2e4fb89ef260e27ca6ccc0ad01623662b84c43d0d3a043c2435707a8ae47c46d7570580724b1a946c43d2519456625984330a4a0ce40e3838d22b14c469888fa8ae074a8401f8460a1db437c21890ecadfb0bb4b22c26b05ad43f621c90fc9dc314d4b224e01adfa3b847005701883a0f2ab7fc601008d5bf60b78e009bfb05bc0b38dfcab93198cae44a9f97de2c741768a9eadf7074415992fa9dcb0d7c31183fb0dbd39ce34381f72d3939ae1f583768def41c417086f69ccf3d9c7e982091f2939669d893789c2f145c06185189c2719cc260875a9c0b38140b681671c2d3816702816f1dc937d672c8df49bdb384c6f64e639bee399c0b48e789cc339840b48e729cb339d40b48e629c2739640b48e6a9c03384c0b38e00adf3006c08f4ee182da3b82712c20d1c495bde6e181271d915bd6102820105524492b79c01706a504160688104ade34cc411056ef87e624eab76c31d06a55bae99890e49d630604758436586260f7c1b256e98bb6280ab73c67d0cf62aaab72c089013a10a2b71c0df023d53961f494e4adc30574b6bc0072dad5b7e13582d8adbb066c0ae56db833e0472b6cc96718f2040456456d780360d4ab6ad12b0a3d5b4e05f8064a13b067c84e42438a5a16742ad41d983b2090c0ff43f19b5200cc045805c832f5adc10280df0136045a06dc0db032d0c7e1f8831f06f14ece983825927655b462678947836a06c44a356cfad9e2f840d88954ad9f06d40d78994ad9b0c64a9256cb8092012c14e46e9853a1c6402486e8ad930e7425656c789c612a2b62c0d302355b0e1258204ad83067408e543789c250dc25356bf821e052ab5ec6090b1d5aee9d893faad730b1c34886aea6d310c49b48456aca70b1413896532c254fde3388e5f0c9e1934a0f52718cee1adc7364f638cf217bc366476d8cce12a425683272a491c6614c829d031204122e0c71908b9124634a86db09e20f861f983a4876319ac33284848723178c3e542f1a85a18142e542cf8c0a173212dc7b5101509561d184a6843712dc3ad41cf8bce19dc337852722ee1f2c04b94d30fca1fac0c6825904aa096c3de87b50de217047b185bf0ad215aca6883e1009a0c4c0fb8709039e1db49fb927109220ec41c841cf859e073c178821aa7c719bc26193e2aa0f430ca835613858a584a87dd0fb0931235e46b9176a1e31a0c878805aad6f449410156b58afe13fab59c0bb0a3d0786112822103c2172ab58c52f0b995abe301863ead5b180c2e642959f260a547fd546d85be51b23e4c5dd0f915aae9d89600ad530e242e556a78b920e9a8c5c15523155a961358298a0830df482056a38e7e0b5ab50d17922395a7e09281231b3936fe2608e6c9b4f369c2b38dbe9d233a44351569d84d60b8414c569b8ef2437aa35d3cd0abd4706a3591c0ad33162caed4f4d8bae3d32a46c4c129194fae2e493eaa713175c9c456478d6e591ab24c6b72c9121ce0698872a0ef1a4483b5315803a4c52412c6711049452602491489bbb1a346ee482380d2208ab4bc03322194aee33992ba913319c444c5695896a1f6ab49c4e90a355a4601f90dd01f95a3e0d7871ead1b1a2c36d824d22c15a2e349861d0db94c2698486a2ad13096484a5687a72a182439d859b23e218fab42d56d0e75548e25f9522ad0700fc1a856818d164ae2b3fc19323894bd636d86df049a4bd293cc60d24f11c7e25b843301d6115c38f8620a63f090498f567d89c6146ab3dc1b5097a143a8c8d1910c7959e6b3c8d370bba327ab3cc5d50bb23282b3bce951b86049476456758996016a73fcf0d1cfe05bc71056738b9a39c42cc567180de01d41e8566f80e201d42564fed9fda))) (q (ReplayFast.packedGroup 6 0x18f2368c2e70da155aeab58c19066631c2a53c4bb294d605629186850cbd604e21f839d0eae119abe5c52f2f9a5ed49bf81d300725f2ac08c5792d853a3634984ed1d0b186c36d4da19d1a35ec1068e84805705740b1819b094d008e011802b005a3682c07d21d06e16036004801901f9602e12491f2a44f022c913580980320074a8a928b06a9601e01f91e6b00b02d403f58038076479a8aed15d2711600635e875aafff1a4c36f51c5a38a1b7a788c231046a3c42981c19d26055ff617082ed17455fee1f483a49c1f01b470752f383264bcc0e157f9810a023c0e157f78fb619542a357f58672511ab9fcda52e7e5552abec2712ca255f2bf9d21d06e95fc6226844b21255fbeb6781c11e4d469630186950db92a5e5408a969f9f329c6914f13880a4692785c01d0442089c12383fe9e131a4c34585a89b270e748fc4d8f9b663f3c1c08fca812b363c04a8d9304163c4a04ac20f0129363e7858d8f041a3c22bf6c019000e07babf5c6bd1cd93eb67d68f7f041637a2bf4c6030db947b617081af24ed461635182592309181e30391ec838f0ce40e357e78cce07b41a6855eafcb0d2423350878caa421aa61c271058a03d4147529584e20b1494a51cf887a4a84b84846101ee03c41b695e1298518be3178a4491c706bc8e7462f91c618bc83f97e8afc706bc1db573b8ca219342609288aab7339c0fe8fb784e20b1494a973b060133fe01e80330291339e13882c5223d18be31788e295d73ff47db82d31df5238e33b8a5091c30a2495048ab80b23712454d55b0c6118bebf197e70c1233fc3178a448fa70f4c1e78319075918be30d861d0cf619f431788e311c2339c57584e924020be4bf2462f8c36187433e862f0fa62a6490084e905f222ac45497e59c2e0282933c4c12fc91f4e317867b178918be2ea85e30cf65fac1fe862f0fa61d64bf68a3524ce4d1abf6d20114695fae28b84e92fd319ec51a57e78cf22922bf2c0eb25115f8e33c8611149133fe1578cfeafc329cc52d8407143d4c7603a83f326395f7e34d82bcaaa7066caa957dd8cc619ac15e57dbabb61732becc09b0401378e6f18de70d963732bded79107023762931c4b50bb20e3493190fcaddb4a44b7685ca932b5e044ca80a080a7014cbde56f7adee3c9abebc43d2e215f562d6963cafa70bb41358101269d5f462188339097e1152be7c20f070d5f361ce85d0af9701ec04580b90f3e088aa82c4c1097a331aa7dd50529f6331abe4c3cb2f8f1fe41e857c58d7656a633995a8a64719a433082ba92670f6c0c686fe92630934991491f923e24c417482ed12654b1e1e292c7001650aabe1c35f0c4a0fd42e857c1872e011abdfc08b03fd5ef60e892f0af770f0c21457b98476097abc2d12504014b9e85392e72f095ede1fa82412f3d470e1ec837b23855ed6297855eaf670c5c288532b848e4caabd8c0e101c65eb2bd7c4a907595eb62c2858d0cd916262c185888dab1b542e3866caf571b6c33085caa94b09dca5294b4ac9f09e406f964eaf53057cb8d50d18afe0802083d0d1020d0d9e237836686f30fe41bc57a7833a047a472c1d111c95e9602982b10cda433c06f9073089d484e05d9212af4748741b9579581ba57c284dd79521355e862bf92e706e55e7e02780bd01415e7690e9096a5e3433c978579b833e0462bccc08d214d1cc6119821d0e6217e2b90c3f32e415e5e08682bca9cb0f0ca7257958016427a1b4c56706220f941b451b38aea46cabc9c0a124f248441f68642af235e446ea837f207d5e461bd837d1bbd38062ef8a209be3177c4844b819c0237c2581c20f1ef52a7e54f8b8105c22c0a57ecafd17d60b845bc578f950e2a741768b1a950f0ba41738a8695132a7c1748a88ac0f24fc4d689c705da27da49fd05b138a0b844ef4931923e24fc4aa491f923e24c2ae3d5c72c0d2a6e54d82ed16315e36af092a8af17045434e84849cdf380cbc58e011cdd5e2e1838e011d115e262d4863caf0f0fe4b4c858b003a0de2bc2c00b06e55e0e0659148af0313b49084f9580820d5a006c4bd00193d9e7b38f9504163712712c1bb0a3135c67168e251ae1247e48f8920950b0b9c1748a84aeff19fcac7577d9d1e35f41068e86aef70a1c45a577984020b0a835c0bf20d557de17495f6aeef2b6c5ac82e117855dd65af8ae505c22f2abb9d6390c0e18fabb8c4bd09862ffabb7c5df13f15db622a877d0f56071a96cd2d901312a261738a889baf0dfc1bd8dd6aed74b141a75769801200741aa57678512118a636c4c1098631b2b5ec2e72e4d4dae77b936aa9cf1764a73555f836a188277bc52d0c121a4c77b858ea6d714b430493950d264dac2c75495887a525287bc2c52539398e25d955e91371af435c889a80ab1ae402a48eb80e201d4255806f215e0f3a46ec6670cc65af2466c4070a25231621980eb08ad230e83a90f720e1229e4538e629183230c44984c1098612f446093551199230e25e84b71bde4d5446e48ad868e59c2258c8ad118a12c446148ad896a12ec46e483d907a23ac44988d3011e02140098005115a07140db80fd2ecb03ac73c576381f24a82a0dc6230db51e3e1c685d90f1e125a9b5c6930a5a164404780850e76526ca17863f228a48d403081c3029546d6049808f00ea01c48da4ef78126005c304907f06e13b6e338941a9cd3) (q (ReplayFast.packedGroup 6 0xaea644c4c3097a3222b53c3f52d4d5e8622680e4a5cf5e842bf801d25ce022c10059098112027421559078996131c61658b9b17242e2bdfd7bf214d64162618c00b207168c80c543d898250f2152d5e1054964069668699090945560be91548e0701ac1148702b1ff031421558fd883a19141e780b731ed63ee0d7958eb1f312fc19c9435038d63de1e78265079563d653185df143d55beab78a62b1e718dcb5858f18bba1f7ac77c523270963b634b84e30dbd50ce2629090877f1314a1983beb1d7603c2cc58e9ae22199c94d58e78b564992c14d8290615639639b8e72b1c7176c9b758e183621c7ac6fc1b531bb055439e58db82aa4d8ac6cc6710bb66002c6bc2e1240a39ca9a4d363269239ca245c16302c20594071801b013a0dcc24558d582720702c69c6712e711f0e39f878b05b219743e158d183360582c67c4330d7a4a2239ec2e10e7a4d8ac63d639245d4a3621e928cae131a5418b829f06e54a362309709318e4a32c66ca9d0bbe2a4ac65c4070c65632625b8c2eb18f0c5cb05589babee2cdaa8bc4c52cf5443e8878620a76f545c9db967aa55702ec8a840e182c6038c00d869d01c205840b2809d03364aac0cc989b06e55bce00296f2b18b01dc92f58c38a2e147c26298c2a68f1a5427486df2cfe4d1ab20c1af06151e4e3c987910e8e2034b2058c3834a3962bc5c4eb2f155076180823f28390bfe1f582feb18345f418558bf8cd2199cc5ec11301c962ee25b8b16b173582c7ff58b78a3204e40c898ae8c2b185402358b58982055421990fba1f65b7ac59d7dd04923272976d2ed238d62c66cd813b1d7162be70b81bf0a3162b62b884feb10f0694b2d52d781d64b5ab21d887254150ee25e943aac83590cb2058ab897a2dbac54c1b526f14d8e17096de88071a3c2228d8109be4d8a1e0ce130f3a19cc19884032576144c0b783c0b14f06d4b004ebbaea20b9cbab4e7b9cf65a7c75d50e9a48643a40ae4483888a120aba8c4c12ea162962da821cb14746fc8d098a1ada60f4a5dfcbbd0bde2efac4fc1b52b1d62762af97b50ed9626ebd682c2a77310743224bdba7722f6a241c483094d626626f9274b12f111427888fb0d2a4d8ac4ad7ad057d624e27888fb0d2a624636f988f83324712891d6d72ea5263e8918bdb035e263a4c8c991036a25428a5d14b1a41120e222848325a962369d484a6b1170b9c40158898332490ac2bcd8109be615abc7c52f0ab64b149674afdaf1e2bf2c43cd8109be502aba3c6032e8d0a7e27b829eb0af48dc28e40e181c2058ac1fc67d0cee2b9287ed5910d122c32238c43908e243f268ccca71a3103de07880f7003d51be2ef946eaf7b030cc2b48c589662312bddc67f307d5ede0db988286cf0f8c1b35477897251daa34c68128d14dae2cd936a9def166c77b575587325d5287ec4b521f9480e0ca9202aa43199ca9048f191e21cea92fc4bd24bd22361ef888ca6070acc981573780ea5eda916c0c52459467e037919e9ea714d47a95703847e56fa67ac6a119e95a5e34a9736ac3f10f4b815315802e4c52249c6bd092554fe138953ea8731adca1c55f3809e5a5a9ffc67327fd4d7e339935ea10712d4841556d84f257caaa4c5d72a91521e25c9486a88f175ca2354858bae5212a90c44b2a4123c6478956c99eb19dc67a476f89661dba9a1c4b3268552d613b94b49c33307c61d84cf185d1bb6376961e87f3172c2e883f91c31231e21e88c6aaa7128caa9510d807a4432082c18502095e461f497baa5ff066497f4c9d8cc63272805d7912f7a40da75aceb5201562166e191bb202561561248204a56b148cc2a5123836206d44a744bb89760ce495a442d885a448ac41d60122fb45f48bb58818cba0b62c3fc4b92a2239b2c3ec72905b900360da800cb0f7178c92748cd897623329f9c5232fa24fcc0e3587985c26192c3bc737053161d634483630a4607dc2b658738ce2531e12c94c6aa3f1d6c205879d26a6547c28653e785da4f9ac38c6871b49170607585c0b0df19e47365179a2f241e2c36c4f324216156c2a90de8f0f12e43c3586b836a3962c34c1b71145619e0fd81e29e271774789586584d637e2c31c67325114ec634082e723064ec488051e9adc647a42315861896e0554a98530ba6161a8ac2fc1af2c0151be25f946ea4cf19cc933585d81d63a42c2dd2d129ca4a02c2cc5232aa9615e1f78930a3b309ac8ec5855a7e6151ac29c4c101d6382c96e5851835e41e48be9600b09f0d1ca4d584d83ee3e9272cce591eb15ef6bde904cb09710fca2691d4b093385c2148516b08f147c8958144b08b0d3c1aa803b079d610e0aa8d16b083175c4f8583f8a4e17bc2b5583d814213ccc1dd233095560e63088046ae471a5c15d9723057d60de3388673182560d61ce8757089a03f401f803726fd60ce2e885cb048e189298fd31f0c891ca603587288907128424157b3890e034cad148fd91fa5d1cbd992d0b06316842ad5785857a0afc1249784b05f0a248de471b82aa06bc17086210e365b7a965c663259560b612c8fd29a7f040469f582b82aa5b7ab0bc2712c2d60a68818298b04f4494aed5825858e26cac11c2df0dc5608635e89dcb03f1af413587d6b03b13c4c0dc445251d60663d49554ae1b5c344f2535b8a42193c9ad85ccad935f3433396c885930b248de5817a892) (ReplayFast.packedGroup 6 0x2049bb80392f693e2695184a69ec30e7493484aa9e8f16ac2ad4f458b564b1279fcc1b2b12313a12ac003323a095400f4f3d89c6199c33084a70b8a3b3a797c68b1db13b9e00191669db3000c2718dff32223b3a769c1bd2cf93b3e27186da9d870e84c1e4ec18a760f82754c61127253a8e27185189d431af44e44e9389e212122dfc6932ffe1b6c16f85e305ae196c2df4e91896e54c273bc5a726ad39d635d908e9cb703148ce4e5781a60462721d795023138d632686571d2138ae21898629c3f176c7094da58bbe369270dc4c730c10c0e0fb83028d971b2c14c4e0d8866499a705c4c31cd937ee14588d09bd710c49af4d9da79e1ab26b8cf0f1b3a082c78b4b7d96fa05bc6b84de1858619ac2434ddb8cd6119a6ebc5a51169369635d969491eb0ba496d48e9a8da49da25dc5df0975239670588c78982437a41ac5231cb520a6170830a852b0a5476447658eca3d823ecc6f12a511efe12c8fc88ecb159c7b44763896e60023b0c8150cce4a3a3aec20f1b551c3ec588ecc8c5703e495b45fd8ce24f722cac58328890fc61f88de12082413a2c6c6690cca19ac2ca88f51cad160e2e585d1048e5bc21f8c8351bae376a1f2c0bb247e11a21dcc4c101d64b721b3c0d708be443219fc53303a2156a188c2f91f110c161708da526964472158d3890f7e3d32083c1071bd5081e103816d02d239da103cdf702ce386a0edc0712601041e706816f02ce37ea078ce3902de3caa027d2e7005a00d418b804f214e4364046813f06e60ac41b8404f806a0c5c973802d009e041c078906f1eae582c1b992cd2396024c04f809d040e00640ed81dd3012231c2e9843d28320c14575901d1ffa407c47486cb170d03c68d0803525ce00b40279799062e08a42c6858b06e210f415880f1224a007cb118073192e23a443742b1a54208a68008354820f00d48538317006a013c042808d2bc20dcc1b881fb0b0a57b2016c04f0066074485397bf010a022c046932d005a4b9c2c28229062e5784af68370805b074401997bf214e022c996802d0af2160c0838033214e013c04282710d36647c8b499270cda41cc05f808d22ae57bcb8c82290fa6486a114c03302050626822905306f6417a0bfc1551729041e027803303a2429c01680852f7e022c996858304e257b434d991f0af25e94081c55903dd00b68b48103005a04fc806402d8206455c723810702060ac41148033214e022c996916903a25efc41485730d36048414880a32556019c0168e751e7e032c1ee9149030a06240c58ee71e5e5ea479e402d820e040c158804900660744bdf90a701164cb441488e50452028c0bf816f1d523a841ee83b9005a1fd2083c1030066429c05f904c820700cc0e897bf22d20b1401990a701164cb40e897bf1052455c05f88e5020638d401990a701164cb48b481d12f7e20a495580a3017e0a4434d8573045223941588103020e048403383111cee3d1c06583e5229206140c5983f1dd25ea47a2431180ce45a409081d100665efc14890a7017e028c18883e520c10c460bf914901963a4a083c057027e6212081c2b1045200cc853808b265a45a40e897bf1052158c0908291014601849559157067e0c441b3837b2386041c3b187650e1e1e5c081813f1c6d040e2b18121052207bc6fb859d2936032c3ec81031c3e062431585fd100631821b3c31122ae390a188c1d100665efc8b492ab214e028c045932d0ac608a4158806706220f6409082911e6e05fc8a480cb1d4604fc8014311862215048d4433f9fe23c747158fe302fe019c1bd8760856300cc853808b265a0744bdf882900c20d9c15883f11d850c461dc802d06f60c448e1875d067d0fc601990a701164cb40e897bf10520d9c1588033214e022c99680bf255645a402b8ed91daa18ac1f8813f1d910fc60e881ef028e155ca4d91451f823b3c1bd8b9e856300cc853808b265a15cc0e897bf0d3645a405f808d0112021403092ab00ae013cb7d83f10562043c7c081ef323e155ca4d98ff1fa2406c28e98850c562e7c5ee837b264d0d9e76991692556455c0998ea71c8e05bc79d42299d8239c4030836704513b0601981d1214e022c99691692f7e018407f99271d8207448724ec1845208cc1168fb284533fc41148fc686cf018411c8233045a3b04b7d8fb0820f062c237810706cd60fe0bf81891e65448624f83f32c353bce0aa91209c5b3c7c71681691de517f61ee822d0c5617f2a3ec38d28f91bf612c8a72882319c43398cce87af19ecc1f43b387ae0ecc20886fd00f164a61768b1e8ec30c443b055edaa6a57b2c58d03108de40927e0cfc131611d8602683e50ec1649e34d9194b24b5844c91d5db11ed46561389194b24310e45db591f8cda6476226844b003d59465848bf305c22e22192c3252ca163fe36e85049f830c1c7664829905246a2036c06b00da3f021f8c13b054e0fc2917d22f013e63fac65c5dd31955ece8de868f21ea485c950843d2ec60b1c27f97b2b23762dc24259198a3e065428b59178a5e1854c19591588be42eac89c4b50a4e17943c759118dbe1464bde8516b21f1aec25a93dcb21b02741d24ee38846190a75bc6b70d7a2e32758c3630ecd3abe5cf81b5188508760e6822f04391bb623786ec82fb05f40c2817f03123b8a0beceaf02fa061c75b4eaf9d623abac85ce712272))))) (q (q (q (ReplayFast.packedGroup 6 0x1f043c482d321050e3e5928b911d422aa4c7287da871750cc1c684b5055b0e2ca2b41ad834e055cc1b81ad03be0ab436a8c34855b0ce42ef84bf08120ab487a8c5284bb148c13586870ebd077e34586032fd2515c0d08233048a444417d41ad986210cc0d6939503be13148488c4a835b30c421984bf189206b4625852704ba50cca2b425d871a176475093a2835b31245968b9918621a2c30197e928ae0b7c0d084c5046608540d682450ca61a1417d82d718461d14164907f0f42257cc348c3c835b180ca2b84c50d165fa40d08433222206b2119d1f91d825ab20d6c2df165a3a8455882fb04d6091411985212d59069e0ab9837034e2fe45fe843318022c8c75081ad272a13140ef8c050bae61820efc73b0c121a4c29a825d2dfd06b660484b31802300c33c81ad180a175c1df41ad9d4230246008433180606b455388af0c0616a4b5781df0c7908ce3d992150e820e2416b821523f106b633c852304d608ca0d3c157306e3a840d38c31181e30e4ac385df097e1f6c3bd97d1183e06b4b9c8c34835b561c750860320fe61fc61741a7835a069c4fd42d58a4a0e342198339096a51f4be8935f0efa0b5492a438b8bc63b6a168cea129561f6a12ed0a306ca5c6a10bc0030c0618f4b57933f2f56172c8f886612fd106b625a81ad02ae60dc7508c13189e2e642198217189617641c694e7212213149ca8c490cf2149c8e685c2842f313c21984b50c06085c62493952dfe1cec262838905be125c9d3925a842f12d433c82170c0610cc25a911d0fca1cfc3bc878b01320ed424b84c50db6198434b96ad270e2ac210bcea10d49077e001869711ee47c436d41ad965a2ca459281a78672177ca64415783be2364168815717fa2c8c12e8b8e82f710cc25980eb288e0cf40aa8e4f0e3e1df43bb8781035a069c3e0878922ca1c8c24e849902f60e3c26287f5042e16fa12ecc07306e3a845fc843304ba0cee262986084bb2fe42598ea10fba1bc4a2b82198bc654a20abc1df306e0e2c0ab8c0f2b0e172461a4159886252120abc38b03be2364168849b306e1dc42048c191722102445888b3071a12d475098f10fba3b6c4cc87890f5e1bc42f185e90432420ca2b815702b2131424b94b90876303483f8c110f92632c19d825d0dce1c0a3b8c4b503be2364168849b306e316c5ce8ea12162096484a82c705c22ad21c5c1df05a2126cc1b838b1825126e5988b2d164a2ca4204c339071a4564aa082b085a3077c46c82d117fa30245fc832d9d4212ccb0142d183be2364c1b8ea105a2303c59288b3182e30644588c1318360e343b88c150d262e441c684b531e2431c4cc8edb0f124594196833b0432085c2f185e908121eb4a73849b0cba1314c1182d88f5b055c0ac86e48813102412e92c88ee3349c60c46d58672172625f973885a360dc0ef82d10716236425f98371d421f743ed87ab0fce0ce49c481c718ba193c3514565898a4e4a1c5cc4b186210cc0aa94e685a312fc5988b2d165210ccaa441df83be0b4473b868b2d4a14d40af819b25ee19b2168c5c90aca3f041c58fc105a21b5419c8c3718aa1dc47a746d5867212fc36a47718f5a1dfc04c46d59d424104a388c3285a312fc80d41df83be0d94c1c82d08bff0b8455942d19cee0b422e9c0192a990b4616885c98b5a5c64851983885a30b442b2cbfd1812301c5fc8c01180619e425985db077d0b467e082d10717303c60d8c150cf212d41df43658cc6586c89091fc85a312fc0ef85a31f820b441a7983720360ce47818ea106ca5cf462a43659d4217f40aa8c3285a30d3c5968b2516522cd45978339097e19e495a82d109762c9c36a8b2b2c36185c83f42ad9d425cf2119c7bb0fc644720efc1df214608cc34594f3074a0c9c3368269055a0d944fc42ad8d1619b43089415055a36ba1b2c9fb1f8260dc75084bf06ca30c461995872e790d96c1b843306ca280c2b28339097e0e2a1b2c4331f823a845968b2f0672148c3af8687271a29ea119c1df214608cc5fe8c09180e2fe460085db0b9219e41b28c028b9312cc1dfcea11cd908ce0ef90a304660d962d697188467077c8518ea1203a3f0475084b5203e08cc2d18fc1069e60dc750843306ca2ccc6308c55189a55ac33c85231e063efc16a875e86cb10cc25a8fc1071260dc750836506721f248208c3f0fee39d43b883be86cb12d480d4233896a3f0475085c9203e12d42d1834f20360ce47819039209639c47d0856702aa2cba0efc1df04660d9473b456598aa148c750938d156e071c135868722790e2e75085fd140908ce0ef89f906ca0d3c750823320390d9629a86110ba508ce25a8fc1306e3a842d1901b203e12d42d786c91d4210cc19c8fbf0daa3c0c81e838b05a20b4c16a90230db2174c82585210a7608cc3af960b207215942ff836485a30ce459a8b2f0cf212ec95a8b2b09d22c9a0efc1df05a21a2c6d79331209b186411050419d4217f2168c9f903be60e475082d1203b30c46078c371866561c25f85fc85a33f04c1c85a3069e60dc25a901b13f610cc19c90231e06055480e82d0a03f306cc378c148bff51ec2ff42d19d422ccc6308c5505a219e4291875ea03b643c597501b9f823a84627986f18913f1e19c85fc8dab412481e84951e05077e122822103c2077c36a4fc18bba177c6264fb381024ddc01b84669f63) (q (ReplayFast.packedGroup 6 0x60dc99f8957181a5a141e68ea118422ffcab48c3f0862177c12e9111155d0f36bb784b91d4227e4ab289fc85930f34609807704320b246068c170bae306cc1b8b910f5e304425e85c8879b01dcc4b807704320b2460687af306e280c50584c11d4216fc3ed875b0fce1e745008d931726545c1e64d939d4216fcac04c0d8c060e746c9881503c219843a2c2452fd10b2610c8077306e1d146098bf90bbe306c5c884c3059230442e4c1b50b910b2675084e3272a3054a2a82c8980743142cc4999ad461f923a2c21900ee60dc260899914061d1460684f1272a300a1e6d11d0799300e7509837180a1f6c3f38c03306e3cfcb9c8c5c98074474601838b187d303660284c11d421d6c3ce87db0ef61f9c73a911d1cee4e542628c0d1d8259ecab44c0d981a2e3a3a2d83700ee086450184c1267e3a443a24ec19d421f6c99e877b0ca239b473a4745ae8e180c750976f0e8a1f6a748c003013e023404e8ec28e8b1dec3a28e7598125f4461547458ef61f9c83a911d1cea1a5c3a285651cef300cbe88c249ceb2a9cbe88aaa9a4f180c8d886db0cc6198434b84a925c25ab24ccc4c1043201dc4ab94451332280a602c5df0bae30124ccc4e3272a1ecc4cc4c55a4fe3b3a624c33925693036be88b9293333a845058a0528aa26ba4abc60309c63b3c79e91b10cc61a5cb5692e12d8d086610c89fa91633a8450389fd135e1494218826b2ac5228e0a788fa843328244f08a030bb622c44e48219306e255c26284c1114522ce18487530e6e0b2c163895d30ca2aba451cea10eb61e743e688b305be36bc2f1863114020c1c4514957a2c20b7c459ca0109720964b9348b184323cbc03b48af84d6619434491428feb0a8cb6047c98982130c5fc47c5885e19749ce96c68433086450545438cf610c473686a30fca1de4c0f854321bd086650487c90432176c03b8ea10fea13c43e28c11181a19ec9b947f58f9201dc4e4821913f6176c3fa86750cf219ec36d86df0bc60b7c16884b9187e3084754844526a23102168c5db05a11fd62ed8ea11b7d1f2603b84e313921f245c88ed90a321a5c0d2940715511f669b182e102d60c2a3e4c2190f8b3a8426095968f8310bc25347bb89c63b64c248663286d0b263d98aa8843301dc3dd8c4d1826086461e96e9189a12e46278ea11cda0b2433d8c4b303a308a10cc077182660dc2608c4d2dd22e646278ea10fba1bc410c47bbb06e01dc6098b991802313425f8fc11d421f7437887bb187a101c93047bb897e3f046278c4d04333a849868ab10d2e086476747b38d2e3b623d7c4e324e91d16138980e871712fc19c84bb0c9e1944bb641ada8de4a120abc1e501ce4a7203bc9fb02ae01dc0d69837139244443c0838b172a30bc6198aad036a635a1c5cea108660e2c3a28b9b15221eb6291826b0d0e07dc87795410f891d163a287708f03000cb4297610e751dc661f98df15651d162198ea10a4605543a28aaf31c25a04491474584d61a1c8e9936282af000c4e4815700ee06b49aa9685306e1d144ff9111000610cc9aa96850f0213143b88b9b274a2a423c0c68b22c259fca2e4771940a26bc3afc15526911d166188b99189205549a4911115611d06823863e8e07074cb5646e78cca19a413997e921ca5ab203bc07713f51b5625b87df22ca05549ca873b098a0b7cc408e908b933a843ed93650fce131488e9395182901de0d6815713921724a4689ff306e280c4f080770b7e28043018155276e131426386db0d2a27f21e6d395140901de2198ea1079a2e84622815524c253243ef86c707fa0cac3c48723093a01dc92f43cd9d420f340aa95a90fb613143f39395223a2e6a1e6c4331d4253243ed832b0fce44741e683fd30c249842629395187d0f3675086c70e461f7c3c4815530c212742628389272a0f34c628c3e8b9306b42e481568d4b63dc2e1807a8b93126c05ac41d24ea147c1c980b509aa63dc2e1c00b218516fe2eb8a068937107430183ff20fe18f4321849b09da0dc42d48f090acb14d4b39449b8c06146c8d886db0d2e4c5a24cc155118a10ee94996de881308542e641ad93f606b40ab9837139227fc5018a090bb612cc2198ea10fba1f7c3d5878922ca0554c309251098a0e24a2b91610bc60b7c9a982d907fa196c9368546876b0b84a1d438f85c25a221c5cc3d31c25a044af432d807613520efd81f0a8602620d6c9fb035a27fa03bc07707120f320d6ca0b03be0cb42598ea1035a316c2eb9602835b60dc0ef81ad065b12cc6268c4b05933a842ea9603189d0ab63ec87dc83bf60dc50181df186e30e426082c883bf280c0ef82338bb628220efd8371406077c11982ad065a315c308838a85a33a84b0142c99d424ff20d6cea103590ab60ef823308660ab46308ba105921a5c168438b8d2e10cc168cea106761b6a164cea109661f743788218855b12cc1684233896610cc75082330eb61b1c3f28747055a0b2483a8ba085933a848388215261a5cb462b42ad956660e430883890aca39d2119c4b308663a84291823304d61a1c84642339d4261bc55c41df9d422ca45998b35035b12cc9fe415782ae27e20d3c233048a07841b296ea82af069c0ab9837035a303c60981df182e0ab487a8c14855b2c945c8838b087230341c685df096a3a841c782c912ae0ab42748c11036e1f743ef85c3225e) (ReplayFast.packedGroup 6 0x1dc7c6821b12c222fc5fd8c1f083a10fc271967d2d8e4e5491c8c252b2a119a45fc1af096e1b14090867b20f246343f287ef04a21ef43ac830b05be1cec593841d0c86178c629832b07a65c041c48f4d166230d4a0384e3117e2ad2593c4c313f1126e10d895709362ff24b0c1af117a12dc03b821b320a30c45969407083a126c21f84e32cfa2ac4b639395031e1a5c87448fd8ce23a840d7875b225e1f9416f9079223a1cec61248bd917a282a45fc6970dbe517417c872c917b01dc7c68a031166086c3388ea10eb61f9483c911d164e309436a86930c123b3c60f48b39166086a45dc1b7280d22cebb7849b0b7d18be30189570936069ebf481a70db518b677286dc899b3a84b738e6c8437086c4f042d1887a42fa10dc21b21620b2c266821b26ae01dc88882d116663abc6218961156e485439e8c2902aa23f461b42d18436444416890b1099a18b431784bd187a4b6c61082e104b222ca317c5db0ce26364944875105c22ffc49142d1899a086c9ab8077244223f4168462d9d422cb49028b2a899b086c03b92831f1a444416884cd1666258455b82c9186d133633885db099a18b425b9293183e256c17088ba8c5b176c3388ea131b21d4412c968911620b8449144cd9d4224d459484c9835e531a168cb2d12be30c455882c9835e6372157cc2708c5086e157862d0ce2086c59a8c61099a311210dc62d04360abc03b82c9187a0b445998eaf0992625c61b44c9917a01dc0aa873d09922ada168c6711d42176c3ed8e6d0f46193c6b5832b01f24a9a164c2d11d5e310c61484bd05910b4616884bd096e18ac617462d855e18b2264d14325190abe03b8ea1250613241578c4c899301dc9418f8d099218bc25b89fe8c5f176c33885071d421f6c3ef87e722ca18bc59a88bf185630e40aa843930c24d8c2628ab90d2e308e8b386da8c5f176c3388ea10fbe459488e8e6d0ca2194c33d862f164e30940aa986105b2131416f97fe899301dc9418f8d189e308c618867b096e13222dec4b71cd9132675096e91cd9086e03b85bd09922ccc6268c611d5e310c25e82c9043630a2164cea12b0245e412e82c9098a131cb878c36987b12f425b9897185d13262de862d187a132425e84b712ba30bc0d79897188a308433d92e08993176c3388ea127fa132462245bd80ee3a847c685bd25064734157cc3718c20abc25b82331cd94a0e21f92b72d8e138ca0551cd80ee3e342de92e7096e241c941869723994b9e3388ea127fa282a5fec4b709862ff295ac6930b2e19b2902c1b5097a176c33888252a5e44ba7e0c0f921ed22ee0d79204917331844b091ed156d16f66278c4d25ce2e62266c5db099309640a9421b80ee1aa43f687ef0f421d6410d86c51f82097416485db303a22ec45c8eaf188630dc28783b7061e144c26684c905c64ef210dc6a90fca1ef43388ea12c06086cbb884bd185e2574c0e84f125025f8c620838905be1494c3d85bc987b19c47508b33166a4ad49fe462d9d42313c6268b99187a1aa40da84bd0fda1fbc3169602a39b473416f86df09c627fa8e6c1af23994bc63f787590e554b9e611895f0cf606bc970c25923194b6e25e8aaea56b12f45955293896e2ab2594c4b716514a2e5968c4f1732257c8f68ab0a5133a843ad87510616425412c8eaea50b0684a7482faa4ff3a8493f52839392278450589af23da241a93fc21b172949e6b72851a989709742ea8c4aa4db017c14750ab811642aa934c5790ade5c7a21bc6e1032610da930c6930c221b8a92dc08d013a06fa600cfc10592300227bc4f70141495e27786de9d0b1a5427b8e84a4ab28044d789fd242a241a457c9070ce23a8450289af13fa148c17088aea49b0bdcb455221965a2e6461e8ab11846257c90ac2e1036e48169029864a3fb422c89c86e298a70144a448c52a3e3313c5cc92771561474e72182c2a39f199c33598eaa39b0edc50551c3813a188a1b3c0b700fd000e00183669a1f000c68741db8006076a8d3c003323d468e001991ca2cf000cc885161800657b2886c003221903de00180f6854b000c15243f980060fe28acc0032f79453e00192fea28b000c98f51438006473a89ec0032fe143be001931ca18f000cc0445978006165a85fc0032afd42f600195f8a127000cabe499580062652303c0030c0d4246001914ea11f000c9784931800624c2846c0032f19420e0019792a0e7000caeb506f80064a0a830c0032d0d413e0019706a097000c93c50418006588a81ec0032a7d407e0019616a03b000caf4501b8006560a7dfc0032bc13e86001928a8c3f000c30f4f3d8006468a76dc00326293b0e001924c9d83000c92b4e91800642f273bc00323e139d600191a69b27000c85f4c5b8006424a050c0030141007e001801e984f000c8394c059d424c325ffc259116306bc18747af8a7654da3c0d07f09d248841f798488b93131c8bc42c98bbe176c603425d8bae176c62d421989c64a3a03bc9fb00ee625c50189c9043201dc164868b30da60dc12e84c10b925d541b887810f5e27f23c0c6090b3e1cec3c085930542221a3d7c5bf140e281475085250fb610c494480e70d0a4234a10826903ca0a3c16388b08b9360dc501825d098217245fd8c2706725ce22e4cc0508623a8499e833913f10f3627196c72b5e12aa12ec0031406272410c80770592))) (q (ReplayFast.packedGroup 6 0x2ca68d4895e81ab03540b14b23837a24c255dc4e918452ae626f937c956f03cc00f4ab584f25992558c1fb1ef92abe17387ca9557468c8494aa78d6e457a53dc6b9287527fe35c8b7292c3034c15f495faada586245ecf530f8739c4b96472fa7f6522cacd4447888e42fa394c0d501f91c361769675099605543e188068a871074c61448f81a2282a0efd12f310e1fc20d6d4310fa1061626084bd182105fe21981de81a306b403b85c901a226bc0c2817f22ee27fc3f287e30fde1cfc3b887592dbe05545ca98a7185d05fe4d780770b9205fa0e6c1a52c4214620bfd17710061f943f184c50e7e07343b896df117a05fa0e6cb0f24f6500a0c2c077166e31444b08ba30cfa3a840c281a5252e302c2ef8e0a830b0c2c39e8753030a1f9c83c8c2c830b053c0aa8d811875034603b85c9035a257c33e848f0d461f943f187ef0e7e1de439987590e5e04844b088030f960f9c4ff826b0fa25bf49a796cb053201a40c280d1039a08bc394854328060c24c53816702d6004496e8c108a8719f43378ea12ea22e44bf58543314a1c3408249ff961e5014595496197464d9c623472f80ee172417e9630891f257c33e80770b9225848bb88030f961f943f187ef098a0f9c39f87330eb2123c13587d12dfa4d3cb658299030a0734117872913fe500c18481b302d64cbcbf5872f314927fe0a7866f1d422e440aa84c1172a150c6c08b928e5345dc40187cb07ce1f947508c131732384ca0185b503661ca2247cea1165a2c945878e132806177c0d2848e92c319f403b8b3718a230745d184c124ee5fac0d285df252e302a4afc0770b922aec5588a7b15222aa433b88030982620c26297eb034a06d42ef8aaf28ba2a9a47ec3a30b9522fe70c84cb09ae308245ed07d310e620a45cd9010911123ea2e8b22835b01dc75081ad091e31946278c6115722cd433885db0e8622e461c48af820209ac17688af1bf122e655c8ba10f5a06bc31589628ee30bb483d91650ee2016a457c73521e21cfc3b8c4c50ee25b7a3d6ce590e7a13143b8c14f10211d0e0aa84b71179123e3a188bf035a01dc17e85c912be22bc2478b9f24ee1eb445c448f8b92176c3b880f922ee200c93887e5098a1cfcb6f814f091e20445ca91ed12b51dc62e492b70bb619bc8bb92710fca1cfc93f87712dbd22be47e87e5115d257e03b85c905fa06b494591f10f5b03e42d687ac92b30964acd48fd8e7e5b7c6318ba331b21dc60b592768e8706b403b8ab1156e176c2e48a910ee203e449181af0e851dc633792b725264a843b848bf835a01dc5968b330bb62cdc53d8ea10b924c343e5880309862ca42f384c5164610fc9478b3091670764b1e425d842a4d6a0d6ca0b116660dc45f88fd0cee45dc3f287e30e7e41ec4af81ad1552306417696fd0bb64f9c9699801042a305460b84c30a6a5f345fc41ada2ee1f9439f86771d4206b44ac87d12dfa053c10a8961180e384cb64825c92c345dc3f28ea11c3d257e39f8ea11826313455887d12dfa384c0a7821518025b2462549599d42387c55b48fd80ee3a846288abb18c6307433e85db1b7d22fe03b8b2d164a2ccc59b85db098249c245ec7df22ca1f42459c0770b9222cc31780770b9260dc75088af0fca1cfc3ad8a030bb622f4599982b186d22f655b8a7b25266362459d8371d42306c6278c6115722cd461c84c10bb64762457c6a322ee19f455d47ad834a3a7c0b781671c823c048ab84a102891dc655d8aad281e2aaa119c2332dd231323a1cabb1572630454846d584ba312c626462f898212dc60745c98b922a442e497fd161d1726c4d82e12bee2aea266cecd1b9a049c79a42b19806011a10dd331044d01de158911113c20ac403b9893099a1b5203bc2b1099a280c10d89c900ee18bc36a8b950b922a4203bc2b1043601dcb4b97b28dab2724b409254899b0ac48888a030562086c03b90f513923cbc7c686d5172a2e6c2668a908dab0ac4b408a03139242c414482b100ee086c87a8f8d08c610bc457462fa72a4a1439d45c9899a17222ffc4fd238917263b88b9a899b05543388ea126921eb421c8b92893718d428b42b18562282a1dfc3f7301d0cee2778e2485632784158833b140601dc10d83bf2ede16fc50089c9181a5d8c4ff89fd02aa49721dfc07701f20efc25e84b7256e30ba1dfc077043603e43378ea10eb61f9488e83bf21ee5d8c24d958128764dc4612449b8d2e086c03b8ea1165630fc36a984b185d0efe10d866f1d421d6c3f2911d077e50ec16f873b0bfe2cba1dfcc05155d0ac615889068677278410d80770cde0efc07c92b708c611a42178663065618bc50188b3016a2ff4028833b05be086c03b80f908c6198cbc084691f1a19bc750912f034a146428f84ef083a108cb7980a105ee133219dcea10e761b7c597833b18650efe158807712be22cc1df84b72506256a1dfcf8d12b219ec1df42b19416048415881c100ee126c25e84b7172e30bc0d78d691e4d126e158821b140627840d785c911fa126c2df8c0d2edd172634a85c90b7e28048d282df0e8517263378ea10eb644bc3f282df223a1cec36f8c3f098a4d9224dc1af140227f42e489fe856322f426184b700ee048410d849b189e30e46048957087e138c62e96c7250251741c49227247210dc23385e306560ac224dc9e1117a126c26184b70d8a) (q (ReplayFast.packedGroup 6 0x1fbc3ac87e30e6619f4170969d04120c22a58c5d70cfa1ae435187e52962586e70989e48b8759f42e15617ab2a1074b8091bf218a3ad41bd837d1b8152c633e86a30fca1e9c9c4832b0d72175cb0989eb0f7a19bcb01975b096e27a49598c2d01f60e247a685e313c6565420e94b10c852f5e5eb9362ac2712f4b0155f99366393c4db55f781d6130471a8e12abdb17544f955e98bb2278aaf0d07f1dba0fbc92d9692a74f19949d354ff97ca384a27bc4f909ed41ae835837d1b892b365548acd15aa53fc56b4293886219f414955d780ee3072ad7c5d913610a4e29395d106c615b41498472ab5b3ab46f281291e95387e99b87852536387c9e6523ba3da27525ebc167280d262e4c5923b17ad51ee335947a9bf314b46fc4bf98d322fe255dc69515750c1633c8304a1fb19ec87e55a9ae123d5a843c64d210d431e00a90c6839f17540e7534f8cca4d3aacac41d07a5562618d9914853f1a5414f536ba6d6418277bcef720c1480e0619202a60314c498044118cde1042abdc4412af505460348150ab0f19c4bfb55838d0e5cfa707c04d1c1d55fe2ef97f4aafb191cb9d503d8cce40f2ab5c6713029421e35f9086a18f0024863478f896a1e3aab4c2712c25552625f9548a90f175ca434bdb931e175c4c5923b17b5520e803900f06f64052988d3110ca2520aab2c663239d558e28298ae8763480427492ed033a0ec2811d0291ba20df481154e98d3219a4a74901c987730b41d3809d253230ea634d55d18d2580a49cc9392c054d3e335934f2d8d553e867954d807e0d5a617c09d185d551e2148826a8db51b463855418cda433c22f9682966710749aa8b32aa7f0ba47fe50bf887a4a84b0f80f3217d54de2618acaaa5f0c3ca978308aa63130c5d9552f835e247aa94c32b271154260928ed6a9e714dca9b54e986da1662661c4bd1985528e0f2828b2946153a5b4c4b716d1539e3d3964914ca51c4a738fa915b5539e33e9649146629949889470a993130425b8acea98f12dc57454ab887e138cc4896c6a92712dc5e7548b896e2742a42c4bd137151ee1398ab72fca4072a3ccf071d5a059c7a554719c26337a5dace13176951b69be8c6f174a56b49d154559c2626caa28d92117694bd627192f52cf9512e2608a2892731af432686570d722d4cc2e8938a88f39b433d867d136936fe9b1816b280d2cae3378b2b1b7d50de2618c94a8671a4c8d354318882316aa12c4b715d950562218462a81710e426b9860a80b006c1d34dfd829637f4bd3540384960cfc0ff532f89864cba9fec6931db14f9e35c8e2aa4df13042618c67896e319a8d6c4c1097a3302637c4c1098631ba638c4c118e12b162618ac4919b06d44664cc5898212f46624edda40249bc83f4dfd829a034c0a54c71898631c26fac4f923592a7eb3b891f1ff52a265448a9e9bdb37b46fe8df51db92b1e5638e6c987b130461e53dd95c239b2563c6510cfa19e4a848ac728f22bda570c67915c14f3e7098cd8a77b44ac2b053b7888a4b5425384a1285212229d3c66b2e494e960d0819d09112b0e25e84c315854e8e26084c318e92e962608ba495a3130425e8ad0a73b26ec2eb89be97cb6104a498be48c17182c2c9538d800e5d4a842d08514514df626084c315794dc62618bac997f12f42608cbe95c319ec33e8ae0a62b198498a53658a5a1a6421e961f242e0d1485e535f8886316a9adc9f90bb2281a068c6a101a116fe2df8a02a69f138c9a75351b0862e2a9a7d8890dbd4d2e26184b715814cc6b518806a65f12dc63f532794121754503531f8cae115298ec60f0d2e31444ca53178d7a1ae44ec53158cce138cc468ecea6030d0c2ac52ff85f25e5a97bd6b123c64b9e30b83a481af035c07e52db83f60aea949c52d27360c5ca67528d887a14b4afe528b8d2e18b436e824b05854a2622490f08c1f0bdc30788f6a4af0d1492b52858bba286207bcc2701ed4a0eb6a814c9c3f14c470f51798cc219a4333978501a6046404d819d22f149fe15581111c8549ee0898eaea4bb0b1455a8c5aa4af14b41a68c18a4ab496c28d40f781ee118a910c4b709863202902c43d2f1547c6143965e9e0b14bcae64e4b9c963c140b48f48a3b34cd4bed46058c0a24ea8e6c7790eb61174a8c51798a66080499151438d7a2d6288bc69b0c1607f42c850f18d3a59a283ec1af036a263283cc1b52ba93e86aa191169e5f07b4a614ee5abb6512a76dd16923421582757cc5b0a62407a720c56106863e8270fc533156d382e0a492ab028d37e629898b89ad7108420c80a09ad3023404e81c298a714b480f4c518d2e0be492b4c4f8bb20e34a284c4da8b21074a1298fc989705549db4c438bb20e340aa954e987f007400581ee987b130c63549ff8d7a27fa61dc81107e630b261bd3350a7a173261ac1e10b9d30c60a3814b0062427a617d2b32dc22042616c43f0ead068e08a81a298570224aa34c2985120afa612c45f0cd93086300863c983f10fc3364c19984e41ca609d69b100d304615d813b0585303e05e864498175fb42274c0791a22602602c44b089a0e9c91b84aa9807002c76d42d58cf60b5255bc0fb156d3006281819b09592fee1e59803079d2fe633384750b1d2e7e20e98452e012e662c58488972748a428f4b37a1e6147a599d275228a4a5a596d61f06a6485a595c0eb2e75) (ReplayFast.packedGroup 6 0x5da51dc4df276d1e0609597630f0251b21d8c6952f02564c90084e9238e0ec4bd193a482ef57a40bb484385261ae433e812b108641d43f687ef0f421d64bb1943f1cda54340da967b26f20edc26294e305be4ce251ad019202618ec7e848438d7219f4af48bab1cd91f6607c929e8b6f2d54a958b58852716dc26085b7108619f43ec82928b6f210c33e82930d461f943bc873f0b6e05dc2ea950b147e4b745eb89da8f8b19f435c87851cd916de5dc9137108619f414986a30fde1d643f1873320f61f943bc873f0d7228ec20e872f261a4d942db89df2506290a2dbc67d0d461f8c39987eb0f6a1f9439f8ef724760b849b185b702aa10c43e28a34a6cb28cc4e68ef71ce628aa51dc6b914764c329afd5191cd92ee65dc94bf02ee13041498843177252fc0bb867d0fb31a8c3f787590fca1cfc3ec89cc977344dc421867d05261a8c3f787590fc641ec3f287bd26be1b149b2841d0e5e512ca44832b2e0203441c494e71e9a178c3218251231a2ee4184536590864d7c362867d0d461f9435c961ea6bf210c33e82930d461f943bc873f0d724c342eb908514722754941cbd725b944de421867d05261a8c3f2873f226e48866df9756a26f19f435187e50d7239b4ba49137244206d4a0389db036a501c33e86a30fde1d649bc89df0fda1e84b3d84c50fc61ccc3f587b5272a48ee91d89d6a44328dc4e984310b6d44de4e69409144d16de33e866f0b6d389e2969432947719f435187e50cde1764a8c8a11139610c42dbc8c30b6e607a421c2930d7219f409580f9147618ac234832b2912389c1a380b5297e210ca234e2781f211a431591371c4e47b62ec89ca9c4f19f435187e50d72389c73651378cfa1a8c3f1873304d60b84a038e898536069407f98469c4f19bcbad8b3d896e2cea51dc12b01f228ec94f8b3c977707b46874b3d85262eec59e829299470b843954b3d8d724c3433e86a30fde1d643f2873f0cde584cbad87d916792eee2ec950d2812272a258c893096128ee09580f9052628ec5daca532812275251dc67d0d461f9435c866f0bae1494a44930d06564acc2338b61085e607a451c5d927c5213e25f8ca290874adc25b8a46852719f44218293109e1ae435187e52bda586a427c12b0c5603e44278469068e19bc35187e514761d8cbad8ba8852719f45da88430d461f94149949b065627944f38779118d0a4e4f3867d0d461f8c3c187eb0f6a228c4f7829313c12ed6421812b0c5603e442784631a5e11a42178443068e213462d942f0d7219f433786a31cda1f9451d826b2ba248825c8c46917220f949414843976a210c5dd867d0d461f9435c94fe976b175c42186b90cfa1a8ca4487e513ca2ed471384531cd9389e3bc84c125b92ffeacc9450908704ac07c84690c5619f419586b92912524c4214b9188c605340a484430376047a451cb912c2e2ef2427d5e9109a0d1cc74957b26be119a421cbe51cd91c5e9808c5b1c810ee621f9585102105de33e86b91cd905ce2ec8908825704ac4df812b122e04ac0b997e305c227620b9c12b13e104b6aac8308825704ac480812b025a1aa43f7875902e62ffc4e04173825604b40b986a90fda1c5c3f287790e3a1ae433781af2fc65d6c4d883b90d8a210c4d9960701d6614c0bb95f9114626d2421c843068e63a40f681eb1a1e039c0978059135d0ee635487e52c06515425b834731d257544db4173a73a1ae4b0186a90fca1e9c337948513765154bf1975b096e4e244d889b70656565421f92b32c0e44dc94c96c6825b26b4095c6b90d420b34337867d0d461fbc3f38759077204ac1308905123217543ed8259061e05ac0b981711dde389c7449137253104ae1dc86a1059a47b4095826104b23f42095d1ed0baa213c33e86a30fca04acafb89e4825719f435187ed0e2e1fac3da955713de19f442689e126ca01644f38101025604b40b89748ac4306c44f551edac420ee48f689daacbf14b4a4a5621877227ca427c3b9109d2ee60d282e12cfa5d3a51dd75b1621213e35085c3859a213a1dcc67d0d461fbc3ac87e30e6641ec3f2866f0b860ee45dc975b1476240c4848e73083a24543978ef7123928ee33e86a30fc61ccc3f587b52fc60b7c49f8ef7240228eaaeac28d25652ee61dc86a1059a0704b2f8f268773241433e86a30fca1de43f687170b862ee4aea89e113ca016426080eb118a0ee422e812f13d2279c19881a509be51744f155d5920a1a8416685c30cfa1a8c3f18733109a27844e3805904d658844f3810130ca0a74b0381f720c227ba5dcc6a1059a0704aea8f27120a06c45cb8bb900b203ac6e191df1d29575635082cd120a19f435181c10fda1e844f589e103620164aea8d9513c645a4c74565f835e58f60da8910ac470d1480e5621a542477c6e156178a4e07dc1b1856c947748ec48a89d730f228ea91dc52703ee39cc2b689c906c6273a2e1c5c313da48ec48955a18cc61b7aa58c20d1f91170e33e86b90bae52c483a94891c221f943f7832b0f7a1d6498695a12c2e587caca841d2e020e247a685e30c8609448a080b723d654bc914807b0b861b82b0fce1327c6283ab0bd61f2ead568635082cd0cfa52241959621242e0344b0b94b120ea1f9439f86b90bae4c346df87a701a256844e556218d72175ca58867d1c224c34a44832b2c3e4b445b0561fa0ea)))) (q (q (ReplayFast.packedGroup 6 0x19cc7314cc386e2402a5dcca311772298a65ec09f31fd311e90e90cb301d22fe45f8e19320e311a5dbc377201520be4178bb698fb40546e28381200d221675a88851afe3702633ccaf02022b62631d6c12db61b7a566cacd20052f0e3a6877697730cd4a1a8fa8976f4f646314bb592fe06c46754ba996ee2becc5a8d06910b22141bd8dbc967b027c8b14add87ee0dc4baa84fc959b370c1be900c957f19cc3ee87ab066a151c32c933c905b20b462f4abdb05e4a82538c0eb14db148cc7c4a3ba0de3efc9c849bfa8ce1a8a4dad701075a430c92d945c935723a49e6493f89861b14b0984b718f923a61a38d2f281a00e403d808d01720eb487148dfaeb6319a451c4b719791cb62618a0e87b74a5c20e83db32321cb243acc510d2e4d54307899490e3130c25b8a1290db130c59e486b898612dc5d4484389862cfa414cc510d2e138c767983b07ea0e9c1e6801b02b91ef634b8ece8f2b12dc5db478389822f0a3c0c7a70f7a4e24a998f4c8ee7130425b8cb48be73144746924d20363b4c05045f1912612dc46f43db883a0e4c93a43b9887e0ee418c84ac87334bac2cb9072825b19eca4b412b8d2e1b7a03cc12d137e04b403c85f307b604ac2f894c909be48f41cc84828dff01ec003815c8be304ac09685f326f904ae096812b0d72535cb01412b80f20f6c2f9812d02564df4c4c94c8825704ac03c83db025a0ec42d895af0be10f6e1ed85f3025a13044d943db8d7204b437f94d707b51bfe09680790be61bfc20e89b3135e26d4472832b2b2a5c048ab90c520151bfe35c95af0dfe4ffc9f18abe8dff1ae44518abc8be717cc35c812d02561f6431597632b5e4d2c1ed45f3825604b403c85f30dfe1dcc9a387830d8a1ae43c091768f07130456d4773825604b42f986ff0ee613045694773825604b403c85f30dfe1b1435c877307ae1a8c3c0d4550fc91dcea64937d09c63b649fe92750cea5224068833515991bfe315976301f211a419594c72eb212dc56e46fba2e201ec20f851e8d4b130c54945f1a4e22712239c5e704b2534a1edce6d0cf626d203cc12d290a04b409585f10be61f641d786b902421aa4b0187e50fc61fb43f785d50e3a1de43c187a10eb226cc4d6883f108226e40da967b2c7e0c3c18584c507b6063405882530dfe1dcc37d847300f226d40a792d5135605544db4079836a489403c817888e74b7486f80e906f6452423945f3825a1ae49ce96028be304b4561812d0d7256bcb0141779bb60a3a096c12b02ee1e0435285f302ee04ac2f8812d0f2a1f6433e86a30fde1d643f287790e7e28b442189d905c24d8c185814f02aa059ca6f92dd1b0228f23cac12b0be604b43ec85f10d4a05dc2d8867d0d461f943bc873f145a27649418a3c825b17c435281770f2a19f43c2866f0d461f9c3ed92710d461fbc3ac8a6d2aba29c4271812d04b20b7c9b0930a8f2b1a9409581770be220a433e86a30fde1d643f1907b0fca1de4283886d10d6286c51687c508d60ec453893fb1eb24de4acd83e7045a06cc5038331013206a43ca48438cde60044ec482981f211a433e86a30fde1d643f1873313b209ac1708e8906151f1650d8a2d147a548c503472f8982330a2f9c1770d4a17c4095872f0f0217ca397c67d0d461fbc3ac87e320f61f9439f9445297e276420e82e126c61cbc185815514e20694b3e8a4a8f03130425b8a2d0c56292a352c5f102ee295ca0489d88be719f498b8e6c8be305dc4f845b78d4616ce3f287e70f4e561a0bfc77902fd0a4e22286951d2505de33e86b9052605dc35286a30fca1e042db97d70f8a210c41482930d4a1e042db81772fae1f1442185070cfa1a8c3f787590fc641ec3f2878b0ef211ac35c84c11c264cdc43a887115765384174959b31824fec7ac85f3015a06a42f885b30f2a10cc928816708ad210e33e86a30fc641ec517952b11d228ca3e2c29302ee16dcbeb87810cfa1a9435187ef0eb21f9435c8bb50f8a20a62ea8e128f8b276c4148a588b6f1e0433e86a30fca1ae4a5f8e130f8a0a4c09586a50f025d8c47485b68f8b04ac14986a50f025d8ca5f867d0d461f9435c8e1310861f12474c85b157516de33e86a30fde1d643f1907b0fca1cfc2db87c58d7244b498645b78b6e4d8c0b58a3a80f303b403c47818cfa1a9435187ef0eb21f8c83d87e50e7e05dc14986b9025623a4beb85b1176a1f1449f9277036a29744e987811c251f1633e86a30fc61ccc34a936b0f8a274c7398a548f8b19f435187ed0f421f125daca27139a20a60da882894770c2c9bc977691d31a940bb82930d7219f409585b12ec6210c73685d71769210e33e86a30fca1cfc91047818f0241c23e2c1b511d259ea3c0c5b527f51a96149812b2ec61a94af687808d4b19f4095829302ee5d8c2d889e52ea21f1435c86a31cda1f9439f89c704d6210c9b598970d49210e4e3960713ee1f2c2da82d68f8b04ac149976317ca1e0635c867d1cda13044f246a593de508c4f445b1a52e1074c4c9275037a1a941c941778526210c0bb87810f8905de421829302565d8c33e866f076228ec0bb86a30fca44dc5dc867d0d461fbc3ac87e320f61f9435c866f261a4d7c2ec94e314264fecacd84330bc617bc2d88251303e275c2cd863ea26f19f435187e50d7219bca22930d17731304bad8a0e82ef04ac1499763174a) (q (ReplayFast.packedGroup 6 0x2c42542caf5150a2a6ab0dc9dd1236485452055858bbe2852696c215029e5b22692ce6d0bbe584cbf18908999f57947714c93882201e4ab78d391a52324c6678d2515f634b4ac285ef097e1a1c8af48e39926265c6968be92b0a1adc47156179c02177cb09959b1361584e2ef89e2abf331742f78c56abef19c4b9e55ed9dce307aaf5d46712a5579e62e8c09071a30e27d4c52f03c63ea29c3d6012b1e1d442f1873f270e5ac2983ca77260e19c453155d185ce0ba45455307ab8e009c75b8a690eb6201c9838a72ab6313142f18760ab5f39b42ed8a74ab4701e44fa5599927a2c844718b44a3df47bc9b2923aab0f535c54088e52b8d472e96691cb0b950fee1fd8504ab0b2fa457d82e91a593c4e0d78f12aaeb14d473885890b9955667f6846107d6198cc07502b8cce198c8e7859907ee496c1f5851a9cab12dc72a8bd516d20b845784e559c420ba417698ba9c43464c54c449997122c244d28ce1093234526b7c997199e341c5bb968f17d1230e81589a490db21b4461886a804f29cc2ed8a628047008c71080271add361e72a8d871af9448e79b8f430702366a7d3cfa7142e40fa617cc2f2245391e7238d6eaa674c6c735863ca75b4b34a19801d2759549e334828e9d27423c14748359b823a4a2c7c7dd106a163aa60c5db14b14e76c8c81bf0a3d056e0ad84a8a7134e749c453c583225be217fc2ff06ed40869e29020a063479c818834ea82f579c64853e38bb6244a99ec34d2c45446688c851aa57714d430a90db0ba142463b88b1094fb29f417682e9162129f653e82e7152540c61aa866107353c961e983d1321202fc8484f23a82e0f42758c2fd206138762e48a811d622a226e7c9811b9d30bea6096cd185e3872785c11f0285365690e90cb2a95337e6ca8f251e453356b7b93e299a7337466b85ef19c9163ec698d308a6f337c66a8cd2865314dc194858e97c31724416903488a31f7495d933d0f5611425b8c53b07373c2c1cd4af596e22f841708af48c4b022c0468624a75b14eca114a8195025dd258ac0bf1fd92a5e34186cf30ee2022540ca9705da2a0458a4cdf99c64eb466f502f8d6e549a514ca290bbe283a813d76f140531ce6638ce1080e31ca6e7cdcf204e0dfc817550999c2179c6724e3f84123f6a50bca171c7e333aa83c07914c5540e26094d6a9ff130425b8cba8f2b13043ca54e789be120aa6bd777152b2a5417382e914fd534e3309422a98f1adca4bc6bd13bd419e7da88569ea317447a885ca9c7f0cc419a8c92942f0ccc19a8c728a8b3db471f9021077a151450b4c61a0ce3182a43d7b52082160a6abcd571cd951b6338867312d9519e0d881af17bd51562ee85db192551464c981b512a540ae584810119f13ee68158fb90b7640d2a25d02d1b9a0dfc8124f2586fa3c92a23c1172ded50d65a28ac919061c6c5d85365a03a3c2c9b2543386e63424966809f1869508eaf585caa7fb4104af596eca7c73e0414a8920a7b3006c86b5031923e40c29e6d07d12994f166e6837d204940c627d898120614efe2bc85cca7775204c3153b7874630b25d4cba9199d4e9635d86bd16cd4e762ed891313aa28a452398e114a54e2648c89db145e2964c708a4ca6cb19a41cd901ca6c31aec35e8b6296cb1aec35e8b648e5f1cbc7364f7584423dd286bc3a32ea51c7e67089a51a2a1c7c5c44e1189f638421cdc39b0ba13f3ea8184a89c2320dc80b4e0d933a335c7068d0a8e5f32fc708872e9d97371479581271d952de635e8b78943b28742ee85db142d287653085df1439346686b8d2c994f338468a8b89134a63846904837994e3f3c68c84c719f520ce53a8a6531b2277a418d4f50d4520ae418882b1066521c41b4b2da42e433c596535f86fe370a99cc4e70a394c168f7923aa1af341c5bb874315f53a262ab85a89c9316ac80c458d86da1632723ce471c9136de7448db6a0b30fb42144ebd9d5a54246f24ddba1ae568c00d95069acf41646ed8fc4820f041c6b34e7b9d7a082c9df4e198082386272ace551cf50fe629783f8a53f3c1c756928382da393291dc535088d2df65be977ca44b07ac2968447a7a6111c00f52218a6a52521f8c3cb259a0fc276ac01b06a9360e76a93051b052ee65dc8a6e9fcb36dc7f4837f1fc945be2969178a0bf411482f83811bc931866308c09080e31126c3d69f1b0d22ce30096ff11663b825ddc1eb0aae2eea8b1c6010ac937b6299855e9b7b41147f68dbd1bc9041e083820b1bd9391e1bf8e469027204c7705149a18a4c6c94842cf859e0e9289bc1d930225ac2871cd0709ae33ba80ad16f14ed3f2e0208352905f0244996482d905e20b245fd2d11c2601dc45f84fb20c53eee1a09345156d0ca633183289f535ed482091e29f4f419c6508ce12b6234827d1cee12d6216a27cfced300e6204c77387172c693e1e4098ed29eef40349dd8dc29eeb5f0c2e64f5ba18a15dc9484f51848e08827a6c827091d3b4e2e685cf00ea3b9a6d1cf4b1bca049c76b475d8eba4f146d1820d1eb51d767c3875d1ea13b3e01f80d69d6b368c7bb837f1ee93a4e01f83549d135c4c7f44e639b563e7c1c08fa6846f36ac7d1837f1f4d08d67e68fcb06fa36ca117c22f046e08d47dd4e19aaea0d52709d0451bca3fb41c08e6b20bd376e2dd90649b83006c00580fc9b7b0e0484b905e9aff) (ReplayFast.packedGroup 6 0x3cfe1a78077084a3e9a3abc757074e549404e92990951044625081111f9d2dae5b585168b1f19c42c74a17942e3cfa167c2cf28450f06a488bb117be2f041e08ba08efb285ca1e89f514c628c4a40845b0efa1ddc3d59165143e63bc68551f3b13a157c038906e9e73198c330855f0eae54548204f038c0647ccbf44b7f96fe2d745a28b7727e62d5a722ccf319ae5f4464c413d80ee285c09e4d0b96fe342cc6d8b008b472ddc1708afa827b168c7228f0302d23ce409e8e12ac8328c4a918a40985f10fc61792b2ab171aec35e8b16a86b2fa45f68bb117924fcc5e05353b0424d4a9efc5d10b96186486d52e7987622746164fc78d2e0af4bcd86de9113039cb7646178b0617340bb86171275126650e93a52b1612642088d6f1c0a28c4a1a87f729020ce49ef48219da64b9c2e8481f903e2224410439fae3e0e7a730d05f00ed38164b3899d1f8e25d26fbce051cc237da90acad9195e2d5c90a8cc6aad709ac3a3956aac372f2496e8bc0a80b39ac7f64993934a259c4ce897f130e264c4d18439098e644a8e1c9c32c36296a602c6bd28750e964ab8ea309c6496c60283cd094e501491b4217842e3d84b2086612d59047608e86e10136470a1cfc6630cc20e9423385d106a60e7c49d571f8cc619841d284672dae475c82082210c32172ab8dc6632d8d2ee6073943d17714e1633894db0fba1eac50f938531de149469851ff8d7a1ae45c24055a9b629bcbf0805514b545ae8ff916aae33422c89c86dcae27341c5bb98dd15f55c3e4c9892f287518b617d862ca38f3b7490084e9013a471a93cd6db023a064493c570982c2063c0cd9278a4c7498c52754e992a62c845e98bc131c22f7a69fcb6f05c22bca536ca1f14d228c45368a6294e3246c50f8a3114e2298a677d4e9225d265e0e0867119de262c4cb8d3f15f54d4ebf09352ae0f0884872809b013e1864c7f86e28933594424c56fb84fe5502b7cd12f13ba0b844e156ed93ea277448d89c30e36293ab74c66d27525d4ab49c95317da2ec45388bc0874b002c3309693074a5eac2e696e10dc10e9600580090c32185c11083a50ba15b9e224847722d745ac36f56e582c206640cd86deadc3439412282fb003a6432497c93d05c224baa74c1af12354c16a749304adbf0e7c30b85caa3e747cc36d56cda81a00dc3fc807b079602349fc569599ea237e3378e6d0d4631bc26088df0fc94166b4a958d20b24e72b64c8712c055a962148884ad470d1455b569fa67a53c2007d0cf001d5a6e33586650b060c649a783a52dde02748e25695b0920274c5756938da60f842e5568b8f6602d2af6c07b016e333a437d355083a1a5c3078c512f02479c1e580a1113a06f4430d67d0759194633787f71cda1c843bf86510cf2152242ecfed00ed216ea1f8e6c90af18ec80542d5aaba217442d885710ca21bc42482d510c155f6baf9322aabf181c2e654d39c0229929dbc01706aa59c21cdcee70736007a47eced300e63b9c47e801e99db180c6768f610c861984b1996aca4a7180c20e8419209a5ab433097e92e521b6a826d0db21ca026c686c4fd236133b67b097fb29a533069db8ab6995709c40778cab051d32de62884e9315d32ae0858ab5005a05223a6c74d0fbd2dd6773801f113a172c82685d096d756349ce434186822274be44b4d912657b258cd3f726c2580a462c66f24e21f6c736877b0cf234344cf88c519b12c462908f508f47494c35445b38bb6299a2a4d48d08ae32dc5de8b512abe33020abc66f0b664474351864f0c9a19ec3ed8ced19561e8c2a481572af916ce33787e50eb61af432688cd0b662752466c66f0fca1d6c35e84bb119a2c645888b1b07162c4a25dc64d0d7a12ec5ba48cd8cde1f943ad86bd0fda1e841388b4d1c6a039c14781e511322cfc4668b6a969b2d344668b38914713044514aaf8982338c29b8aaf16a95a1e26089ccad0b176c0aa8a4ca4a7494cb3fc4c1096e2892b34c6a90cde287493792538fce59943ed4b6db1da314427187bd05ee494cc1d4b43a69e3a8c76c828f15ef198c91c96c682ff01e4337966916da08645a186c52c46502457b86a30fca1cfc0bf95279376501e9b18155148d05fe2ed8a2f149a05fc4e04b4380f22db410c95272e9e53243ca9075280e1f9439f8b42aa4f2bdc7364b6d943a2db4563449d959e29fc0aa849c9cbf2874a1f875a8b671a8c1ce8e5f0b660794195879f26fe1fe400480372a4e3d4256fc07915be6074a46966515fd50264ea85db13b52bfeb3f8af71cda588c57f8a53281226eab3fd6032c462bfc4ea4adf95c259a433786a30fca1e2c568948d0eb6588c57f8a5313aa5024574918b15bd2b4639f80790cde2b443ad962315fe27544dd9673a6c634b48384ad1aeae5d446df8ad0acd31a842d18d5caccb1aec35e89d0ac83180cb57863d2c660074bfd5597896e243a0d3c6030d2a5d1c0d354c18d7a2b1a7b0c603034d2db65d2937d0d521f9439f8dbf0982130c59c4b4382d64d8a10cc4e304323d84ad048bba7c6588c4ea8a53117626ea25dcb4316da12ec5aa4aff8bb653044ed940713812bde33c867d15ee193433c867d2b2e2bfaa60c1b5298158d625e8910a7c74f8c48c562393e6176c4f6559996ee2d142ef9598ac3f22bc52054bd8eb25902692c6c51a492bd612894bc95376334b7e8b1b0bbe))) (q (ReplayFast.packedGroup 6 0x4e945b0ca630ce206d4b7c45fd95f223f42d280e515fe2ea44fa94ff0822009c9d286c70e8e17f257fc4630cc61104234833b238a47a4904984702821be47a64af991fa2be4570966524a61a8c3f2873f230a2bfc7368b611b7e509257fc6c515fd494eb11974d1cd9461657086a30fde1d643f2873f24f239b45b08ca329092d9650e88711cd92be657080e500f223f42d2918524a64d4c65c8b6515f2588c9ee4af996ca32e43518e6d0fca502439f8af92d0a4d8c4e04af9a80e2be29a9c66f0d461f949a9958b0f2a588c3ad53538d461f9439f92792cfe599473652f787fa147a93cd4090bb6549a929cb7108c6198c234833b091e50cc8e291e9308e050437c8826a30b01e447e8a1d073e2d2e570926f16771a8c73687e50d76195435e93610f4e2d2c0e38b3a873f118c1cf866706ca11a42e891d72e0d3fae4fa8eb3938629a44ee875f149d29660f2807915c214bc9ef83890d461f943c594a915c21a8c3f2878b1d66293452c906d147d3ace57086a30fca1cfc3bc8ae125c246140da8eb3144e26e44e98bd71c9d386e2128c6104b23faa66bd3a517a62f045e48b2117be2ffc3398e1a91fb0a1c47e4cbb99762b6466b875f16ad26960da8d1e932f456c9a948fdb1ce01e40b789a528011ef6518867329fe5374aae87f70efe287cb208a0a82df118c08ec6671e8d039692980e5059a0a3c08e93f3038223f4bf6811b02de01e48ff956f132e4adc3de416f981a05ba7c3d7ed1f0d23f614793f303d607b47cf95ff0c06349c47e96db2aa65e8274ad2372e350476166828f24a6039408e93f31f3e5fb40b7839d2ea6199c9ef4cefaaee4aca08ec2cd051e494c0728cef038205bc6bb8079023a3b2448d8e9502463c9a6bbc39d259d05bea2981c11c6e3a540b78f2699df0b34147925301ca44f427196c725ca49e403c891b19de59f4b698d76a4f30b34147925301ca44f4271928f0f75494e038806f010a023c0df82cd17013ace4db81f71491230e5c48d1511860554759515b943e1774539411dad825b6c08e48e9a74a33ac680843915e634745b78d1b0d0e09ac9b740e5859a0a3c07288e92c361c0c7cfc07923851ef63de8e948e07180c82697ed187e1c0c8359253001216a47cf506b8c86456c98c83d300823b4a826c60303d614bcb5896632dbe41326e2d1bb07a532be97b83e11d7e4fac37048e9859a23a45ddc5a920311c0e7b08ced0cc21c0a17fcd2f187d0396166828f01ca30fc5dd8079203245a42ab8a0b05fe2b325ddc0e5059a0a3c61f801b023614c46b98b712dbe4b3c49d91fb0b565ab475f90db263245a49138cd4925f352c49740e5859a0a3c5dd80e51b1232bc03c82cd051e07b48b48375016a0d445668a0a9b1301e451894dd0ce641aa072cbbb059a0a3c0729279195f0b3424785a922d20dd46e28caf2aee362293cc2cd051e23a60f581ed055d0396166828f1ae6098407285a522d2573a072c1eb03da316c4748c2724f25c240724bbb859a0a3c5dd852f0a7a07bc019804100725cf4aca8cecae7b16949ddcdbd091d2eee166828f17764eecb0d966399da593692996ad1ca2436ab0dc2cd1c9155ae2d591faaacf5acc9ce53bb801200640e981eb089e5ab42e885cd0cda169436993bb091e43646de53bba132145a5ddc2cd051e2eec33386610a5e14f423397ed1d252eee166828f27762eec0f794fb808211a25ddc2cd051e07b462d8d0f184e2eec1a3866d042e49e4b849662a7770b341478d730012074c0f596ad0b4a098486c95ce9917331c19c8c8aa5db03ec1684d81a40236040cc92eca42b184447e415b82b647123ded2151f4d17ce6ff87bd0be6184441442b58a6a184415a93f10642113a835d4ff23fe1fdc3bf906b23fe53fc49752479d1a1a4c92353138d2654ecc058590a5ff10fc95b889329662ada923c4e3079a623cbff49378d761af449b511ba0360f3a674d11b0bae491a4c3cce90202261a633cc6712e9462e9d294fb2775430e1b189629c5759346324d418d2e4bfa657c43731f91836a828a632ade28c49d28077066a163a21bd0c3075a517404f860d086d236e9d295050fb632bc3fb48d391b638ac4694d33801e157a685c411004e1f743d58a631a164b7c6994d0ba62629a2657c77b0f22342c65798cf19d23bfc6804caf995e32ec8c58cc69a172d5c5ae8eff16dd2ea69d28d3319f22e246708d2b16122ea4218956a8bfb342ca7f93a500ee35042fe833516ae2b64c6d8cba97532e24b288b09305634522d1cbe90b462ea2a40c07729fe10449d287dd0fb61b1c3d5877b0e8e52045f48bc927162f02a40cd0b25be35065bb8afb31b6341a27bc0d501ce53fc1958f5709ee4e943ed877b1462520422d49a5865610ea27bc67316ae335c6578cbb18360d8c0aa8d40887753fc4e189dd13ea28c45208a4f05c2437c0aa843a8347028427b82f903451c7e5f989a5035e1c7aa41d01b0725329e2088027274a53fc6538d6f1c1a559c3ed506b9f4e586a807c3ad21864952803d00f200e41aca41573b8cd240741a5855eae4f2fc45c28d1119ba5a3c4d14745ae321d147815215ae1e48540d7976499df496cb93492fadf233bc0d7892eae734cfc29e8b74a387470c4fa5727a44e188c21b5725896e293ab8fc00900f54fce76c84e31d46198cc57818f09513e9e4a980eb1781) (q (ReplayFast.packedGroup 6 0x11bcb5696e123625bbc14697b489e700bc14698e6886f0a24017439f9f563dec9d7820923a23fba0a9d25309e5050e4ee86bd0769039668d81b517d102bea828a3123fe5374376402f81ca00bc14780af02a60e7c208843702863912279c0790c19050ebf686030e06349c7c384f50066047c0a190ab0df243cc321443783ca16942138adf2a0a357468544278b4a109c0069434884f50fc50e8ae11aba39b21cfd7ed073e109c2d49279087e4accba983c30c8a463c8a0806121e63c2a213ccef24110e7e2d282612fda35ccae791510112047c705417f95c259945b24153815e00bc14780e503d607b40bf839f084e10dc7058359094213cc8d184a909aa229c0a986f90aae0f4a26ad15709aa0532279cd7300f23acc7c98aa303ee2fb221bc02f051e02bc0bf839f084e03945b094531c1612846a288a7278a510a213c6030a5e413440a8ad0873f05fc017828f03da07ac1cf92b716c10e7e99f852f2d5a343c11085572ee505fe057802f051e03940bf87d9073e3fac6bb8a7313ea541413082590783352c203439f80f235dc52c400da87e00321cac2591a99086694285dd1362272c18289e282ff05fc017828f01ca16ac10c978f1c1612846a2876d1e89086695b817f805e0a3c05782610b5605fc03c89f51c3629ca0bfd2cf2f1e34bc65740af805e0a3c07280af2fda05fc10c841d072a4bd474a967c872b36fc05a421981ca00bc14780af02fe30fcbf6821909c6255ca21926b2ea50866072802f051e02bc7a6817f987e35cc13085a5043205fc95b95cf22ae51d48a8841f07a505fe0f28b9102fe009ca4042198f762d8450e81e5073e2d2ca4040af805e0a3c07281eb03da02bc10c841d26aa13cc43083c109c644f4b3e8395084e12a21e0c3c1086d218620e801b063256548ab84d5223113ceb80855731f9086610c8dff09c644f44ab84a9094e4b94a21801b246e05740a1808922a1086610c8b60884f06f426c81db07a6155c8c743c18a5e593210ccb9103d6180c2978ced2d62006c75f84bb2362022c04d8e5122a2047c28a8142815f00bc1478d7301ca098405782190b564c04ae7915725564544042808b0112023420f8861223508660578b9116c237fc271913d262a3d1425340af972214bc96780af259e09846b985ab23f6573c84c815ba556147a057c2191e8900be07280af02b60f040178427181a01e4ab791ff256e10441da4427805e0f0407280af02b6109c20884f31c8b01e4ab791ff076b270c4ee89f5076a296a279c0e5015e056c1e0846f09e6349caa98603114e34761b38c8f0c8530be10181d903ba5ab2279c60325e642ac87991b10df2190a237c60323f2172c3308744884f30bc69385a90c0613ccb57863d028b0314213402f87820394057815b005e303403c82871a7e39144fa975506ea01e40a291570276229c0a784a31a3a06d47a48f3b1d7211bc6798ae326922d720a2c1451d4a12844534ea5878a0f1c8058a0a9c8b35140a2915729ee0f426a2c4a1095a12ac27a96e29a7f050485590f316ff08143ae402f815e03940ad83c116fe00bc4fa41538df24512017c0e5015e056c1e08b7f256e2b4414394db2c3a080c69f802f0282229c0a78d1d036a3c547868d450412054c4ee4d3f8eba450484483672b4a229a568c6030a5e5ac494884bb07422b4268ecaf31a3a4d245b74b7f80f2180c29796b125220e8495b84bb15a3022c2138e508977436cb0e822087830394057815b07820f362d2826109764adca8283cd17d22f045518bed17922c845f9843104d61a1c35e98e2879b1044a82802716fe0f3225dc4bb256e2b8435187e50b4a2b44ba896232fd6271a568c26115a22dfe35e8d5304b2276a25dca1d0976524495b8411286a2dfc35e8e5f0fb6298c39a877b1c8a315673989c28977169457086a309761f92602c203116912ee3378a1d04c24adca1f8e5f300212ec6a98259138d0f0607280af02b617f403c94dd23fe0f043ec8a312a0a1bb6339875b0f62101c03c8aa317da2fccaab8bf0880f01e48ff94dd079b5be48a581b51a7e5a221e0d2b70b5601e4a4891ff29ba098451883c10ce6386c8a596f8801b456c0068ce12ca22e246908673180900368ad825914b606d4006830f18e6101c3a8867330022d120adc48d0242141c27192b702b6255c03c9353083610741e692e518aa39ac1a78a170b5240e475290491da20f8c0c586ec98ab107498a84e3050e156c2af863529ca31529a9c4e30a2d056e95b815b0f76086403b858f80f228c4260807914c60cd48ff94dd0b1d4616399987082b7138c6ff87bb0b560a1c38b855b089a19840ad45fd850e639a057c5fd015e461493cd25300f2123c2d4972f2a663acc5518bed17920d8cc2652538b52343630196af0c7a58b48a080c523d63432904cb6107c3180c7b086612d5a172cb7091b107e60f8427e801d013608828c2c5fd015e3d365b08dbf8c0634442d494589a2316a410b4af995e61d7c68e40af815e03942fe8af916c301e47f54af98c06413429797b52d624a4484c8e510c8643cc11091412482006408f814491fb23f45c240af8bfa02bc7f548fd9a221d7c69840af80f2180c29780af083a394432190f3252d02be30192912d6214bcb7091b12dde02ba2fec8fd15f24e9401385fd295a23a44fa802716c12ea64fa94ad004e) (ReplayFast.packedGroup 6 0x491cbff91c505be0664b6384ab07861b9c20889f5146229cc26096888dcf199c89e855e86771a2403c8a7300f228c433994ff29ba47fc4fa89c3071e27720a1c00d02864e5439d81a105f6027cc0586090d260cec07c91cf08c50cee0a1800d0d264e5439d81a105f608fc04f808b30165d848308609059a473c03288b7187e5fb40ea910d2ae6007a0a1c33b0dce050c31591c28daf224c296933d183d050e19d86d70dce53743818a630ce2050a381d4dd238609848ff87d913ea29cc12c94ad0c3b109463095b4867700343498e8d0dce1c0c3de80f9067647a42318469238a199cc2381bd0c3a16b4989461d8c3a1df23ded4ab2dca09841668c630b5a230c7e987bb84b227d2381c00d0d263a342968703272654ecc05859906e2603c1418d2e8e07003474686e70c3a1c0c07c833b08d247a4c2381bd0efb21f405047038dce1b5c0068693295609841668a7329ba47fcb9289f504b224ba376c5ad11791b9e36b807887e70fccc1c46d7801a1a4c36987451dc11b4e00686110d2622f42b285ac8d133aa427786112a760bec12297308acb4a4486285648c2f2d4c5b98b4116f631245ad460d8c1a2a345648aef02aa51f2306d549168a32645d8875f190517feb3c8bf119ba327c68f8d37134a35fa237c0790f79109e7a791850f490fc69d2948d16ce2d745bb8b6f16ae2e2426385db231620940b397c4879b32ec5e0417f82fe2dba10bc1b50e7905fe5ef8af91a0102be0578ae30d0a2c02057c6870d1233ca006c0af001a19ac0bf83cd084e0fc4baa966f28f6085a213c00d269e0fc65b083cd801a199405786e70b4a098433596b704f60a047334217882239120bfc21702fe01e4a4891ff015e298c9c2807682ff085c057800d0cd61994b5b86e702fe0f3421385a504c21994c258e66879b09fc1e6417f842e003437380af143a05fca488ba911d1085e006934f16c200349a78feb042e02bc00686e7269e0fc210bc217015e003437385a504c209cc9a786652e0e19acb5b866908de0a14733446f88ce185c17f8fca842f02bc00686e7143a16949a7827f059a2bfc5a58fea815f00340578281042d0a5695789aa842f09d413986690cca19ac2ad855f06960d0c820901d219616ac038808f26aa12b42ff40af801a0a0410b800d04ea19a43358295015e157c5b09753086f0c64a2140af886e01e4057443780f219a42af887d26790a5637398e6842f085c140800c842f003410b934f16c1085e334969b2f69054e2d58560827b5d2c99e97b4805f1af435c8e3516a5003609e8153052a00342088217005e3034722402f852a003401780e7086e04f40a9821708de63d4208814288df01e4606807908de0c7ca1f8c2f0c062b842c78ac72982357c6a48d590ace38d45a8458f94521a8c3f2877925ba28e4a378a10801b0a540a9813d086e00bc006821900f20e54baa837509ef40341daca6914820d8c505439580f2536c03c91ff146219cc1da4219981a2b42006c0e7043200341ca840793ea0f6ea828a310ce6101a1cac52f0729003607382192a0a456c0068bdf17922c845e0867311ce3bfa006c0e7043200321d2c203226e0cfa10cc0790a5e08641cac39d2f9a4fb47a8421995c250fc10c83951cda1af471a8b12872b098473686bd072a276a10ccae104320e6e35187e30e660f6a14ac13d005e03e48e1802f086e04f40a98c2d07360a5403c8c0d29410a5607c81c12d8a224c07d80f320de0a3460f98e90abe477c1a296f7288630bc69386d7052a24021cdc0f9073616948e18261185a01e41ce8a1d074a2eac6ae960287c3399c0ec96c31da50e966ae96031fa60964644439b81f23e7c4498cc103d6639a0a9c13d042e0e6c0a9839b042e04f421b802f074a0f845b0441f80f22c1c47e8bf087c314bc301846f209a5ed4b5683c31ca2190c110914121e64904648980c874b04f490482168737085c09e802f01f20e6c14698e924f10e6e07383e109e9085e21b8e48827b00bc09e8ea315ee3b6209ec13d005e0e9407c839b01ce123c2d48217083a5164c7e85170c061b4caa84217842e01e43be43f1943a2d2a09ec02f074a03e41cd848f0b1e00bc1cd83a501f204f424785a501ea40c420f91570ff20fc220fc02f074a03d407c839b027a2dc41ba9031091e16941e9841f214e3fb209ec0d52e2e28741a78b4b02790e96017828d074913ce6e088350b52477c9dd43a5873600bc1d285a909e64ee4a2c98fd2c5a481c30191c089e700bc073826109ea00bc8ef839b0b5210dc2798f6703b25b0c2e643a5873600bc07383a51a2213d21d2c02f086e0e6c13085a509e6039c27a85a5091e477c1d2831f104e426480344f38cce1984b5b8e66874b123c2d285d10b96186498d822123ae401a1cdc437005e0e9407a80f901de13cc1468b43073613dc20e93550a2e41bc1c98d33240e1b4c32144f7873601e401783a5051a10dc5a180f929ba13dca00439b805e13cc1d2828d01de03d4ba59265073644dc2d58fa9083a180c10f8b370c8513ce01783a501de03e407a84f316c24c5414691f31e7255021edc9f313b6299c73989c0874b00bc1d2828d31d2603430693f307b63622306c52f2f6a49947a883c30b56147cc8c939d0c0648a477143a5805e039c279860d074a13d2306c0e70f7613d603c96ec89e700bc29784f312ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ba418f85530aaa07b48b497f31fda061475086190c1e1ba412f80b7018a0f4c2ff46e9838219143fc8b7c863f13e400682710d2e19b423181c10a5e4ba43748561063e183cbf986ef237e0194b6990d907a6022405e8643000e5ba489488a68ddf1d74905825f016e402c1e981851d4217fe9ad960314150c7e130875d237e5b4c1e9943f0f0a4c5cb0185ff14e60cec18f8a690bca265a374d1a1001a09c434b866d0aa24eba349c26103825b943ae91bf114d13e600682710d2e19b429992e909f218ceaed8631ac221b7227cc00d0f661a5cb728c5104e213e42a9855522d25fcc7f686190c1e5e0442880a10846385c8a294788c330984b0444f9801a314494e98af09da13e430786190ac211c445a861da08e48a473a851e8c3318643ae90a52da6147a30cd20b1725168ec028c8f0a3d13e6006929d04c216ac2b088b508e300d485b96d4881f419cb0144078d0a0d8c23843f384c222d21edc3db001a1a5cb8c43db9ce2003434b827107b6199c1f981d321b6439404d91d287e700341ed8e71080e0fcc207826108761694248cfef1f5608247bd443b9d52127cc1c440f8c1e30346938603224207821f9c00d07b6199c738869707e6103c686860328b23d82207ce71001a0f6c33386972e0e0fcc7a9800921b20e3a203c00d07b6199c73886970ab6101c76c843f043216ac30887bd27e9101e333855b001a1a5c1389707003234cc94d8f6106ca60e42d5440190e21a221f9c00d0d2e16a430882b087b71a5cb7596f10c3223da1d8c5ab06f301dc7f692191cc10db6a8284112ade0db41bc439b94de27d453986b92d110e3e1308dd686f3346cab78be914f634a21b6d42111322fc43a882e0867b29bc52093e714610cee37e89f4865f1694189431f8ce631cc6a8431581de03d400f42e5863e0b92189c07706ea0c348dd8188861b384c03b42e586f2173a171cbb12afe2f02170c30b036a296a156c1d52455000618980011119099e2128c610f763fa20acd043198e346c68f8ceb19160562122c03904cd08fe34986111d521b741f9972881cb28bc2ee8a0e801b003434a80e509e21b7c8e2819925a9039611f80e5001a0ec4122955d00f252b4170939526d61314bb185a3091e28c4ab78abe848b039400686951e06469415682451dc108fe0069897001a0394170939509f21cec16682fb3016022c11f80651c0d0b865b082ad81ca003434a8f03234a180c11f82452d620a162d496ae82ff01e44ee41518cfa09ac9a640e5801a05fc072815106da01e48ff8ce92ca22fcc695867128764d1c690415181ca00340a88b0917122fcc9a382ac82a300340bf81510a5a1a5403c86110f865ac418a859882a303940bf800d050a2fcc03c815106d90a16072817f001a0a141b6807923fe33a469b96511712328469586710a4a50ec690907f1f1a36042f18ce118863452156cd21042e053c0aa88fb1a290a16072800d02fe054403c8a7282a314b434a86110f864a44170859881cb0e6c4fa80e5075e0e6c142800d02fe0db467491ff0efa101c15684112a0a0cec3ad86c70ea21f343918259071e10ec4488afb15b206d418698d328424b2431882e305ca0cf419781e70802103c377815124bd0ab6bb182cd038216b46ad8f2b035e5c3a072c00d02fe0a141b6839b01ca2fc45f48bb10986634c1998ba081cb00340bf839b050a0ab41b6989707b619c4072971287b747fca2a825929221d6c3e68c610c650db629a86110f86569a156d45520fe3e346c085e30c2250f4208955d05590a161cd89f507360db40bf800d04b2187424883db0a5a4a6c40b82852929124600692011f1a360416f94ff29ba124230ec25907360db4374825904c25244b3c91ff0c391ba6b3c800d24023e3416f943d092347fc84a83c18ce628c21b6c17f0a5a003434a86110f865ac4948836d0b310e6e0bf800d0d2a01e429a86110f861664ad396b125220db61708315862a09146fa82fa862b0db43088c970a6a1a549308475283242f40f6973a85c30db4308849082ff05fc03c8a7302fe01e44fa800d02fe471c03c826104b20f6cbb19897059a52b41e0417f85c2003418a82e113ea1df4170800d07365244374989702fe0f349d281b50ce65be2374c77d05c20034c4b8825175205fa1cdd15b062b60747f542e185c2270433e839a85c30034c4b877d04c20034b3282e110c25234ba69763104a0b342d4982c85c31df4b32800d08d6176c45d82e1137226f44d681b50cf24b82170c66f0cfa41d43f287e30fde1de43c587330eb20b844e389e913d627944f7884b04d60554c7084331c9e07dc92887d701da03a418a86e885c30964187830905c206d44e948bbaec6209445d48618cde1f6c3f390751cda19e44de48258a5e5d2cb4f956a8efb4d1c00646d38b56573a21dcaf317be331c339838e880f2dbcc558b8916ee2c840da987286770e3c583417b898612dc6414143aa9221e4527817b13b900360a1800d0d260cec39d87452ec23b848308079080e28c4a82807914c655bc8ff8abf091d101e39d93950d261d1477080792ec2418426284e30b46123c518833508750cee0a1800d06761df436984068f7b3d6c2d6477d8d2601e430887c30ef91c0e30886930e051df603c87038a6a0ac2344d6652c050cee0a1800d0d261a2403c91ff29ba0cec6ff84e325ea) (q (ReplayFast.packedGroup 6 0x9c4aa581850f665b9423488c1069216a403b90d905c3209c1e48515114d05660c281590cce003434b827105c20b8c9ca860902be1e7430b81c1077e13e4a2988a6877f18249ca83bf27e1185e0c2800d0f661ba430b479d801a0564171873b05f24e5430781850d2e10fc3e6815905c60b8423495770c2f18240c284f92055101e8b4886085c70b8c00681c105c20f6c0c281592e5a1a5c02a844d0896101c453815f02ba0be436f4407a6ee455c43042e387b60564b96800d080e050c170c15905c21824830859b0e810b8617181c102b20614130847128a60b8489e8071114d11c60c286672002157c8d0875d0af213e2203c185087e0b861ed82e102b10b8e00687b302b23bdc1ed82e1ae5a07563c2955d10e2580c539891b143e27d4505833b1e25056600681d5080e11c40c2866707b61eecb56842f287e511430b91ff02b20b845f48bf11f4e0b8a170c411287e1d6c3a8879d05c20b7ca8b812a8c2f580c35e86b90c2d11c62349377030a10fc221816303aa0d92207c1e3184d101e0ea800d030a199c34b8271080e307ca1f8471118644f4450840f1079230e238800d0c1e07540c2866704e21a5c2038c1f089611340e0961d2882157c100803526ee1d748a088bb82ba229a238c1d5030a199c00682710d2e101c60f943f118644f441e90672e9624e2203c1850cce003434b827108e222ec307840711cf4cb446cc28712bd22ee1ed818511b211c40ea878504c20704634899319ae1bf4377c1af1e3911c60ea81852fce02040c284430803058c1b2c1c1114d07560c28667001a1a5c13887b308e25e04aa58365080207542d480770dde5b4c70946ef869e16a430ec18900ed10061b2800d0d2e06143338c511c861ecc138840703d6100400682710d2e061433387b306ca0a1c203cd3321ba157a1b2c36508d2003462898af0d2e09c4238860f030a199c721861d0e461b6416191d704010d960068697030a199c6288e4311760614bf3847121b2003462898af098a168c34b82712f02552c30783db06ca1eccb72861d0dde282c5378a69143e293c2038a408ddf21c4aae88e70eba4e6421186ee91cf28149ad986e8ddf3f9475a8e47041e35ec0b68d8c8dd330fc605447188e2239c00687b30dd10d963d9866706ca1742238c00d0d2e06143338c511c860f6c1388443315e44842e8928b0dde003462898af0d2e06143338e4304e20f6c89085d125161b6423488e7253a13e41c7c471071d239e460818491b30d948f148c3823a0612460c00d0d2e199c6288e430b5622ec2ad46efa2621bba45ec7852aba5b2443e48bb83d60a1c200c66704e2257cc59820080ab1004a488a63123619c402a4401a97e1002446d1bf3141222eaae94452d911f0e4608357ac0621f20ead1ab001d0616006818503aa09c4a59835703de010414387c286af003413881d529661a5c1ab8463030a224444681c10922183c9ca873b0c120be43e6986d2cde02846b58bfb0c86128c445449184c216b4248488d801a09c40ea94b311224a7497586970cda14d41ab87b3016a098444688b5237e11c4a064891801a09c418f84f8911b00343d982710d2e19b40ea853506ae02d40c285ac83ab0d5c0c2800d04e21a5c336888d03aa224244cd3c12a09224661f81ef0a7e00cc01c8041112220941974891ab2a0ec2446c185001a1df43de860f111a16a49068490911b003434b818506ae1df43fa87bd104a183c0e0875d2282097c874888b816e229a412cc0d24a51fd600687b318a262bc3de860f016a187414247bd8b4a0984248477d801a1a5c892871fabb613e21abc00d06ae1c7c9ca81850efa118c3fa943f038209c4a5986970cda14d4bf681ef288a5e6c01987bc8e3f061400682710d2e19b41ab85350efa118c97581e50a425fb4412871e90c301dc2d68dbc904b1db4ba9815d013a0e9a3e1c271296607bc01997ed2e461f0c9818fc6902f330c03b47f5801a06141ab877d04e24bac2318f9518a25fb408c94b303de00cc3e1c2710d2e19b414382bf312a15cc42e477d801a09c41ab92eb0d2e19b429a8185253a118ca22877d038250fc3e1860f272a1ceca2182f90fea1f34ba9800721b21ef646887bc8f9b17fc27e825f0126420a3e1d43f082214d4a2293171cbe1f943de86a900ab27d40d780548f7b4c5c48d958112191df60068463253a09c434b866d06ae14d40c28c51249a62bc30e81430e7618241508ee300ca1d720a1c7b302851bbe143961886af003413886970cda061423186ef06ae1ef429f800b0ef91ef6377800d0d2e09c4336818508c60d5c004877da1b216a41864357a19e0d5c004853e8ddf00340c2877d08c61eec0e082710d2e19b41ed853d0a761bbc30191f91a4e347425188a68f7750fc2d28261143a35947f796030dfa50d23bec185001a09c434b866d0f66118c3be81d5187e07bc7ca853f006633b41d8477d88c6003462887b3030a09c434b866d253a62bc374860f1ec2187487381190e465bd444547238b5218fa38fd55d11b249bc2089603283e35ba377cced0dd1050ea2296691ade51fcb93891b028628c2374d26f08222874b34871f274a35bcb498e050eb60cec3a888b08c3301048d445ff811253ba27cc00d253a0a8447b431f8b12576a0c2c00d04e21a5c33692e90a66649427c800d04e21a5c33684630a5e) (ReplayFast.packedGroup 6 0x603c566414381c60034138869700aa050c97380f30c1e0a541008015003a449422f8ded05c20d5c16f818486af09c41448fc685c3183c34b8c512f02477cc578ec1102d0a5600682710d2e038c07982892c310616aae94451116298c52d8671287627d20acc40f0cd9050e07d80f3169a3d8202ac0e3051a003434b80e300aa0b840a1830d04e206140738295038209840ac8cc52ea20964377963482b352fc0ac4295801a1ecc071800d028609c434b805505c2061418694bf052a370485d85892a760cf616f8152830b370429a983527a9054e20887a329fe0e6a0a1c15305c2015407180e71ce25cb43c28185001a09c417081531ce25cb4071805502850c362968ecf0abd054e00682e101c60154c0680e70d2e09c40a9972d0f0a06140a1cdc1105242ec974814282a70884872815285c3038c146800d01c60154c069925052b098407191df0eb908fe72b8c2882a7054c16142258a5e3b3cbda4185a87e056649c833c82a7026c72b405581c603ec006869704e2054c0ac818500aa08fc333822505162ca2112c00d0d2e09c407181851806054c02a92ff052a089411f845f0cce619cb388ab6852b05643768184847f0034138846129663eea02ac00d04e2038c0c28c0302b2054c34b82950cce10fc11f822500aa07ecc33828b12bd015602a8ab6844b422c112913923fa026c65e4295830a05640a9800d01c603ec079869704e219b495a853500a906160ac800d04c2038c07d86970b4a06148ea8461234207567f78b031bc90616220845f23be0ec20acc00d02a6070407180f30d2e09c40c28159180614b40ea828b18b6257c047802d02325bdc40d41d581c603cc0068271030a0564974845f1f090616b8898e9115a50c20acc0e301f603cc006869704e205645a692e682b3038c079800d0d2e09c40ac866d088206141458c5b105e257a0c2c0e3001a09c434b81590cda56242af415982a6038c07d80f30a5e41bcaae878509620d5a0a9c00d01c603ec079869704e21ecc62898af023213b48ef815302b2603c03b85ad1fda209cac4861f0a2a0a24765881a82b3003413880e302a6300c3d980fb01e64ba4ac4829502b21beca06415981c60034079827102a6300c3d992e92b120a540ea415381c6477c0068c5101e604643d981530b4a0564ac4844106f105660ac800c82a7054c460971082a7038c006869718a209c407981190f6603ec0c286672b12110414a928b02a60a2c898895e852b5d2c62d97b4830b003434b82710cda14bc45e906e80ab224c02a41598d2e09c4144978482575084b9340e382b2061433383db001a1a5c13880e30c1e5ab4b45812b272a1cec30483bf2e420be40fd84f90f9a2b7460f975511ba166c0f7947500720f42095c15901c6003434b8271052a101c09597f300ee46840328421031104ae00681850cce038c0ac829505c211c494e812b080e0f6cb56968b038210bc46883f1061911c630786670d2e09c44734407852a16a21f8c32b06db0b8c48d42e1852a00340c2866707b6038cb5681592d16070434b843f2dca16a4a3c4295801a061433380e30c1e1a5c13888e7052904ae34b8e43033e0a8c0954295830a199c1ed80e32d5a0564006968b052a0704307842f0d2e09c494e855b0abe0cac1a591a105c20a9c15088d1025613141719505133a258c4ba88ed12fd0b8e35487e50ef2242c260845485c3199c0f1875d208e097c31b91a30bfe1b6a071c159030a003434b827105c2038c1f89755089a1244171836500e212840ae82f90586014c20342e389220794170800d0d2e0f6c0c2815905c6199cb9580e308e252fc0e0827122ae00e403d91a90112390c46882c312220b7c25e893906d91246170800d0d2e061417180e303824a7424884f9054215e436f815f28f10fc60068697030a056417180e308e21ba4170800d0d2e0f6c0c2815905c6199cb9580e308e25234a5f929d092213e4150857912725b94aec83f088e30984333844108d20d248d085ad299e3fbc6f291a91605038e0c2815905c60b8413084710e2e0b8c17083db030a199c0ac972b052a0034130847103da45a40e0869704e25234aae861701c6037c4688911114e01ec3fc808d0bfe603ca7e91690aae402c993879c8c2f0f6c0c2866702b20b8cb95955d052a0b84a46800d04c211c40f681eb22d2070434b8271001e058c623861700f61fe4044900b1c864c9c468879dac06258a30bc2e106c90b8e17081c104c205640c2866707b60b8c30b85a51aca3d2c7f7898b0f3a5f34a5f898f0a4a1eec0f2889928411eee0068271253a1ef415382a125151e769c4948d2c060cea30bc2e102b206143338f470c2e1c5e9a2913c8c2f061433381591e8e07b417082e3001a1a5c30b871701c60d9403d808b011a17fca0d47178e3e16ac38b4617830a199c7a381eb001a1a5c13891d911b10b8e00682e1038205640c2869704e210fc221846902c60d1c8d085a92fe601dc45383c9104d0b860ac81850cce0f6c00687b318a262bc27682e32e564934b908617030a056400687b318a262bc27683db0cce0b8cb95924d2e421e7434b96e504e211a48d080770b5a603c170479d852a185e30b871f8026005c2274617a036446c761851e85c700343d9818505c623043748185001a1ecc2e981590e3e1fd2171c00d0d2e31440ac98af09da))) (q (ReplayFast.packedGroup 6 0x3402e808300aa09c497484450892058c05a80c5207902d627c85792001017602e8055001a020c05a8697272a1824112852d0cce4754020807722d2183c1388287052a02cc703920b201502d602a808300ba02d40069897030e054ca5f869704e20a1c19e82ba830f0154041805d016a003434b827103da14b491280d700e203160378085011e06fc45340b5801a1a5c138965f087a475407d80b480bb01740628083030e069c0068055272a09c403b91df106a0a240598acc82575234a5f86890255069e0c380c50b5a069a0c3c00d0106015494e8187272a1cec3048295054608942b88ffe844b57f423a9412830f003434b805504e2625cb7280831d0a01740628cb702a6227c0c381c1001a1a5c1388bfb29da229a0c3d55d27125234b018f3e82a714d430895a6823b52fc0a9405d801a01540418271272214e4a79823f01f62adc042904700ba0a2445b40c5810650bc130852d0abe021e8d0875c8107015400686970106021c06281e503a24cb489895db0122026c3079201249e13c40b0835304e23abc80f8113233262fa062c00d010e020c99a80550d2e09c4062811d0622183cb4b9399040202140ee980d271e5ab427c929d2aa20a8490081871ad62fea08ec0c5010e020c02a811d01ce6034b0895db2402493c278948d271204acb328650823b03142d2800d0106015434b877d253a111415096e524020704a3c40c5801a021c041933500aa1a5c13880c50622183cb4b9399040202140ee980d224a58746f6938f2d5a4a742178d6b0656468415387d31d8623441b640c5801a021c0418697018a603431940c5823a1df2043c08300aa003434b8271272210f40ee831f0c61020e041828d01060894043800d00aa0a4cb4b860f06221a5c13880c5312e227c1388289057e044c07e8005007e35ac1e541858aa23b3a062c22501060a4c043838d287e00346e080552d2e183c18880e70d2e09c4c4b82892aba0afc089881d01fa001401f80a106e6381c062900b26b619440c24225844a020c14491df05e716a47b34225801a015404398972aba020c07d80f304e24e4414998e920de419c3e14087801a015414980830d2e09c43d7933f2fd2180cba382df20fe1b6c26282e1044a0a141288357010e097a170c271272214f455b429381060a3404185ab034f09848ef88b482570be44fa4083847e003402a869704e20a4c04181e5312e0b8461f838d034e0ab41cd82df05e635bca46812a87371a5cae496e70585069e00680552fda0c4430781a7267e180c6b5906a871b003465b805485c301540068311312e058404182e1010a06fc03788a685e75574a4682f317ca580a179c2f3076d0d5ea7482f985f2293a12fc905085a27aa041c055001a08fcc4b8083196e097c1ab8d6f291a55bcaae8077157e28c21abd48d0b5255740e08f4b05e72f6cb01425f847e0a4c0068055312e020c65b81870622183c99f86031ad65e220c3c055034e0d3c2d49045142e5114634408380aa00341498311312e058465b81c10106061c30197b525220f1c4534187801a0154c4b96970c1e1a5c138889f030e1f4c1e884212256097c3ae4187a2ae45fc3ae40cd83821aa43f7875900fa06bc487890b1222312c481407d9e2a01f47864083801a015411f8cb70106246c0e094671cf203ac518408380aa0034c4b8cb70622058494e8083054607046fc855f26ee229a041c00d00aa0a4c94e869704e20b0cb7395fd0a621b7c26286dd312e069caae83ab047e183c25d961d196e523418881610682020c426904a8107003402a929d0d2e09c416196e72bfa148436e85e30dbe32dc86a811300da0a440e086c9010a028c00f8021019a263c0c386790d461fac3da856b05e6020c05f86390eb90bce8198f6d0c6e38fa041c1810105061e5d78bbd17362f443b78bd8810719e435187eb0f6a15ac2b4804b03ea0bcc380808307b20f7c82a40cd9cf23c647a08eeb1e6a3c347888f3b039603340c38e0e86831aa4b0187ed2a1a1e84b3d42f993ba28c4b47891a8527003411f805505f207941499897196e0d4a149c2f9001a01541a08293268249ea1a0c00d00aa0be417080932e963b741a04353a712329ca468b188683003417c823f00aa523417093370d1221f2170c2711d5e0b8480f42f986820be42d28261314622d21a0c2f900aa0034c4b823f143a32dc1a993a506810d4ea468688868329c470642f9801a1a5c02a98971e8e14bcaf0869285c31a5cc5f811302c20be4161423fa5420152071d8170c7d02d6bf2957880ab038c146800d00aa183c071869704e202d46e0980d047e080439d942f05f24c0c15082211dc20a542b9857f0cda035c8ef80772176001476c802f1d9e35ac805402fa85e01dc2089395098a3704073954d288a402c1fe8fa1287e2ee4b7b802f100a244214ac6090e8223c211fc00d01c61a5c13891df0eba450411f418598722cd45d08c1b2d1e258a0a1cb45071a2d9a05ac00d00aa183c071869704e203cc07d814331d20a241a097231f8e39c417c9303016a06149ca92ff0f99061600682710d2e03ec1a082890c1e5e141008825087e117c00a87cd281a35ac9089157102d02d600682710d2e0d049aa801f03ba307cb5680b48287038c07d80f3001a015434b827102861cec601942f052a07ec1508ab72196021402e835300ee) (q (ReplayFast.packedGroup 6 0x2d4016903d2ff25afa06ad07f09d22e6205ac52d19ce07ec13894f32ec61a5c87b94c30ab60c542bc855f20fe4d1490d400f801e003401782c50d2e055c05a802d025646a407a80410292217498197870db902d60ab800d005e015413082c504e2518405a81332b9d02d600781a3187e0034138802f058a350434b8ab502ba01540ab80b504c217cc06a95cf2a4257ca0d1c00d04e200bc1628d410d2e2ad40ae805502ae0aec00780b525d214b489e859100ea1b6425541578b5a04ae0068697005e015400780b5023a17cc162827125d207ac0f6842f227a113490a8085266e226c9a297f9214e50fc0a680e702ad047607c984b0dae4aca05ac00f051a02d2062c795305a32e205ac1a3001e04740168055001a00bc138812b0b12162c06286e9023a01540068271005e003c016812b0b121a5c16281a30b16031465580b4818b110c22080c529f646a2062cc5b03da1f6406241a3801e0474016800d00aa00bc2bc828d02570b1447b93030291047608e828d001d0476006802f058a1a5c55a800f00aa09c408e812b016a30fc22781a3000a47520d1c00d04e2015401782c50d2e2ad4095800f023a02d461f844f04c257ccae740b58a5a02d42ac412b823a003400780550d2e04ac00a800503de14b494985588257003401782c504e2003c17f8055023a1a5c55a94cf0cce14e48478466823b003c02a800d04e204740958015000a1c7c97481ee825716b402a800d04e200bc16294610d2e0aec55a811d056a003c1308c5b03da02d4192921d27ea04ac26a83d10346099c53941a38f0a31a2095c6d922cd0476006802f058a09c40078697023a00540028085012607bc2ab87d9301e214485396a4823b0034017800f05fe1a5c92e85ac801f0154006802f058a43dca6180ef04c2003c08e81fb0256069c555412b801a00bc162827100aa530c87b80f901de04ac2d6415791a6618c736867b11950476006802f058a43dc13894610266381a007c00d04e200bc1628055298643dc07c80ef0256350434b815703f607f40d1811d0386165c18a800f064a4874194861b0142075e42e80bf0c39070e049871f09fa0c7c36d411d805e003487b80f9058a055c738827100aa530c077812b0ae615e4b9588f705be04720d1c00d005e0b141388055298643dc07c80ef025609842d681a3034f21dcc16884c834700bc02a800d21ee03e41628271298603bc09581570b5a3a340fe8d410d2e165c050800f00ee603c58a818882af0034138802f058a0154a6190f701f203bc09582610b5a399a095c69725d214b4699855f0876486c2f9990b268a619c7134055801a00bc162805519ce55a4095990282a7455c8b896be825716ac19f4055801a0154095913103a2648a095c15300aa0034138802f0d2e43dc07c81870f66055cbaa812b300e0ec48ab8f2482af00340178055030e1ecc162815321ee03e41388d4125321a5c0d1876d02ae19b20d1c153005e003487b869704e203e402a81870f660b1407794c3266a3b4cb748157885e039c50e943f14da055c4669317223a618c5154187a1ee03e434b818726061b74aed85d32249061e1628271232a5e142e9961082a701540068271005e0b146a0869702a644c40f5932d03da4654aed8091013e042c3718c5b20de63fc225866c82a70034017805521ee530c07780c71e8d04ae04881f90629031e0ee906f0122080202ac00d005e0b14130869704e20afc02a81330da501762d588b480ab003401790f700aa01742d28c3f018e010419740c786aa0c4a02ec00d005e0b1413890f70d2e350455a815d03d607b402e80c716da0354081d06f234d035603797f9114d031e00682710d2e00bc1628ab521ee07ac0f68d9500aa02d42d590f703da07ac081906f2ce203160498085214e551c42840b58aaa003a02ed74b16e90156017800d21ee1a5c1388055183e612c2aa92b280ab003401782c504c243dc02a85a500ba00ccae7405d80aa003401782c504e243dc34b82bb05ee350455a815d00ba020c05a86db0bfe01ec0e188a6816b003401782c504e2350434b82bb05ee43dc02a805d01062ad40ae8623011a35a403d88a6810707bc00a869708d255dc61184d529050176017800d21ee01540f781d70d2e1694162827105fe0aec17b90db1a822ad40ae85d110420b9403b846909aa0f0c41383e5114d0156006802f058a09c487b82ff0d2e2ad492e81eb03da1f6404280931b2a10a42d58851214e209a017c00d00aa020c02e80c7018a5584041800d00aa017405a8e711dc2031c062873b05424c0cac981c1062207f434b8271052a15cc2bf95fd27223b3c03b91df085e402c01796f7105635aa063c00d00aa020c02e80b50c121cec15081fd04e253cc27c802d052a15cc2cd8b83272201dca3a8acc816b0154c4b80b501aa0034130808300ba07f402a8e85071a07040958031006e054c00280c70345054e05a812b006e01540068271010653cc02e8e712e5a00fca06838d084904ae00680550106017405a812b0d2e035c07e85852cd504ae006826100ba02d404181fb00aa09c4a7993911f1a2adc2b981c100e201bc426887704b238b2062c69704e214b4b2f80d71d9e07b42af40b580aa625c1c680c500ba02d48d480392fda1002062c05d001a08fc05a808303f6015444884f9088a184465b812a816b) (ReplayFast.packedGroup 6 0x3b9c9734033801e00cc02a412d8b5240ca019c02f051e00cc0968395001e0bf434f83a50a5e5ed419590cf2b0e510401a8f6d1f32082c6e6412d805e0a3c019800f025a592403c80af29b650f4ae38a77146219cc0ef95a2825b003c147869f1f6214bcbda866d065617f4b0e9423094a0312095c9c313ea29dc9c389dc818b0bf4ac388d4806718ac166402f82a600bc095803301ce003c34f82fd018a04b409f80f52c0e58c20a9c03301f200bc095815300f222220a9c00f01f203ec34f8ee70cda56242d491df117d04b627d82fd00f2536cae388371ac2236a095c02f0066003c34f812d018a13cc07a812b027f3b9c0ab40c58066039c007869f0b4a098423780c501ea3b9c33685d304060f8409f9608818b287413085a5001e591c1668499018a2b1a096c00f05fa00bc01981630d3e03e407d82cd025a05643368ee702a605fc2d48aea82b303e48ef800f2b122dac24785a92ab104b607c800f20b100be019800f0d3e00bc041c0fb20de30942af4033801e0154007869f006600ba02ac2fd0b52581c81940338066003c147869f28d65fcc0b1937705fa015402fce1d1c05015669f82cc80670a3c00780550066017c041812b80f2324c518947f0c1a107a041c00f05fa0b340b1869f010614ec172848f0b520d3cb0390231e02455c0a08df2810719b4b1285d080bf01540198083051e0b3423184690cce017c08f9847037a557c5b04083801e04ac10196c303ba173403c817b260d00ce02a800f0d3e00cc041802f805e2d82041c00f0d3e118c33397e70ab60564c088fa316c10156007869f03b2020c095812d00aa054c0abc66d089e174c44e942282a704b429e85c72c661c8a02ac28f059a118c234866700a904b6845963b0e45015602f811f308e06f402a860704761c8a095c00f143a04ac937930707ae2cea095c28f071e11a2041c00f0d3e020c017811dac3a089a041c28f059a00cc697846328d6199cbf3801f16c2017c10f805480bf06ec712819f308d015608f984721e606f417880a08067003c34f816f08de00be2978d32801f0034017800f0066015467381fb04e253cc9b595932d2e043c162976300be33fc8d4405f8c124dac87b94c302560c5202ac02f001a00cc0079697021e339c16297630c1e09c46a086972ad2594c99a93992f0a077487b84452d5a227c02a805f08422fea02fc00d005e0b1400780332ec6339cb4b95692ca6183c1388d412732043c34b978521ee005499a81dd2d5a111455d805501ce10bca22948d2aba017cc318a3080bf5234aae865080ab1114b0e842102a61f4a019c00f00aa1824017936b001a183c13882c51a821a5c02f8c3f010661b408e807728ea0dc4a5281ef000a03d401980a1029a030c8054083801e00bc02a9395001a183c13882c51a821a5c3e6800f00aa00bc9b5805f187e003430790db1dc209c41628d412fda1a5c041844f23aa00144ca40838c1e09c41628d410105017e00780550c1200bc9b5800d0d2e09c487b94c301f203bc02f986d0be6603ca528aab0257021482393b72c4d017e006802f058a1a5c138800f00aa0a5402f936b1a8243dc07c94c3272a183c3e6886f132a0b5443e405f8a6a458c2bf83be80ab04b4006869700aa09c4095802f001e017c162860f265a1ecc15d82df3096079420881a302ae061c9fb86c1235a19e4397412b801a00bc007805f00aa04b4bf6869704e20b14307812b050a0a3401990f30299068ea8291ff2ade1f743d58a6328424b7c698418793fe32fcb01415797ca0edc0da8a570bae294a096c00d0d2e09c4007805f30da552c02a860f005e0b146a08157273204b42d481d682af003401782c50d2e09c4007805f21ee61b4aa58055057e04cc0ab412b8c065ce469385cb093e19b202fc055001e0034017869704e204acbf68c3f030e017c22792530559017e017800f00aa04ac0c3800d0d2e09c4162860f1a8203e43e68469242201040f7801500be44acbcf94ba830f30fcbf6800d0c1e09c41628d410d2e21d47b082ad089e020e98e80f9000a020a095c055001a003c3078271005e0b146a0869721ee061c15f813302561f34908954b02af04b42d4885c825b003434b8271005e015487b80f9300d04ae07c800d0c1e09c41628d410d2e26542d49807002e0de202ac00d04e2003c02a8697005e0b14307932d156a0afc6a0828d02ba017c86080b5a2ae229a02fd32d029a43cc7034055801e0034017860f04e20b146a0869721ee039c07c80b500aa08040c38015224a58746f6833f30da08642178d6b06565ad4096805f2f3e190c2f1812b14d2290452d89f514160d8c9e1412d805e003487b80f90d2e003c3078201224a10bc07382c502ae4c0c09686dc82af00bc00690f701f2039c007860f058a052c8798643025b178c27b812b81aa116451589fb025a288a06aca3d11ca28b202ac00d21ee03bc07c94c3058a1a5c13882bf0266035410c990b00aa41bc0f191a681ab003434b82711a66015483740b5805e003416280b51686061a05ac00d005e0b141388d4121ee003c3078697057e04cc4ca8055a08e1d72007c02f00aa003c0068ce7021e07ec16280b501aa33fc0f740d5801a09c402a802f001e339c162810f01aa07eca7990f729860c5404297f9214e052a05ac00d04e20154017800f19ce043c06a82c525d2)))) (q (q (ReplayFast.packedGroup 6 0xbf475b816e81eb003cae382fd29b6456c2ad855f290e50bc89b80f5006a04ac7418d79041639f2095d4db138629a44fa89dd0256059c9a441418066003c17e82cd2b8e3fea09fc02f0cd24cf42af412d801e00cc53b4055a2ee1f943bc86c51452061c9b486591422116c19c8a388067003c017866900aa050433582690cca00cc096813f00f20bf413a827322ee49c43f287e30fde540c9be8ba5187a49bc3d387330eb2435c870959b062a0824396854f08a639f209fd3a307ae525c736412d80f2003c17e9607027e04b20a0c033005e19ac87f413f943a055c2ca4055805e015400783d704ea09cc33486650cd601e4bda9265065644dc09f942f0562178c35195870fca1f2c3bc93a3028203944638a42827f0cac09f832b00f2561c3e588030bc61314b5881590976026c0c2c15d095104fe1eb86a30fca1f8c39f87790e664e8c09f817f88ba231c5af8bcb17ae2b9209fc9e519b22d647398ada815f3e2c7af4055827a01e2019c02f04e619a403c800f0066015409f94230cca02bc0abd0c522c502be01982cd1775015603c8033005e015414182730cd2508c166866502ee4684862916304060bca02ac5c3006700bc13a811b04e619a4332866b001e0bf403c82cd2f6a499409e9487030a00d454f402f801e00bc00c803300aa50f475b82fd2b8e05bc057841131ea46ac3ed877b02ae571c17e848f03ae05fc770950714624e2c520417f942e0764b198f97041207820abc00f2b8e0bf409640af801e00bc0038055006650f475b82fd2b8e05bc00d942f2882199c29794432b46536c007943d14ee02bcae38157094e13141e087f082af3adc1e6867302ad05be130833b22b6353c0e14055806600bc0038019001e0bf403c81a7235601540bf8ee12dfe0884862848f011605bc85381a32a0640820bfca1d02fd01560d3800f00a9069e017807900664374bda41878d464da43f287a71472071c5084083859a0a3a019c02f01e65052017c00f005e00cc0418187034e03d42cb81c9039d07861a78a171fad072600795c705fa3adca1e942f03c2098419d915b1a9e4254ad141a7801e046c07e803f034e63d420882fd059a571c4718ff51d8e5b6419c8c66834f003ca178224830f020c01980e7005e158c00783d7030e03d403c85970b5e07840d382192a064df45d2926f0d461f2c40187e50fde13141f3873f0eb2095418481c904b25a1c39896448433061c03c800f01ce03d40f083d70b1e068a0d3d3a329a60f5c0d341e1af6a499489b95152a823ea482085750c2a07820c3c0fd006200fc0c341a78cde1a8c3f287790eb61af432b845716b1061e00782cd00f25ed409f96ff091e4314566413f859a0bf450e8261027e49c4a818c710f7e2e9209fc2fd07ae4e8c0c38d56810700cc017800f01f2046c041813f034e086453b89dd31ea3adc17e82cd2b8e3b1c6aa96d90986270c3b887de844b0bf416682610449086610c802f0066020c09f81a7087e03e416680791982053caba90cd23be123c8eb88850c7622da10cc02f0066020c09f81a701f6165c616843f00f233049ec957503c65a9cbea41a7834e0862112c33b2b8e3f220d3c0f9034d0866932855d068a30ea0d3d42f0afa477c1668261116d03160bd95912c8e031433887df0e66069c571940b15dd069e13582ed0e86261c14d40c5ac8e346457d8d0721c61924176815521f5020e017803302c6020c07c80e7001e5bb403c83d7059a5c5c0628ee1042a0f5cb2386a30fca1fbc39f8759034e39b4436934a834f0bf4b0394d315363bd471781690615031617e9647143a16b47368e551ff9020e017942f006603ec2cb80f90236039c00782fd059a020c13084f5258215d42be85cb2f6a24ec8ef925b19a900ce017800f006603140d381ce83af0d3c50b8f6a839f1044a1e8eb731ea1f6c3bd848f2c82287a0e1d09513e9069e1eb807902de05fc770821503464df45d286a30fca1cfc838968683470f5c0a0417f87ae05fca81943f27464df46388ba5100649dc12c9309098a49ca0bfc3d702fd061e57e8a8129ae561c9ff83390d6e1af45a3417f8d4649c441987e4829f180429a81038c7e5dcca248c20818b003c17e852d285e157c130832b2b0e531c062943d0676456c6a79095178254045e440c5801e50bca63866f07ae1a8c3f287ef0eb203143ad93a326fa31c44ac8ba4818b003ca17900107ae1a8c3f287790e7e14b42af832b2b0e1b140728103018a46cc2178454818b01e49bb832b2d62085416d814f018905be03c82fd2c0e28743008d1d069e15120acd6b12522088404f893a806700bc95b8032828339b493894968067003c17e964702c600cc0bd95c7028263d453189f50ce2055e3ef907b138629dc80a8f58828350bca35826106764ddc7148ef102da3a2a019c00f006621c403c83d72c8e118c3318141143a39b20a0d16321465bfa019c07902c60a3c166942f20023ec489b82610065040e4e585dd13b500ce3ae8141114d00be019800f0d3e00bc09f81032a9e055c00795c705fa0a2450b8ff482af003c1eb82fd0d3e553cb8b80e72c0e531c1448ff51c5e055c7368c6d26fa2e941dd83051395055e362858e82a731b49d18c71039e31ba081c00f0d3e00bc019813f02a65874081800b007e1b9c3ab4153801e1a7c019852f2a825ed209fc0fb183e) (q (ReplayFast.packedGroup 6 0x472c35092650b56468409e80cf04e208740e481731ca2070c782938f02c6033c94e81d722fe43cc45341d78eba190c15385e32b9612220e1c6a124ca16ac29791a10386468429792650d4216ac067813d043a07240f981731ca24a7400c85d303ad072693285ab0a5e46840e441cf8a5e4684067813d04e21a84007821d0432073c0f0938f2c8e228cb01421da4ca16ac297980d0385086635080cf039e1b14297832b027a003c35487e50ef20784afe842f08aa28ca0f0d2650b5614bc8d081f303c200640e141f3902a5f3431b93350eb9078693285ab0a5e05cc7288b71253a468422781d782c65bd43ae8f91228248a445341cf8d4249942d5852f234204f40e4d51503874764095875c818f14cc29882c521ee530c0778315018e55f20d6d297273a64649148cce834f145c94b86fb037a43bc1e74173878618d4948413d827a3e14067813d28d603ec0798fc10d42003c2af921702fd0176130805c827b033c7e0813d0d6e63a413886a1001e05cc34d852d285e1b5c0d393911c3e49c482c893e834f50bc130869b1f82468413892652442068e2b285790eb905ce0d3813d0346033c1a2832b1f8263a4138817324e221c421f83b90942510c9409753098a006440182df02de1a749c782c30aa23b920b7d27122ee1fac3b4816f0986070a0b7c2e702dd05ce09e81a3019e3f0419598e904e2419c07a8173272214ccb5192a082e74d6c8bb87e320f61fac3b48151119e620c26281a52da2543428d83fd070e01640b98916834f04f40d198e9068a387c938887118764ada0d1c0cf04e214bc9c8813d1f8263a48bb87eb0ed21a8493285ab065605440d381ad05ce1f2c2f181a282a3279c4f7890502a227820e1cbaf174e2e3c0a88942835b45dc3f1907b0fd61da43f2873f0656069c17388cf0f9613142f188112c965ac20d3c9cf13ae240c0a889c883474a440b086432c5a24ea0bfc2710cc241bc063808f2ebe4e7a09ec0cf1f8204f4c7486a1001e5924a71817f2c05061ea719602827b5ed48d0834d068a033c297974b027a50bc60c8261030b07ec3ae413d8d425ed493285ab234204f495b82891b863d94105820f1f263f4431b974482ff130c510415186c60e0a09ed7b524ca1a842d58161019e09c42979391001e04f41448b6b2fdd04f635097b524ca16ac29798e9068a054409e41618c6a4264948415182c6058400c809b04420b3a09ec6a1001e033c138852f272233d435198e92f6a3ec44ef88a70fca1cfc67a925b14a224ec0aa929123c6178c10a82dd0cb6290c506946514d5033e3508033005e01e4bda832b31d2003c067813d22ee26cc3f1907b0fca1de403c852f013205443e585e3102a26da0a8c09900f2540c22a842f254a388209ec6a1006600bcc7480792f6a0cac067800f00f214bc09e91770fc641ec3f287790e7e02640a887cb0bc6173440a82152dfa27420a8c09900f2540c17682e908aa2c5c21792a4827b45dc3f2873f00f2535c3e585e30b9a0854b7e89cc819f1a8400789c50d4200cc01798e900f25ed4195813d16e25cec29785af0cfa1a8c3f287eb0fc61de43da8733001e63a4519846b0982115422e842f0cb2197406780eb0cda1a647a3862902a20a640fb8a6a82a32a242e481f72aaa15b438c823906c217ec388413d80f214bc350800f07ae561c35187e50e7e1de43c5813d0f96200c2f185cd102a4a4410a838902a20b5cb7e865d2992115424e4151ab865d3c46b89ce827b1a840078a33098205fa019d74b00f100be01780330279050650e94450bbe272c4d896fd1eba08547708a18827f45dc3f186770d6e05447368a1d288a27544dd82ed027d04b64ef86bd025904f60078141027a45dcb0387e510061cfc262818526fa21c40d69686830b003cb0391770fc65d8c438816f0ee21a94bf1890082df130c4e54151a65e210c61e87711589050609e927108d6581c33b86b722ee1f2c40187e50fde0f9c39f875902823494b0985df2c2e04844e589b104a6095c0a888230fa1050650e807913aa26ec09fd1770fc61ccc3f2873f0f96200c1f386290cee16bc7ae826b2dfa0a640f98730827b534c09e94372a6254dc9d1867d0d461fbc3ac87e30e661f943d39763242e0cac2a789df2a5e0824b4e413d93be1af4a69812d9cda041633e89c481eb47b44ec403381ea00bc007803300f2581c3e588030bc61314b5897b52c3a12ec0ac90dd013611140c240f5805e11ac007803301ea04844ef89c500f216bc33e826b0d461f943f1873f0e66581c0a882d705b20a64082870b0fe6087207ac07924ca44dcbda852f1f620b3486e9691234222dc8a0963921e603160ae8b80806700bcbb1807924ca003c09e91372f6a0d341a282fd01060b348d080f3156e3ea410f80af116e247c8a090f3288d00be01980f5018a00bc096943d001e571cc7a8eb7082256448af85e30fe2131417e943d082263d40078eb70d8e1d1c134834f142e401413f8e9913ba0b640b681671c76601479640c581ea04b4019802f0cd6003c87f95c705fa63d475b82cd1aaa566406289c32c3e246a095d63331e503d60198141027e04b4ac8802f04ea09cc33486650cd603d400782fd2b8e50f409583c104e650bc10195911d6e1fdc8af877f02de287cb2095f882df19a42af827504e619943359487006a09ec057412bab8e) (ReplayFast.packedGroup 6 0x5004067813d00021a6c18680cf000250bc35487e50ef204f4022805d06960d0c8d0832b04c209c4974842f00da59fc226875d03f6007c038806f11d6229a036c93908aa542a02ec6a1001e1e1449c93a3174a31bc2398c70808b468419580cf000250bc13086a1001e14b434d813d04e24ba4217805d271e01141a5818523dd01760d19264808b1aa43f287792c8e59fcb01845501c90006350800f019e0004063855f0656156c2d582c521ee039c07794c3027a09c4022807d00da45dc3f2871d0ef2017494a938f2bfa16c416f948d085e1f2c22e85490bde28b202ed1770fde1d643f587690d420cac2d580e71eae017426292751eca035406483fd2f9e28d2064c6a10b56003c06491770fde1d64806901326be0352064d2412caa48fa02ed1770fca1de402e809722ee1fac3da8677177e622c5a98b49164a4e845a8407d819e000416290f7298603bc350800f018e157c2ad85ab008a039c0b98e5100da069c03e8ce7252a4cd416f83912d6101f6350855f0b5605cc195813d00fa0e740f99157079d01f68bb87e50ef21a84007948d09f611744c4901680db033c00086a1001e031c2af90f70656039c09e806d2bfa10bc22c8a3280db039c350800f19ea1a8c3f2877914660176260845c808b0cac067813d04e21a8400795152a824ff433a8f392c9201148bb86f301990116b2481c880031a84022855f0a62199cbda813d019e00042b0940100ba01f46fc90f1019203f401b91df0d42003c03681c122ee1fb43d082892d9a0f4c24183fd0c7613147038803160a3aec7c0850d13d5032603e86a1008a157c00780cf2f6a14c4000940100da37e402e91770fde1d642b0929d054e0354b36888d10ae1d7203ec0450abe033c03e828922f101f60228001111a033c02297b500ba45dc3f787590d42003c0009401035a03542af853106ea1fac3da86610cce086cb24807d2016036406440d58cee035206cc3c5271a1fe206aca0501aa17bc4e489e1313e280206acb31173a629c62040c9801e5ed4a0081ad038215842af866707a6010c31d817f0eba04440f888d1122e5eec48a407d819e1a8400797b5280204f40d681c1253a15842af85310cc209c4a06948d118a13ec03e9551075a4b1c054d62d0c8501f61e586350c761d7415082a71f86415c46885b9122d0176350804500025004bda855f0a62033c007805d00da0704b6797ef0d5237e43f782a713ee1d6403e406dab2a10744da95ed000e615a02ec6a1001e33d4350800f035a27dc44681ce80030114bda86a10abe19843338531001e5924067813d030e19dc8bb87e50fda1de43d080011bf243c4b0784a100ba039c036923d095e50fc42d84c526b654341a094a713c501b646f80a926b6546419880c880bb04f4bda81530d42157c333800f00ba01b4833906f0086430445340c99c9e284a02ec07f2bca3472000c045027a5ed4350855f0cc2199c10d818702a61584298800f2c920dd400091df0eae45dc3f587b50fca1de4b4a805d015100062af853106ea04f4bda815322ee1fb43d08667288601b4362935b2a3200040e0950d0f0e251c2898f3706f63cea000c5a30002008eb699566800304f4bda86a10abe199c067853102a6510c03683750ac245dc3f587b50fca1de433b800f0086008c02e817f01920002036d1770fc641ec33b927111be31bc636950f094d01769ad951920160cc431d875d03e21f14bdd8a18800301b43bc866f1f7a3dcc06690372076072c246804d00025d6c06a4045808a033c0e1805d03aa19dc09e91770fca1de40f183430696054407e80d921e10546067813d0386017433b81d5008a45dc3f2877903c60d2c1a186a1001e46841958271253a07840eb95cd02a21d740b79047003d078e350800f2c920cac86e8437019a1114ba940cd91be02a6a8c8099142617645254045819e070c02e81d5234204f41488f57008a0d2c066872901fa034c1d786a1001e0a240d681c10c523be46e18f65201a3b2479387fb041e02a43898a350eea0f641bf8412819b033c09e81c300ba0754022834b06861a848bb87ef0eb21fac3da8f57001e46841958271253a06b40e081d70ab603348da81510eba05bc0f191412c5e58b431d8637003e468c2818f791bc604441058e7b046e25020f1c1c10eba01f48a0962f2c5a18dc83e898f0a063de46f1820b2f7505460e082a9054e0544336416f8eba58ec0f140cd838205bc15580cd11a22ffc17141d78a66154477293ae82df0704699866d24fe054621788d105c503360e082a90556301c06640458d4245dc3f287790656003c86e9377086e0114ba9842f02a249c40b78c6d27a231ba0a8c6c508aa5462022d1770fde1d643f587690fca5924337969502c621c407a8151239a0114b0041d5a3421a8413085ab03a9054e350800f02a61e14938405d819e04f48d081c300ba1a84007964904e2075c34e90cf030e07840e096cf1e1a366c7a5820f0416154478e8f15271e4504b16863b233e1f4a0f0c34b189a1074af68551079e4e3c80741878d42003cb2493a3030d075e350800f23423d5c67a81c9035a0704b6781cf1e762fbc5d18363179506b620e81ac839f0704b678f0d1b36083c8c641c9a746538c736405d8d42003cb24805d29c21aa40f889390fca1fac3c19471279e1ed455785e50cf23aaa0e1c1cf0a5e))) (q (ReplayFast.packedGroup 6 0x1fb43d082e113890506350800d135a27a44f089eb13ee27bc0a084cb30ea279412f976303450b5e2a086a10b52011403c841d28b24ee4c7e80d1275a4504b9b882680a30b7403c8045073a150435096ff0b5263f400694f50d461f8c83d87eb0f6a0be41718a5d14d601e402280510d8a61640da85e305ae5a8217cc2dd00f201141ce86a12dfe00344fb89ef1eba271a028c39d00a20cac3cf937f0ff2002400394230cce5d4a16ec079008a0e742a086a12dfe16a4c7e800d29ea1a8c3f28779135a26f44d789c51372521416e81b513665a84a3b84c50f810bdeb238a8b151e2a0c2ed86770b790bce4fb89c72e160b9629a813e85c74fecad88f5885c326e44d689b7099659ea16ec079087e4a3c262960710050b5e262876085631afc36295ae855b178c3c0425d887e0e74c099753065600645888546843f49c42ed89c083c3205494785e32b9504fe8bb87e50e7e1f84b0a96fc80ab06d4c6040458d421504006802f03ca04fc022805527ee32345618bab0a12285202ac54100a9072612e96fc82830cd404c4045805e07948438079027e1a840078141143a4fdc0f08acb008a19f425b86a3190a1f943d381c883c300bc0f28141143a4fdc03c91770fca1e9c1568871039307942a7832b187e1a840e4843f309618ac95994a321a603442d69006828304fc01781e5210e01e4350800f00aa0504565930d274612dca318c85193651344094141805e07948bb92710fca1e9c2a7828d06560b5c959887080ab1a840078e0122ee1f9439f8140808b2b2c9d1930c805f1a84000804503c22eb40178c87036a003c64a9883167d00be000804503c22eb4350800f192a00bc8bb87ef0eb2015461e8fc112ca06bcb00884280ab000402281e10d42003c64a9271288a078400080450d42003c64a802f175a49c410f8c6b05ca015210fc1e100020114350800f192a00bc8bb87e50ef2087c63b92dd30a6039c87b8964843f00bc0f08001008a1a840078c950cee087415889650d4e31fa0f0c4c300020114350800f03c2087c9388cf10cf60b8473641e1805e1a84007821f008a00044f694d300ab19dc022800114722754c2881e11f8243dc0738054856b1f8c3f7907b0eb21b3c57a8308843f087c15a8001008a0b8c9979643291d0ad60228001187a0b8c10fc2dd008a000415a802f05e60b8c13893910a7617c410f42f3808a000461e82e38d42003c9388a64805f1a84000804510ca00ba15ac001056a0b8c172c2710d3a2cb215ac2e50d42003c15a80450002294c53281b531062752172c6a1001e011400082e3043a0ac45148a65148e4b5c48942b184e24e3c29a82b085c71a847da802e85c31adc5bc42db9eba2c6a15ac001008a27b2149c60320fd087694a82930492339a0d4c2492b7d0116350800f027e28840d4821d008a3f0409f927113c6272cc4181af0569087e17092a083531a84007813f0002534c2ed85d70351031e33787510ea6031c3ad421d843a50fc350800f05b649c410f42db8d42003c00094d322ee1fbc3ac821d027e584c4e598a72b09087609f8045043a0b6c16ec0012889087609f8045043a0b6e350800f05ae31d49d18b470d7a39b49ff8b2b293231ecaad896885af0ab4938421d8b5e04fc350800f0002534c2ed81a9ac2645dc3f787590fc641ec00086a11396287442a885305ce620c46791830f9606cc0d4825104a6178c1f387090f8e17e42b1872282d706bcc41413f898604fc350800f0bbe0b5c19592d12c8e580a09fc2ad0bbe49c410e82d6808b0b6c16e813f05ca19f435187e50fde1cfc3ac86a1001a0b8c174830b02d60112172c6a1001a2b2c9be934b22ee18ac3f78a7d297a249209fc6a1001e0b6c09f82e391921a84017413fa4e245dc3f2873f000204fa16ec2db152608dc5d9917705ba1f8c5d2909110d50b76b09927085b7130c2ef86a124e2003409642d9842a32a216bc66f0b6e193c3268ede85ab45dc3f586f10f6a148c02894d106f64452167d52925650ad62618908856348f49668ab8855b1304396429384e63eda10ec54104390a16ba583f8850709c49d3427f80364a22098c539026109de23590fc84e75a0400741df8d6e077a134c6b9189d099e35e874284ab1a6c934423f813e645a11bc6a1001d089668b87631715087e52e8a21071628ca10ec3390666575a10cc3390a9d07ce1168414827f050409f41e38012080a0f0cdf11225075e449843f25a252d492b406d897e0cc403640e581ca28820eac1132f09073e439979b0a31029e05383b2839717744f141c989c20e8494041c38bc65aa20b7d74b2f6a3c140b741adabd227c20d3c52f0ba21814b5841a393ce290c51b91af2cf501b6337806d0fca1a8c326951080db1de40364187a4b64ce20c2c09f224d05fe0fd82c282e710f41a290f102df0d341a28a3a82a75c7495b92d1063230ea0a8c63b0a3d04f64278ce2826309dcc3341118d3a544c95440e58bba29d206ccf651b86083c7e840d5950217241b18a88819f112434a95b7283103360dd81bd0c0d032631d9639166d031e326925880fb0e7440a98330c4a0fbcc7b406da63e1d6a022c9b114421f444e540018d42003c067827100021a6c296942f04c2011416290f70abe4ba4867805d062a5d7cc9381311f02213202ec1fb30ce5184ae4810d250d01163508001285e) (q (ReplayFast.packedGroup 6 0x87e97183771cd6495210bd297083a49d492d9227065a487c1e799190c86087c1ce8626832f021c0c48289075a065cb97821700ca108c6074197810e0a241d682cd0d56065a1d6c07705fa17240e08f350716241a0cbc023120e085c1028197244e234210bc907042e1464b6d88d0842f489c879875c83130a1c04381892342169c14483ad042d0ebe0038ed4875b169c6ce82cc87233dbc6e8820f1fbd085e863820307e5062604385a7059a1ab42d382cd26ae1994330821700ca098c86c808b017e00240c48f750721085e9ab8217075750141d9421785fa17248194087859a021c2d082872585021e1438261042e0e9404383aa842f0a1c10b439185fa0d7c5f0421787220eac144821704c246841d690c718090eb61d5839123423d5c14482cd042e09841d683af29ca0d7c355875d05fa07640cb8205244e581c4688fb9122d0eee101875c875f0bf41d7944a842f3d5c8d08347256e0bf423190590886070421284fb0236234448f8dcf042d0ee601f86ab0aa2035a1dbc08b23e90eae14383aa87630bf41d843b3a0be402c35597f287570a241c882cd2f6a158423485a105fa09841d596d31cd60eb41d8d021075f247c54494d715020d8c0758ea6875b0d7c17e882d0b923f847b8820f1ba50eae16685610b42098417e86ab2f6a09ec2af97f30cce5adc1d59607284d0eae1af82fd105a17247f08f7104123e721c8c391059a0a1c1d5421792b6085c0aa893487574d5c2d083a1871a1a2cbda838f00ca022c044862c87230e44166439b871a1d721cbc259147d0e569018c2287230e349ab8557234216841c7c2610eb90e36c2a96c31b5d0e2e0d881af172d085e491895d1282085c49a438783823c9caf58bb5035e430c83e41d5870e00f40f581d5203d0e1e138828f03d607b40ea9160870739ac1bb931b01510de6b16863b176d0c46be38424861b06d4b1f430584e21a44186830504e20c42103cdf70ece0dec1038ee9040e382473241d58cce14c434e8fbf03aa007a09fd8b3027d0bde34e82f686db0cc4a8041cb839627ca07bc0f7184e0d142304361a28258b428243578a5e5874a20855f00364ff20f0c27903c1087eac6821e86a74cc4367425b8d0251cc12d93a083af422c2e3932b1b3d05ce96881d702e50d06a9691fa867f1e1c406433d83a24762197c5351ce24efa0a0c69b02810ca6aca920727710c964fa8a5b14ee2904518939713b903ce07992ec80a30b9c265805102aa1e4a189c4bd0982289a186c271061a0c4614797ed2c3244c499682bd01360462182c30501e64b2c8929618861b6034182c3052c222584b0c4305857a0aecbec8e5685ff3c8c212425d8ce20cd412e42f9942e0d3cbf08425207d0bde13c966685e70284303942d18690b8e27d8837084a5f8482e42e1811a0e5c20b98f685af457496942d58bb62afa158c6b72285097e609946884bb114432a865726ba153211cce2b1a690896c698916843f454cc7b415782ae5bfa0f0c4493179068e8ab8dc483035d7c2b9932282e3026c04e86268283027c126937a827f0c04bee412d8a6a22ca082c0c103b503466fd96f680a305549a1404589420522006c6a1001a0344028810500890146350800d01a201443389647025a04fc33e86a30fca1fbc39f87590282176c12f875a82832e2c9a89362827f0344350800d2c8e04b402880790b5e19c45858895151e2bc42ed825902aa12dc36380c70f9e0c3c18492c91cda4fdc3a38239036606041ee865303ce61f2096c0510d420034552867d04490116350800d00a21a8c3f2873f0f4e011403c81410a6a5f3410a80d105620974ae284c1025903460688079028214d4028854102e204fca04948b24e105c606891770fde1d643f2805102e2068c10f872b2849034603c81410a6a1a8400680450a8220540f085e3087e11143e58a952b0e0cd4068425f9caa1caa112cbf517aa176c2de41418d4200340a0805129ea1a8c3f787590fca01e4022867113ee0ac44e2825f2c8e0894ad78ca316d1097e35187e50e7e59cc4ef421f8d42003402882e705ed068e3388a99154229e42ed876282e3014410f414180a2150406881a30d6e1a8400694f50d461fbc3ac87e320f61694022807905fa2dc4a19814105d2566c9fd953f24ee178c12f8f9b05ba16cc104930d1ede05c41458e9e82830504028821f0d8a509416a89bc8347050435b86a1001a0144a7a85412c4626b435187e320f601e47368e5505e50506022807900a21a84006807d0cce4a3c26288030d420034b03405180a218a403c8045028214d477088b3042a068c16b821500f214d42b186a1001a0b8408286a30fca1cfc4e2907113bd0b8603c85af22ee1f8c3f687ef20f61e843ac82e12b3604fc1748f5927f608b418583e7030617e405687c7108a211c38442d78d4200344fb91770fca1fb439f87a105c25bf44e341a38a6a180420e80c90c85050602886a1001a53d435187e50ef21fac3da87ed0f420b5c0a087e30e66068c1718a6b0d42003473989de85c7014416b81a30d420034a7a86a30fca1de43f587b50fda1e840a087ef0eb21f8c83d85410b5218a403c85af008a0ba47ac93fb2b3663041f381830bc608b412880ad07fe190412f82e310d217e43e388670e110b8e350800d05fa0b7681485671f35097e61b820283471a8400694f50d46) (ReplayFast.packedGroup 6 0x88ca759222868b2fdc0da8d22867f09d462d973a861f14d420441b9867e52da0a8c1b92c7e02c41874061a256018207dd11110fa129407d81510d3614b4a17855f2df6128a0a8c4a5222203ec007828928d60d340a882ae83f32e849d88b3482a30064299855b0b564ddc95b816302a22dac1b2415186560ff40b08a1f148229bc80a926281f74444138929d01f645bc2af855b23be0d1422f96a32a8241cc41c85ab201a574c06c838703f243cc0a844a5a2220a340f581ed10fa0aba251d2b703ae003c82c82e2893f003c69d449d8cf226fc2b544999b4e371a248c5e329a9120e2d0935688eb0ba4a6a447388ee5b8a238c8b5304e3fcc6f4820f1efd11beae38ffc88cf339c019887c882f19e420b445bab8e3c8222ccc0109f5115e2cf936c847708eca2440618c8a01842ad445387d61fa2228c5ab0b5218ec2ab88b6889f06d44b5443b83a20a9c6d491331ae602442be8573088e5b8c336405b873a0bb421d85e30ec2173c262821500b64604b7e444d8d0e0ba42f694d488771a0c17686cf100e1cfcb7e8d2d0fa110de62d800084173a046be820b1d0d090e1218990852b0a549e642c19f7e0b020e1c4cb0ffa070c817442da5b259d2214c6b7264910962ab834e8843120424484492371105e3438416883f24f44d4958f12a5105e33f8b0c882b19bc2cd816726b645ea125c57904964cb2209cf3b1b360dfc7a1440f891a13ea014ce231c6635b40148e30881b005c2c68446878f03e41e38462880f0764b5844018d1a536214cc6830532570402d43ff858e1d2c1e843e9ad561b421f2c3e907ca178c50589e107f31f2c1f8c2e713910fbe85394c300c90fa603b8a0c87cb01dc50685a920ca28142f78a0687c30a1c00043df801e0c441edc2c707a10f66176987087971a34a2d859f07950f461658086879b45f4acd43cb881a021c35743c78cc64ae21e2d10b13d905fe335866302fd0f0605d923e82cf1a8c8bb8166877731945d082e71669059e33c8c58820b38dc79381691df101d61dd80750c8a18f48c783f5275215642ad893b020a0f048a2828d050e3a5c77d81671e55041625181050a350f06879851a87770eec1dfd42b29ca53121ddc3e923f624ec297976b256e0a3493242fb85f65fa4345800e87670c9c2af912b2482190a193d1bb00c2190a17dc2fb06320c9c2ac85a1001d0bee1d3952507ea1b82091cc5718ca17bc62e41179ff6045c17d87491002048c7b682a704123e621acc69d1bc10bee09092311fb50a56090907d03622f6208bc12100ca43648ef8089000e045c091cecd02463a72121c1b1035e2f72103c207001e0a54121868b00ee0c44165808725424d1cc4b82fa862342c400742fba91a4f8c49b946d1222547c48c4207801e0a5412183b106b2625c10383112161081e34596e500ee04848df96d300ca468417d80bb1b5e15dc1034359801e048404390b0852b167c14a431184f6048400782430d160ec4043807725424d1c7429897038223441ac916b0032001c1d793d3247615c49fc831120150ec69ab800e83af0b1c94e415983ae05621d6c4750fd10eae33b8e6c872f342490c863c847f478c11f90da84d312d41344395a18a39ac7ab83ca855b1074156864286f3148c2b642fb8116022417d42258d1e1aca10bc577263507fe48282591231065e82f979d1fd9021e143808682370e5c4f34087859a021c34686ad04f6021c166828921ea1a340cb98110ae60cbc336811b042e54f40ff806521b2022c93e41ff838223440ff42179b5e602ca2b41ff85fa247c81a891d1232179c48b411b859a021c34681970ae619b4144832f0afe604487a859d0236008c0ff8469042e36bcc059392842f0cac95b82172b2e0894489421785fa581c4bd41ff83fe3b646d785d325f507fe21794bf05fa0de410b8395123e40841d791e7079200240ff809b244e05747014395ac920bf44bd926729ad085e17e821686f30bf428b972117f60d3c80582178b9225ec4834197859a021c14482170382065c8df806521b2022400388ba842f0b3404390f500460e3a0cbd0f5071d046eb6d98b6810f021c047809105f6004c08d800521b200541018085037e0a24468881e810f0a1c04340c19e6e3cec1be8d9a810f085c04391df234211a2043c0c10382085c043828908d24adc1e484630886058c45341898d164712043c0c10382085c0cb82cd0312021c1448469256e3d5c41386ab072a0d242318443184e046c1d591e50e8a234427d82fd06f10eae6c298110c850e562348f57104e0704b6b91d70236080c468839486f3247c6e740c1842e0b340c48087018210741bc91d704060a246ce83938c761d721bcc28908d103069ce851f011603045bf4217832e0a2410b91bf00ca098c86c91a1011202fc05d800702ba081a10bc289032e0b340c48087042e070413d838307260de41d7811b11a20eac1e183ad0d5a4d5c33197531d610eb616686ab0c76479c00483ba87570b3441386ab23ce00241018395872a1d741cdd1410c6e4be46d7439585fa247ca25437986f20b321c9c189059a021c0cb8289070609ec1a7837987560de41cd83b0842f0a240cb82cd0312021c10f827b072a4a5c20e927524b6489c90f81950766209c3218ec3042e1aac3018ed907250e5610f834f0b460ec48058fed1e123b641ca96e5114d))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc064863b1cee450420d84231e7a46740a1807506ce00d4143828931a215849208106828701d401483a931a2050a066c00f0a0903262d0874b289e413c8a0919a815f000401486a12c5a01e48a080af0aa6003c80f8504815f00a403c80c92282000431e80af233609fc75740c98b3614b488b98168137178c321863f0b36168477180750052131401a800f31a201fc064809b0342067c2758e6b023a29a409180c706c605240668c3105121d9a08ec149000103262f186430c7e1684007841b00521414064800100f2154c80f40c98bc6190c760863f0b42003c20d85051dc601d42cd8029006a29a4091817b023a0324124814902b2429c1f781e282b316840078d130b36056414492a12c3a334c1018673252a0a9c46889671352268c0ad895282b3003c5668ffb0aa2571c1388110829316841938044823b166c2d0909b008a06f2064c0290bc618fc32185a1001e166c7718a690246032407bc63f0b4201d43218ec1001e106c2828ee30b3601fcc68803501ee339c13f96d31d5e0a2408340f78c7e01d42d0800f00520bf4166824f2ec60a1c08e40c98bc63e4c2b38fcd0192454410487648193114456640c785e233da057c4ef0c1e3b0203ad297006b02bc03a8557019200d403a80af25560bcc01480458c76155c2a9859b001e0a1c140828d2c9211a40638acd1cd64864a9a8d7300f20bf47c995c702b100d6179800f015e01d417980450b36190c01a802901f607ac0f680f72c92031c03a8643015e4aac2ab82870502052444240c7818e282a0a4c2170a2211ec28b40458a2e0bcc007804500ea02bc955859b2c5a45042a98505243e0a1c140828d2ca60524239847f0cd901160dd80af2556411c90f913d050e0a3402284ac837701d405780290aae4aac122962d23ee450412882f328520e9c17d91c10036112c90f862b30ae0574b2484a9201613140fc80c78f92105203ac0750a2a4514823864480eb00a493a8517067a01d40dd915905be0bcc0d28def20ce21f442680c7061506ee03a8e1723d618fa0a1caeb2022050c5c24075815e0d941ab81bb24ea136403a828d24660f0671c8e9702da3bea1c3c38714d10ef603c846e86cb02bc70b91c906ae0bcc0df8191001e0a041469677243e18fc01a97df123e3ff21abc287015d0cf6c2d81a685e71684102c74b02721ad2057c0af306216843a586610d5e04e6b5c83d0815f0d5ca17800114d2003c05781bb034a00a409c8517283a0e1c10283f706790816a1383c1289504e605781bb285e00a420e8515040a60ec09c81bda432428417941398052107400094db015e14541ab942f14d2003c0de8139058a122417e870f19ee33ecace913a837b0004057887d00520694a17800f14d20e1c1ab81bd06ca429c91f803125790e1e0918c6517425dfc59a4365883606f40dd80a1001e2b347fd8b232e060924228863e86af0004007834c869719fca6a433dac1613fc179c3230abd0bc6293829318f233ecace85d90bde4e02149c67f0d0a33ea134cbf117a62fdc5d885270bde1e3a0fcc9fd03f23192102d42b29ca14c42af41a7877e3e220adc5ef0cfe1764134915f05ce2d9a057d21f015d04ae7ea8f69041e371a07dc0910126189a057c0af0c863b8c91381bf03260644066c41d00025b4ca1780cd059a03ecb0e82010eb903ee90280fa819b000406682712cba0ae4954855f040203eca8a40cd840a22da057d42f001e00d60148ccf02e206fa014d74b0a5e00a420e8e51006a069405793b905e23974321933b0b4242942f180cd02560d1c1a5834323960cb42ab83cf073a49d48db800114d20a0cadf815b01060a2485a8f77211a17247fd4083810657f423b834d12f5056e4d4867f083d04ae01a80290a5e157c064c4d92b2902be01a80290a5e107472890f2806b4a5c014c02903da14bc2af8029006a032472e800923b21d72014c029213e5acc853402982561684057815b13fa003c50589e1141a00a40cad851139100a6064812b0b42056c72e800f2e9614bc17881a70c6a5ac405783771f624cd4505800103ca059c3f287ef0eb227845028a0d13fa155c0f581950526095c2fa8ea110762c9c73689f90ef2241c07b89fb086211541de828700510a4e4f091872b3622c42b389af120e0b147e641a78256032432185e30b42056c0078a0b032b27841fc8a0c82c30004505415b8192397409581950a2e18d414980af0a5e0bc41bb81a702c2056a0d3c3772bf64e0c1a881a6832b0a4c09580c91cba02bc29782f106ee14540ca933b201614142ab8f7705124adc1ab429381923974095851f0c6a5ac499a80af0a5e0bc41bb81a70aae1d720d3c52f02b7157c1438acc8257499403a92ce819304ac29780c8825701d429785d1252218dc98c9264815f02bc09591bb02b504ae057852f06ca0cf4aff807503d604ac1438e0682b352c46dd40af82b214bc2af855b015e18d40b095fb29cd0566297855f04e24e3c9c881a72c3a0562057c52f06ca157c9ac80010ab60a4cba583a52b8e0bf4728851f323203241e082f3037a0b3405742b585ce19dc3e580790d46620c40187e5056a069426280010ef2166ca2e906726b60e1c204ca1b0bde28621c3c1eb03da17640d7891701ee594c516952314790d96b1b8e5c82d33bec79581691c710d364ee8a7705ce27d20e9c1d30447) (q (ReplayFast.packedGroup 6 0x10ac0458da91b363c741068f148343090c4c585db03ca0c4c12e819a8147003c9ab859d00ee42c40e09111010e11ac08e868b00b20a24103827d22d20684468824322d658a400c8013000e11246ba93d3247610ec86691b327d2263c6d5900b1bb2379c8568dd51b1a012c1b485eb0bd2028c0349154835b0a2410341a1801e4d5c2ce91112162021c345828b04fa45a4468916b089235d486680c0823b003c18882cb058e0ec4043811d09d2126c83f411d801e0c440d6800f06220b2c0e0811d058e0ec42cf838d034206f404a411d801e0c4416382cb0762021c2cf868b22ae477cc4b811d114d06f600783b106220b1c1cd41ad8596069e0d381ac83773c3c78b82091e3d06b6b1e8904834f06bcb1041a1850e0c420cdc44f1289063e8d091df254d04d676b9019026a3ab2084c07100de3c1c726810902da3ab2084d01908d6042476b82a7033504260398fc500e23c1c80c829102121c2c3f9818f1d5a066c15090332bb208c4977828b1ef5066e145839e831f01c4783806f250506264818e712bb105c6338917282cb0e2426b813a82b7198c21e83db0d61056655e83da82a70d1cb8892cb08d1052662981d4810718040414143b022500a09dc4b3241d04e629c8ab08257184cbe0405d8cd60172092c0d3039d048e3419386823b6344245410784e6556a081d1bd20ee147c28c9417213e30c4003819f023d03eeb00910330f103de34683ff0d5d03d61308fc8819b1cfc16c40c9988a319459a8ba1036a0fa2063d1bd060902be32394d48137166c096409184c23f9a041c5350b3e040a03fc39d257501d67628db9024a3a3a022cd3b05ce2fca014cea30f66138c01484ab094e063c33191c48053138c0148035a8ae003a014c4e307ea00a401a80890312003a01acdff09c6076c49895a12d8d00a6271968d001d001612c96bc800701142d0800f000600d403f80af0052001402285a10b360ed2014c0450b4201d4002943d0052166c53482931a72020ca6d8a1f14ee024466e836d19ed024629382931a7217bc2b48a310f6219cc3ad4083808a168403a8005287a00a469c859b14d231746048c1b0246149c2ec86730e9a15a2022c091000601d402284a709c6000c03a80450122020c00d97528107000c048923d00ea011425380830192108c07a966f09ca13840668ec106e200a4057809b018e3fb204dc9fd26b601145068681013503d68a893bc81e3234414496f6819b500c72d863e8137129c262860b141a1f244f0809b04a218fc2f186cd205e2024339864b0e6e2aa4ade8c14815f01d4001802902a5026e50689e1276a26ba048d3ef0121020e03a8003008a020ca17828125d1020e03a8003008a0014014809b077e48f425384c501061a440578a68818f4374ba940af94de29dc505825b1481020e00180750052026c0a980828137000c01a80290a3613848c8408380ea00a40018045077e069c25684e524865d4c2509785000e47c2022c43f2545001601a851900ea00a400180791052020ca4d8005008a1ae433784c509be33d435187e50fc641ec04d875b0bb2538c204809681374e8c7b18c6c812301d401a80292a4a50ac28d408380ea00042aa8557000a000c86e92a3258a5d4a002c0750002000c21f828d1f664acc2ab8004808b00a403a804502a6000a022c00300ea00a4022882900f101fe26f8518808b01d40148c6f2c92580c014807529c606b415a80f4800b00d4143828d01e23a5a001c003006a1462001c04521ea01142d08003000a00a403f8139110d01fe1b0808302e218fa022c00f005201d402294db00060244262803506c205ec03f859b14d20a4c063809b034205c47f880af04d210e45e940af815e29dc6b181de815f0c1c6a3902f14ed026e1fd919b0c8501fe001958d00ea0d8403f8005006a00a431f8083033605c4a178287051a2e02041d58d2336364a022c6a1001e01d40008045000600d41b0864523365c140cd828702d1011600180290b3608dc1b080450106190a022c07500521a8411b80032b1a00048a88044810705c41fd4003806a147c03a8029013618d40a480050006024404d80af0c6a18ec09580cd0abe001403a9359000213a4001809b015e18d431d84eb1d8209ec14480f725420924a8a8203043a020c48d40cd800a000c048809b015e18d431d84eb0cce19846fc812b01ee0a9cb5b40af8c6a108c03a807f006a5b4c84d909f07663ffc09d803102ca2e0204dc423000a4d6427480290006139c048809b0a6214cc1b98ee5015e18fcb0680cd22a248fc2b040cd8a62198433384710aaa0a1c0f68fed058201e450540af81364d640148005000614cc772822309d63b042118091048202bc8f58143050e15848958fac8137108c002935909d200a400184e70ab6074c04d863f015e47ac14381428137156cb06901f050e0ef2001c699293614b4a17859b00ea026c95096610005026e020852d06a24a8ca8a95fd08190016014807501364d642749047000a03ec31f8643023a21f2002c017000a526c43e8351251a01e204dc093011e14140078093011e120c28240918136023c04980910a0a120c04d8093011e0334048c09b0122023c00980150bc600a49ac84e9208e18fc2cd8201020e00042338281050e5d7c3ff8032820f23cc47f85ef11f1026e04d80c9806a147a04dc5e30136) (ReplayFast.packedGroup 6 0xa8c30f803f1d2500de00580090226005cc56831706e614d42c09235001e199c25097af044e010a00bc01d062e20e41388093013e0dbc84782012c5a1d72004c00b062e002400a8019002e14e483792cd06e648648eb808d31ed005e00c801d062e20e41388017006e00e423c866c8073492c04e8118806f0c5c41c8271001e0b14087924b1eae061496d401d862e20e4138800f234205d402795ef1821005e00b8121002a0c5c138801d006e496c1b990bf06e100de18b9515107209c4007832d0cda489cbae95bf02fd00760788017802a002418b883904e200741b981fb057e0b0c00b82a4803b006400a8009062e20e4138800f030a0b0c8ca82bd00a607ec163837512364e440008354802f006400a8009062e20e4138837306e207ec1688ce7057e0d54163891b207a0002005c0370646002c1388017003a458400d832107320ddc04f8221006e007400d8271002e0c840058399064645841bb808d02ea39ac82f8067006e006c191800b04e2005c00e803922c20c841cc8377013a028408c809f04021ffc046817507aa39ac98d921d0d220a4412285a90006157c0e2828b02ba58b403d8e631b6e03446d08d8302fa02941179782814300dc191800b04e2005c00e916100360c841cc8377011a05d4735921d058a31f41c18244807300dc19183210016006c00b801d04e2003c8b08399030a0dda01bc0370072028428880bd05460a841488109011202740c9817506e2398c2358289001e0504b178db6821300dc01c80a1017a0a8c41c8271021204c499984848263042401b80390142003c05e975f058e112409885ad18b65002098c039026202f20a0c0670456360c89188d11b3208348a68ddf07ba379a098c00f2839042605e800f2c0a0dc2070c313131e262c988819a817b00dc162883904e202f41b8837504c602740cb857f0ae2474a05ec039006e0b1c16280a1017a02e4049836f0b5216ac13f800324b6448c62d8001037902f60ba808d017302a41b940a1858e0b1482f916909ba05d405e91df1db611a432298a30a3e00bc17c4039907209c484b9219007202e405480a103fa5cd423c95fd0b0e14d410d824e815309c4866857f08f25cd2050c0b9007202a490c909707d609c4070842b0212028431f81150b165cd2070d097243202a400783eb007209c408494e70142038408a84eb2e6a42e42c58e7101e74bf42e68042817300e41f59219212e02a4138944904c25ee491681fd0c76053cb9a847d09424ca400780439ace578caec8b868073003cb178037050e0fac0548039229e003cbaf8043006e0a8490c81ff212e09c409880b9088d00e601b80a900720b1484080f30516229a079c0a9001e5d7c01b8039058a420402182a1243207fc84b883904e2229c07980d7017315c445a4043806e02a401c81ff00860a1c01b40398072066437f40b3888e14b40f74039a28e07fc007909705425c7cbaf81e1003e00e43ae40a9a432425c138800f015202cc08995ef2e6902ce0429219212e09c400780b3003e0e6423c95ef02fd02ce01b8287017207fc0218036815302e404281ff2432425c01b827103f61614223828700870a2402140379072003c054909724320504af7800f1072486484b81412ebe06b4138825b28c202cc23c9093007200dc94e425ba43215fc80c40b39072486484b8141001e5d7c13894610166447c8b6819d08f24624229863f037e146417f41ff817e05d2054c839001e02a40ba808d06e60dc4af7814184e24aa40ff82ba815309c40078c7d04b602a486685710afe572464e819d08f2050418040a98a2202a41b9425ba22231f441c8271001e16ac2d6852d25d215fcab695c904c25d7c6c7843706750916348857b0b55090eb988a68848364a45fa4237801e0bf2118d87517864e2a0adc15b08c1078e358866503c6088e955926c8363088c0d881af1799088e4a481b51305087612c89e8842f12649669290840f030c8ed40cf9a9a033a0ffc4792f5907e60db8a26835700bc50b41798d0644fa0bad15107dd01ae26885f5012d01a625e81ab09a6143a033c06727c2003c423873f109601a403592b11101019e425887b00ce05d483b884082eb21ec03382cb02ea06940da810310c505d6034873d108d019e007888100d2019c40c81af03f221049bc87510e3a05e40ba84b70982039c42f92b710b107e6888887a83c70b2c08141db8ce249220eacddd0789074e17e845a839f4cd418f85ce837b519ca2841ad889209e4bd682f680e701cc0388aeb10910686ac8827719f5063e2ab930e81bb46e406e93d2823b16b42d486011f4501deaf38b351cd230e2007c3df001e0c441639347001e5a0403b40cf9a964252051d539141101de00791112162021c9ab811d0d16070403b838d0b4e06f4051818f04fa45a42a981ad019d063e007811d038201dc0de818f039e4d5c2d391110741063e08e800f22220e348588087031e10f40d0846505160e3a0e7c11d001e4d5c2d391112162021cad4800f222242c49ab868b234215441dc80cf91a2033c8b541bd834e04740e0826103fe3c720d6c00f0d160a7cbd141a1823a003c9ab85a7222242c404395a90aa20a0ca7840a3801e42c408e828b23be0e3a03bc00f216244440439357023a1a2c2ce8e8500ee028c0d681c1010e0a2c13e916925424c3c0d09123245e))) (q (ReplayFast.packedGroup 6 0x3c2ab803918b5007601b801d00121a6c00591a1007e0a9c9cd8557000214b413892e90b360b1c130833b00f6067cc5b99091fc901ee03d8e4308ee62bc0de8f1c80f763540c88e4300e711dcc5b403f8a5a1a6c13892e9219e037c01f828f0aae316c250806f010a023c0df8168807f117c7674039aebe01ca01bc01d0d36002c0048271001e00dc01c807b253a00fc069980708be19b40c0839880f7002c00e80370d3609c416385ad00f615bc04f8093013a0254b16864308325b5c1a792a10231027e004801d006e0b1c2d682710d36433c03d856f0a6a468404f83a729ca190c90f9297034e104a04fc0090016007401b8039058e16b4138869b054e433c8d0809f0726611204fc07b0cce5d9a03dc01d0d36002400582a7006e0b1c2d680392342166431b875c80730a1c020869b04e2063c12a94a503dd00de80c801d0012002c1538593006e468441386392ef500de00e80090016468434d9019054e3df433382a704c255c445a401d803a00dc2d38039058e08941824039803a00dc2d391a1001600e401d83f3050e007401b9902807709c41538619051d00e600e80370512640a01bc01d234200dc0058039054e098401d8555116900ee00e8037257e00e600e9019006f44442d5401d803a00e401b85570b42000c00081c1037a0a247934039803a46840078009001600e413888270076107409296f323ae1a7403d403b801e002400591a1007209c401d82ab203100ee0e0883508be4684413800f219e19b4a4f83c32e3a42749f48f4b1bca418cb67805912f100e6069803f000603f4413845f068e550c08c869d09020fb4aef8501010a05ca00ed1a100160074b5c80390006070401d809f034e3caa04fc1eb0aaa468413882ab054e593c84790472c1100ee0e08271051e000415381bd1ae100e600e91a10016002401c803b069e027c20e8826813f63540d38f4a8077002c01c801d00124a8406d91a1104e081c1e488a68073406400ec01d006f16a416380c6803b4684005800904e2155c00085a100060a3cc6a81bd054e104c6cd83fd1ca5002e00591a1003a0b1c01b8039007616a42d580010006246c0e0828911a101ee867807a812b14e418e807b956e601a01dc01d0512002c8d0800904e2003c01d921f2c5e58b482391412e6a396c209851f034d00ee01b8039003a0b1c00591a1001e00ec15095ef210201ec48d89f5035e025203dc00f2bde4204baf8001005e16b402181a70129010ea2e8e9122e900ee01d803704e21a6c01c801d058e002c8d0800f2e6a07ec73885790ae60cbc33680430b36190ca72807b005e10740e080a1013e234440d40a1838223440708e7f1e3a083c6cd409f8692309a03dc91b069a29bc02c8dd31b9616ec6d84043806e09c434d80390ae619b4217800f065e59240fd801d058e002c2d68001123621f4a6e925724ce28c201dc03704e21a6c01c801d058e002c8d08009001e01bc01d832d04ca0f24044808d2bde02dcb9a81fb0af215cc3219161234e16b4ab18001037a104a01cc037003a002c8d0800904e2003c01c869b0272433c03d8043013e002c8d0803704e2007401c8009001e010cb9a81fd2892209a04fcebd001e240c482891d05ce0e4203dd1a1007e08a455b8085011e06fc6d1881a809f162431f863d2c5a450472d40438542010a01cc037003a002c01c82a1001e4684021d5ef23d622d201cc01d0512002400591a1104e00dc00e82c7008600e434e848906b2121c37c815f11a20622021c2710002156c48d86610a6623441619227040100e6004800b2342209c01b82710792007401c82c30086199c0278c1f0886058c94f404fa66a4684413834f218e0f0caed91d91d7a414c6b3897c8087433c3368463224a14fc1a783c3039d00e615493ae806f0a1c00ec00b04e2003c00e869b28c20af40fd975f006e007e867828f007e2adc06b801f0a5a0eba01bc1fb0d3609c40298037031e406201bd2572fd900760058271003a0af434880371d12406201bd1a1203216a42d580010006246c0e096f6803b002c8d0800f203244442d48e890002246caf790812ded005e00780168017002c34d86910d3a003c00980178b5216ac744800100063f041924013858a4062005d195058a09c415f8249001e57bcadf817502950026138800f00160c5c41c801d0012005c00982c5232a0afcbaf8249062a5962009c0170012002c00e8317107209c40078013006e5d7c847801f007e3a4c150962f0eb900de0058317001e09c441c8009002e00dc01c837300260b0c05c85852d3207f4bd6938f17f2003c0b1822101e500de0098317107209c4007924b218a53348f09097188e027c04e8185008200ec01f82c303ae496c868863d0a3660ec1e7802f05c5004e18b883904e2003c0098007006e492c7ab90c5299a478404f808d013a0614161858521a25ec460c835504520a14b158042806f0c5c41c8271001e00dc01cc09f030a0dbcbbc403788920c5c00e95cd000e004c41c8271001e0dccc5697ad058657bc8f580b31169005e004800b062e20e41388017006e57c401c84792bf900de18b883904e200da00bc00900160c5c41c8271002e00de087810b188e0104a61401780160c5c00b924b1eae431484b8039011a14b4c7b96d6802f199c004800b062e20e4138800f0226005c1b980372ebe) (q (ReplayFast.packedGroup 6 0x54cc966839706d6478c9808145232100f629684070b2100ee03391dc8073019c0f9403780ce24ca017c0670dc900460338010803f019c477401d80ce1c2200bc0670e0d005653a825913ed002600a8017003a00244fe82c5120e003c4f081951419007600a82c70012282a00bc0170012278200bc015058e002400b82c5120e003c00e8c5f18ba2cc4bdb82e718820734c41401d802a0b1c0048a0b001200bc00f8251003a280c2eb8ea122ee19dc1d587e529120cac90b800914060054163800b0b5a0c4c15687c8805f0024015c00f1419007e0048015058a241c4588015058e00243a987e722ee282a00ec01d002e0054163800b0012003c2cd8a09003e00045d08c650776317412c85d50bce22a200fc01d0a5a002400f401d802e002400a82c5120e0b1c005800f0b5200741c58387000200240058015058e16a42a9801f90a2407a00bc015050e0054163800b0012003c00f89fd0056005c2d4402b803e002400a82c700161a6c0ab802a803f002400a82c70016007c015c1610b59007e015869d003e002c0079163015257bcb1781750eb900ae34e8009002a0b1448382c7001616a400e80012f6a05bc29781a703823b3cbb28c1a803f0054163800b003e092c73896b10239007e0048015058e002c73881610239005e00e800101910056015800f007206a4017801f253a00e44399239006e44440058015324e59742d480170abd00e601b800900723e044f04039806e007c00795ef02ea036200ac01f253a002448391df002900de00f802b253a4504903823d21e64a64082401f805e444400481e5003e07b401c8a0a803f002c004802f13fa44440078037003a032400f8166806f00ac004800b03ca00bc4fe81f1222246a42cd80a30422282c393867b112d00be015802f04920acc004800f2bde56fc0ba814b2dee241a017c00910a200dc34e802b2222002c13892a9252a0454089890723be0574738803d002a0984b16920705ea396c31b938f0b9a1f4c44f802f00ed00560158e71001200ec5878d8b002a083c7aa8f5f05a63bb201ec03d1d5e46a201dc0092222003c5058a0d02d6272201bc009001e00dcbaf9295007500de138828f02925fb401b403b801e01c40378085011e5d7c4529047037e39ba01bc271005639c414781d10d3a444400580531d5e16a461f9109023a15cc01b938f281900ae888800b001209c4007803b0d3a339c17b82bb120e5d7c01f828f1d5e3afcb1795ef0b5a047484080371416010c015403f84e200ec34e82bb19ce477c007828d2c5e22da01dc2710016444401d801d28c21a6c15d819d001e58bc0c295ef250e0c040ba824d116e559497485ad023a45d401b403b801227f4888800f019219ec351801f8fde1d6400f40398012002c4fe867b0d461f943d38a030b5216b4859869b02ae281a00fc9e1141a2804c5389c8802b3bbc7d782d31f91002e004800b002a0a1c00f40138bb619c4264400b803e00240098907001e002c01c803b00560024b5c8a0a80774ee490f8271001e5164c7e945d050e0e742e2962f02220d8201cd6b90012282c004801f03ca004c01c80031406409cabb93f70f9257545fe4039920e07041c58f4a8017002400980390006007c0e09169120e002c14595ac80735ae400f81e50012003c50185bf1416283400492450a4a281a01bc009140616fc0f2803727ee282a01bc0090f922ff4c25869b07c900ae5008a0d13c25edc4e4401fad7200240098907001e007c0158261014600dc45a817509ba628caf781bb005e0eec08b4037851200240098907001e0a9c150803707763f7a01bc02f314601d2015c01f051200240098907141600bcc51802b054e361c0e0921f277100ae14488b5243e35c410581291bc9007e0048013120e09c4007929d002a477c7b3802b003e3b94c06939113fa2834505819513c1007e004801500264a748ef8f6704e21a6c0fd8a0b005e002c9aa801f065100ae33381dd063e3b9431f9047009d005613080a31fa5002e48381c107163caa004c02b002a0b14011800b006e37540048015058e0b1401c802f00b2246a01cc2870029002600580091fda402c0158015058e0a1c9e44037802a0a2400580091fda402c0158015058e11a41438f8f000610740d5402b802a0b140e081a7001600240608f371e7607fc1bd8f42802b002c0048015159900762d480030b5500560078175002a00b4138822322ae57bc01b82b8802b002c138800f253a00548ab817503fe477c111813307a60224af780ef0a3e4444017813f02ba4aa47e78e10802b002c0048acc801709c400e82c50056002ca618fc123ce444434d8bba801700ac00e800b01fe09c4020801501ce03e48f386910d3616a409a4015803a002c0158039008207bc70c801d20ee0054162800b005600ec086810f0012003c0a68f7708c6030cae4916d2312529400b95ce80730434162800f02ea04cc016808b06023864ae484628057002c00e82c50056455c09b803789420412015c01d058a3cbc01b83430102002c13890cf0d220c6c18c8039021600ac01f8e89051a0f0201fc00b003a09c41628037219e1a4415b803900124b042288f76806f002c00e82c50072042c087803721ee3f040009683222221f400b8e4080730b140858271001e1a6c29692e9219e100401b90f70002017443e8314806f) (ReplayFast.packedGroup 6 0x8142cf83c70012008401e91bd00d601bc0ad821f1eee107431d91d72aee080c45b406f8042003c0e084fb03623ca49d5898080d745a48ef91a102ed019e10e8a4c807b019c0308a4d149e27a410e800f14a200f400480211bba01ac39593b30eaa1bc49429715190100f60308a4f007a054cb3f403d93d2019c030803d149e003c528806f149a28949d98347278e2922037c009001e01ac528403d801e2944004803d00d70ba48c9403d801e294435b806100ce00243398a4f149a26dc10e93b32d121a0c23a8a4929be178c2ce868d0079019e03082f3149d0186004800d00c2012c574406180ce18a4030406780ce2932034c2150bc616d4b988d0480cf00244db821d001e294433b86a30fde1d64acd89e880c300245268003136e003c52889e905d24d9c522404b80c20a44006804b26e22eb458d826b0d7a0a4403c867d001e2fac57e8f5d17c656cc5f38ee1042a2664351406180960a4400680790cfa19bc0308bc7001e2fac03389e50d4610c43f287e30e7e41ec58d8afd0392607a033c04b052200340078beb00c22f1c58d8afd2fa6252c3158bcf29263bca030c06100960a4400680790cfa003c5f5806717c63b8410a86a30fca1cfcb7e8b1a80cf012c148800d001e0b6c5f5406185220034025800f0cfa01844f284c117d61adcb118e6c80c30a4435080212ec616b44a582cd314622aa025c291001a012c0078a6480970184174829100f219f435187cb10061f8c3f787330eb20c2411683e705d216bc9bc8183015a007c39585f8803f1f1c3cb801d003e012c14b406185d21a842b183cd04a201843e585e30e4501861e68291001a0f1200bca9730520a641f385f903061e5c00b405d83b25cc2012c2e7225d008e7fb8021084a3fd41bd837d1ff246ec6dd4021804a018401082cb0d621a345024021804a00848de89fd120e0024007806100460f2c62c8b9b165e2acc0d780fa8047002400782fd0b92028c07a4021920e0024007802500ba0f6c347840311c218bc010828904f6019c01185c905fa25ec03498b70a6a544a034c00900c22e6c60a8b2f156603ac38d4021801e00242e4802100d2017401283db120e0024007828905fa01cc4bd406980460172010c00f001200941ed868f00ba100c48385071bb60bf42e48069237e5b4c86c84dd022e38547998021014e3cc2034c02507b61a3c470890700d214848754069804a0174201874b00c23a84317806f0ce601ac5878b2f00d2167c0d786d5225d01be004800f00c2009460a8c1d13ca305c55480690b3e06bc8969837287101ae0338009001e0bf4012805d080601ac075806e80cf009402e84030e9601847508c33172a01a42cf81af1406019c504406f84d619cc750843300e21a0c037865f034a1bd444184cc80e3003c38d8ba280df09ac75086830faa1c84310406b80122a4455681af01d6443a034cddd0049017600489e1001e01745064067911e1d640ed405d80ba26bc34182e900ce01bc50482590e564f5c23a87511882178c39f9731042a5bf44e9405d935e003c0358907036e0ba4033830b0e9e41ec034806f141254ac9fd85e30382281c29a804700e201741ce977080e30ba4185874f20f64fec2f187530e6e1d440128ea1225e05c43258d431406438459e859d27de07c4a7c406fa1ea0092035c9af05d201a40338025078e0b2c18984571412096413080ce80d326bc03380250d1a0ba4341806904664c9c2ce80a3092200f2034c02505e6020c2df4067940a0186012806105e628244f0800f141a0fc49d94061801e00945018671141a00244d78067120e0b2c8de89fd00c22722033c9e1001226bc0078a0d03ee19fc00489af05d206bcc14826b1391018629182ed04d619fc0fb83d905321cd439c981f0f6a11b42b6405d897a6322015c00900f100960048a0b00f201744f08a0b001e00240158a090006002c2cd81670fde1d64012400b801204b4005402b805645dc1f892f080bb002424740558bc645d2029c13b297232b2027c9e509822ffc22a4041808219cc518859b0006013c07c8a5b30d6132c95b8a4e8083526ca1780410656166c00181eb00a614b4a6d93cb2602296c43e8a0b14620cfc21681b9149e290434c91a680a71adc001943b14b500fe35187ed0f4201e42d7803f137226f4034806b03ea019a01fc2e903ee015452a4025935e2834c548a008017003c005972f00ba00945f78aa503ee3eaa012c05d00a600fc297977301c6178c8fd806100165cbc00589ad0016003ca7a91fb24ca079429791cb00de44749ba81f7012e1f2c3f1828b093a461c7d28dad1d0e063417787330cb614a4295804d07c60094055829d019600ba037c7e116390176029803f0a5e5dcc07185e300ba56ac005800f29ea26f400585af0006025c3e582e713a644743f687a105d6063435b806b135e15043148067897a06d49b990790a26463437580b1107e007202ec00f007e4994005972f14d62714143937480a700fc297977301c6178c005972f05e6003c534805314ee002c179800314b6270cb5d98a880a74994179800b154607dc1438f92807f0bcc005807913ea0bcc005800f00f229a420b972f05fa571c01f805314ed00fe2f182dd0c7a18fc11d803e80a71b3c404873718aa2772027c00b001e070416681bd03a5010e00488308077062c01d403f8006)))) (q (q (ReplayFast.packedGroup 6 0x25c21f92ad02361b14c2780e9185a03cc1c4913b05ce038a047c05b06260304063811b068e5f2c04b85e70236002408b80e3220e023a02dc0010236030418980c701d20024071808f0f5a016c3b88105012e1e9407c82ce8237003c25e807c811f12f40474119897a024a08bc09d022b06d404c411386c60082088cfd91de212547ee410f801e01f4a1d808a821b0bf47e440cf8006033a000c00114c5019e000806680830004020410b8002246a084c001034101160008044820b00040de40fd8002127a07dc001069903d6000834481e7000453440f1800208e2077c0010df903b6000817a81d30004c5540e78002456a072c0012a11038e000949c804f000401340e1800255ba06fc0011d6d036e000833a81b30004c7a40d78002571a069c0012be903460008d38819f0004a6e40cb8002536a064c001295d031e00094ac81830004a4840bd800221e205cc00119f102de0008ae28167000459040ad80022f7a055c00117e502a60008ac8814f000450f40a5800231e2051c001154502860008a30813f0004539409d8002296a04cc00113e9025e0008a6e812b000453b409380023482047c00115e5022e0008bf6810b000469d408380023292040c001171901fe0008cfa80fb0004691407b80022c3203cc00119c901de0008b4480eb00044ee407380022e22038c00116ad01b600089c280af0004520404f80023382025c00114e629bc2f38a76808710fc01d403fb03600ea01bc375218a5bfa019c4a7007500ae2ef821880470964aa2872a803f402c010400d805200ea000c0090001002e7ad91488003003400081eb03da00ac01986a10042002c01191370aae007c04d8003275a00dc31a863b213e5ac401f82cd03823e4c11a8cdf052a083410b403f8fb20edc110403783da07ac6878021051603e48ef8884803f008c01586a10b56007c4d6800f13ee0b944e3401f80420034015800b00461a842d5801f006600040f681eb226e00fc13080330002003c12c80430e4e1fbc8bb90751389007e019800103da07ac89b803f0ac6098400785af2b3e1a8c3f587e30fde1c9483d87330eb200dc021801504a6095c4e082e91eb24fec9bc83e70bf2060c00f40438aae07ac0f681e50426015c11a828b055d00de0078bf515420b9458f4023801a00ac00591fb006600040f681eb2d460aba005c03700160034000802b0d42010c01185aa808714bc00792c5047d008e006802b00ba01dc00081eb03da00cc0108557007e008c84f8acc804700340158033000207b40f5805d007e155c005803704c2013c03b800f0042221495590a7226a32cc011403f9eb615dc9824037809e01dc015800d001e150401086290136000c1d294f51f2600fc036804f001e0034015809b00861f943bc80030c52002c00081ed0a5e00cc010804b0cd6199480e8583074600eca8d803680db013c007800d0056026c03b83a51f26000c01094f50c521504039803f8d6e00fa005c07700160034015803300ee00040f69365009e003c0f580750d461f943bc878b00da1a8c3f7875929ae5c34184406d8d4200ac00081ed26ca09840f5852f001e008403c80b300fe00ec03d8098809f01dc0068001006600ac00786a100e21a8c3f287790f1601b4005826103da4d944f281eb0a5e003c0108079016601fc027803b00f70cac2ac8f5b034608d4967801502ca046a03cc52f00fa16ac1a0803a80170034015800100421a8404d800b1d124eb40d18acc80db003c0388021001a279403b802b00da026c0018ba5074a27dc4d68f9300f2595a036c021039601b44f14079a2ee1fb43d087e30e661fac3da87e50ef20cc422a86590cba27bc4f581f72aaa1b2ca53407787c2003203ad4f501660f5a01bc313001e003435d96030002079401585af0a8201cca7a86a30fde1d643f687a10fd61c944e2887f14d629742f0906926ce0c340a8967b04a600da025c00d001e0084025807501ca166c00180430fda1e844fb8a2120f2297203ac00f004201cc0368a2080e7003c519404b801a00040f6802b0a5e003c8fd800b258a486c13080e5002a4a4433a8d530bc64c2c585813d26190036006804a80e319dc33e8aa48097012c4dd405d82860172037c333004101a6004808680cf178c2f6824280c31014010403d866a008201dc061149e019c5128021007a01bc1658121001e2944260806900e200ec8de8bc5046242a45e8403b8d06130419a82e91cb24de43a887530f4e1de439b938b08ba115407480ed0cb2197421a854b05365b2c0f3803a80e300244db40698982008401e8009001e294435b81a500d22a640da8abf05aa2b9c2ef8aed252e2b02034c1a5004200f419a806f0596003c5288071237a465c0344071834a0b2c0078a5105d246f4010833500d30b2c004800f1ff6400c89a923f1bf900f603782cb00ce002401e800f14a22ba45e7877305d201a40d281b519fa078c8de8dfd1ff501a60078a51179e002457482e90ce650e49bc87510ea61d3c39f873720f64fec5b196fd30e201a4681406f80ce0024010803d001e2944037890f13d200840338059001201c4a648acf035e0cd42e04071835e00840338059001e2944174830b0ea61c5409780eb144901be5748bcf130a32d417481af01d60164a2f830a80cf0f1c010806f04c2243c033815900d601646d9406f82b2) (q (ReplayFast.packedGroup 6 0x2401f802b007600b604a8099013a61ac036402b800219c4014800f01be00fc01580970bae001407d806b0012043c084800b0fe100ae007800501f600fc013806b005600b488983950b5240a201fc005001e01ac004803f021601a4c5180fb05fa04ba01fc029000a000407c8469065600fcc698096807f001407c957b001e01ac1708371007e010c2d48b32807f009c06d85ad0121009e01f800f012a009c020c6b701b200a40008671000a01ac04c8057225e1a04a1d81a50fe2596c04e4027805200fc0208027001e0004338800500d6015c04a8681281e1fc455384c50056012a020c03f0052003c0008671000a01ac020804501c2026402b8095212a1a04a1d8251154e015404e4045801e00140358057012a011408986810f3603cc83d96ff0086440401d80c0808b0014035809900ae0254089811d01e60274021c41d000a01ac30096ff0a6a04ac72891750182450487980c70a350106002806b0d6e1aec068813301e100fe00780fa805b04ac035804301821164015c0c10235006603795f6802f0404036400b813a133c02b40058016005c0148005009e02ac33980ef001e03f435b802d2129001601f8029001600644f2800f00f20964038802b000a460c2f1864b08221d4406696b0803300a400580410ce6003c04580b30012035c00c80a28083003c00580df008900fe0078097008e022c01f86730016179c01480b32e660102023c00b007e025c35c80458ce600a407d9688807f005c04b807901ca00ae4f28029001601c40698259015e001200cc6830032021455340198d061af43ef8aa722ca178c2f380192df9007e0608535008e17442f1821506a500661878096802f003c00b801901320254004854300d9006604c800f00160c4c00c80d101420274339875b0ea2003c04a98a700e90066007809501420c4c00b800b0ce60064b7f85350182049404e40198d6e0c4c00580170ce61f7c3c480f30cfe027401580010a5e007c0e1801880571adc2a08001007a57da00bc099001600a400686b7007e10443ee87ab0fee1dfc3ad87510002028400780a70056011404e80172fa2015a00bc001014e0ce47a780f3017a003c314807501f6617cb009183021606cc1298209020e04c4ba1806d0c9e196c00b404581f650ea01fc0a1001a002c01f809880830024051403f8d6e000c01486730eb61d4403a98a70139003600780948017002c00780e701b2032c001809500ea003402b8075013a14bc04c811500a2048c05495fd00d9003600180410139002e0228075007e003c00580010bae025c36286bf0142025404e803d00a65bfc07985230cfe00346f58057012a19fc00480fb006e01b2006c26b0019014e1c4878d0181011603a803f001600042eb809701422dc45cf83890182000401e815521f1010604c811507d100fe0058026806f09ac36181f730e20a6439a84c5092600fa005c0370006003c00580090082011402980ad0166022c38680a280a7014407a807b31ba0202028c0a100ea014404e4041801e035c00180750132027404a806d022a1a0c1358041025260a2022c52f003100de033809e8017002c00fc00f001201b40508057013a025404c811511e90036004806c8017033c03386c50a5e00dc02780b90862002c006801f0abe003c04a84d7008a178c6c888070f16125c1c48076808b019c01b804f0172002c006800f012a135c29786c50b960e240298067006e013c05c800b001a003c04a84d70d021e44406910100ce00b200fc067006e013c05c800b001a1b1419590df0eee1e2400f8389282203f200fc6c500ce00dc05c832b009e437c3bb907b0016003494885e31b2203f2006c6c5001a030400f809525220cac34085e321be1ddc83d86cf005b0114039400b80ce00dc05c804f0126002c06092910bc6007c195805b01f9007e06092910a5e174412390db0abd002e0338037012602e4263804f0a5e1b1405b832b0ab2157c00585ab00fa1e6c28683fd022e007c04d802d0e0502de04980b9098e437c3bb807d0259026e01d840f20a100de0078b71006e002404d80d700ba0bf40798f99204a07dc08980b6826b1314265803e803302a400c40678c52003c04a80db0132175404b800900da532c03382150dee01d2019c0a9016222e4019413381825bfa098c1c7014d01ae0078abd0012035c17e976302160b34035812f80b236ea096c0f30d0a044c876412983ee03ca064c061259102162f680f280fb1e2483d8535012602e403e83890b9660e42f19469010901f6049906d017100ee064807d098e01fa00cc0c11ea200ec01980192db9049635b87df0f12070c3fe867f07125bfc079411d899e59ea08dc043006500861c2802082330d74010411786f60082082c37f004103b61c0802080b3016401040e9866e0082071c40b0041031e2468504807712b401d40c1873a00ea058c4df007502a6222803a814b11ec1d64039816200e2047c6711b49017602e83a4810f003c668403987ba00e203bd5ff047d016e25c825e8053021c02d84c3014a03b404780290c56002408580a9115e01da043c0c1001e002406b82fd0042016c08598a3010e01646dd40c1811e18ac060405b811e016cb2180c1896e00ea014c05b01da00a4261808280ef130c03b408f8982028202dc05b011e046202dc05b018e030418983472f96) (ReplayFast.packedGroup 6 0x344c64003801e002c0048003000e00a400e8046800f003c0049607000e003c005891d003b006c010400780760014004802f003a003c004803d2c0e148c003867f0d9e201c40487a70f520d2c9ed854a8057001c0154047934e00bc4964041801e0024544801b000a002c008899a8027004c020404580260c4a021c013106900fe009834e8073004c4f24037802625ba01ac01312e100ce00989768063004c493402f800e07dc17493fb152e202432d981880330024b0340038026000a000c005001200bc007800b0032247c17e8261072200046b9402f84c2002c00c8009001e247c17e80052bb900ae291958280330484018801880531c14ae895ba804b001c016800b0d9208dc0028a8900222452010c0050021001e0028006803b2a74005823712522a1c00840078012001c00582371202004482d89ac800f17bc2f686c9000e008401d800b00320014148823700d60a442b186c903ee009448f804100b2375400e8daa804b01ac4f2867f0022252c4a789030a4600f421385df006e250a010c00b000a0a4411b89510482004200ed7690405001e01f82e9052217bc2f681f70016001c01d8237000a007489b8f98803b2684008c0591b99001e2f185ed0bde001c53089d5001600640fb82e90ac609acc3882990e6a131439f96fd042a297c9d693e90b99001e29182e90cfe07dc0038049009a5d02003c00703ee0ba40148297002e19c4291802504de07dc17485f50bee19fc235802b0ada1ee43db87b50f521d643b5880b06120c2c7ac82570306004400e8127036e1e6426d808f00720082015c46b01fe0d6c24484c51cb24ed40d78010805319c42918007004a09bc13681f705d217d42fb867f0e6a1ce437a87370f4e1ed4407875306f23d64184830b04ae060c08c802f03d203a42a540258cfe1adc3eb87352b79001e00382e90cfe10bc32e81f72b7a0a6439c84c50f6a0de41ad8481002d001e01580068037002411b4015800e00540009213001e00240058017046e070492d851704f6581c0528042802b004c0009321004a42bc0228577006a009c00a801b001208dc0208fda80370054003800126420094061804507d64f948578577006a15c40148009002e08dc06e8033090a11247f19791246e581c08840158002009485780450aee00d4013801b2e1a005401e80471c32002411b9008808f001c00093210afe484c3ae4045800e000401290af0052005c0048420808740b46e6810520490106a6b803d15f9000607b8000807f0814000403b85e60002018c74b000100b687a800080571aac00040298d1a0002013c59d000100962cf800080370754000401980d2001a009c00102b2001a005c0010596001a001c003000211ac009400380060c4c25b800d002d000e0058017000600640048ad28033006466689e5010e0ba439587550de21d4439f825927ae332cadc801b144e0034c158b4e8037021c4f28259026a632c63540198012000456991bd21ea33240fb82cb010e2b4c34189e505d225b40d7982904d62d3a001c0090002005c17989e5001e001c00282370596535c00c82590e561d443c580031bba009402e852f004e631c7c18db5003607dc02c896e804f000400680070596003c347818730660e2496682830cda10bca8e8516804b14dc1af90348007289c00181c101c63ccc9178f1a80330004a6b82b105e6279456b8ce316aa25cc341826b30be06bc02c98fb0ea2048c69e873f0eb6336c2da8ca8802f0004009c3db000d002e000800705960b1c33889e5002e176c12c800b0d6e10a40098926801700044f280170016289c00382cb001e32c44bb800d0d76004a00bc0010016289c00383db0002001c163800f001a005c517800113ca001c16582c721ea006456a896f05922d4200cc6bb13ca006400d85430ebe2ce200dc001304a001a00bc00113ca2b6c67190f519b21d7c5ac400d800246f434780a90162646a005c00b13ca06d42838001001e001c16382cb038225dc002823700b2535c6cb400b9446002435b89e5036a19c40059439004a29fa005c54113ca421451489b3026a3962003c001000e002400791bd000a1ac434680d51b8640347ab8e6b200603b480940078012003c17e8ffa800b00040038005017e002a003c0010596436400380650112057426e8063016900168ab800523be436403284dd000e0224062400580020014005d151214e00c414786650d61001600091bd000202ec0078005020630aa002c0bb0112455c28e80052532002c7258f270a16404a005c009001e0bf45429104800b000405d808d0112455c004800f05fa051c250811f003609d41b8828f2fda100402f400393ca07e40cd400180020034001800f000a00240358095001600b2006c00f000a000400480db04c200343ec82cd01f60432006c00901ce003404c80a7013e01b417480610045000600b802b001e037c07d80410056003c0008671021e177c04140198bbe006200bc005004e003c035800901f60bf400b810b00d23fdc131812e802f005c007802b000a002417e802901b201ac08480fb0132000433890ff1c4a077c28b86630cd647a403f979d0e1d005e007802b000a002417e806b01f6009c00b844102be478477e8ff700d203e42d18e9b02da38f200bc009000a01ac87f810b00d25b6c763801700ad00ae007800500d6))) (q (ReplayFast.packedGroup 3 0x12fc064400d80060034005801d04b2003c0048915123a1134480400d800618a4005801d0002005401393e300160074481800304b2001c33986bd212a008c97b8044800f002c00e8903001e000c0048039006600c412c93b30d061bdc9eb94d5006e085401a85e32e61000e00d8005001e002c0048003000e00a40088950800f00e4007800b001200ec0168007001a252c4a6890312aa00ac490400d80720074003c03b000a003c0058009123e004c02c8dd5008603ac6bd40038012003c001802d0052002c00e89188007003c00480031512010400e800f001600244cf8025002e002c004892b120605e4341989f02aa) (q (ReplayFast.packedGroup 2 0x64006800b003a000c00789550012248434186290002001c181894d004e252c01e82d7129e176c33989030d7a006c0028013128600fc25f80111b92083c86440138016003c4aa800912421a0c1358267003d0046001800b003a00343148001001e2554004892106062534013894b0bb6001c33989030d7a) (ReplayFast.packedGroup 0 0x1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39366 : (runProg 6 (evenMask 217) (s39366,get4 s39366 0) p39366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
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
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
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
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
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
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h22 h28 h44 h52 h64 h84 h90 h94 h100 h108
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u30 := (R u94 Z1500 94)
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
  have good : Claims4 f s39366 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R Z7743 u28 28),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5251 u22 22) u86 86) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2038,(R Z5657 u100 100),Z2038,Z2038⟩,⟨Z2852,(R Z6922 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4251 u22 22) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5422 u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2236 u108 108),Z5727,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u57 Z3030 57),(R Z7093 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z503,(R (R Z4769 u22 22) u86 86),Z503,Z503⟩,⟨(R (R Z1603 u93 93) u96 96),Z5501,(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2451,Z5821,Z2451,Z2451⟩,⟨Z3384,(R Z7368 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z713 7),Z4875,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1831,(R Z5580 u93 93),Z1831,Z1831⟩,⟨Z2651,(R Z6754 u28 28),Z2651,Z2651⟩,⟨Z3715,(R Z7578 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z35,(R Z3996 u93 93),(R (R Z7772 u44 44) u108 108),Z35⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5267 u22 22) u86 86),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2072,(R Z5673 u100 100),Z2072,Z2072⟩,⟨Z2873,(R (R Z6955 u44 44) u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z333 71),(R Z4420 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1372,(R Z5440 u96 96),Z1372,Z1372⟩,⟨Z2334,Z5750,Z2334,Z2334⟩,⟨Z3071,Z7145,Z3071,Z3071⟩⟩,⟨⟨Z546,(R Z4800 u96 96),Z546,Z546⟩,⟨(R u65 Z1700 65),(R (R Z5519 u93 93) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,Z5850,Z2507,Z2507⟩,⟨Z3456,(R Z7444 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z751 71),Z4898,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1911,(R (R Z5596 u96 96) u100 100),Z1911,Z1911⟩,⟨Z2703,Z6798,Z2703,Z2703⟩,⟨Z3762,(R Z7610 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4195 u22 22) u86 86),(R Z7810 u52 52),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R (R Z5283 u22 22) u86 86),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z5689 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2927 u118 118),(R Z7007 u52 52),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z368 71),Z4516,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1392,Z5456,Z1392,Z1392⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5769,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨(R u62 Z3182 62),Z7227,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z589,(R (R Z4826 u96 96) u100 100),Z589,Z589⟩,⟨Z1743,(R Z5538 u93 93),Z1743,Z1743⟩,⟨Z2560,Z6265,Z2560,Z2560⟩,⟨Z3593,(R (R Z7475 u44 44) u108 108),Z3593,Z3593⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5219 u22 22) u86 86),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1950,(R Z5615 u96 96),Z1950,Z1950⟩,⟨Z2743,(R Z6843 u28 28),Z2743,Z2743⟩,⟨Z3806,(R (R Z7674 u44 44) u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4224 u22 22) u86 86),(R (R Z7845 u44 44) u108 108),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5300 u22 22) u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5705 u100 100),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2955 121),Z7060,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4634,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1554,Z5476,Z1554,Z1554⟩,⟨Z2429,Z5786,Z2429,Z2429⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7297 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4846 u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1771,(R Z5559 u93 93),Z1771,Z1771⟩,⟨(R (R Z2612 u118 118) u122 122),Z6589,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3645,(R Z7524 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5235 u22 22) u86 86) u96 96) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1992 7),(R Z5637 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2795 u22 22),(R Z6876 u52 52),(R Z2795 u22 22),(R Z2795 u22 22)⟩,⟨Z3854,Z7704,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R Z7747 u28 28),(R u65 Z22 65)⟩,⟨(R u20 Z971 20),(R (R (R Z5255 u22 22) u86 86) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2046,(R Z5661 u100 100),Z2046,Z2046⟩,⟨Z2856,Z6927,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z320 71),Z4340,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5426 u93 93),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R Z2240 u108 108),Z5735,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u57 Z3034 57),(R Z7118 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z519,(R (R Z4773 u22 22) u86 86),Z519,Z519⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5506,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2458,Z5829,Z2458,Z2458⟩,⟨Z3390,Z7398,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z722 7),Z4882,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1871,(R Z5584 u93 93),Z1871,Z1871⟩,⟨Z2657,Z6764,Z2657,Z2657⟩,⟨Z3733,(R Z7586 u52 52),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4010,(R Z7780 u52 52),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R (R Z5271 u22 22) u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2079 u100 100),(R Z5677 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2878,Z6983,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z339 7),(R Z4438 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1376,(R Z5444 u100 100),Z1376,Z1376⟩,⟨(R (R Z2344 u110 110) u125 125),Z5754,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7157,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z557,Z4807,Z557,Z557⟩,⟨Z1706,(R (R Z5524 u93 93) u100 100),Z1706,Z1706⟩,⟨(R u57 Z2521 57),Z5858,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,(R Z7450 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z761 14),Z4903,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨Z1921,(R Z5600 u96 96),Z1921,Z1921⟩,⟨(R (R Z2716 u84 84) u100 100),Z6811,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3778,(R (R Z7627 u44 44) u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4200 u22 22) u86 86) u93 93),(R Z7815 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5287 u22 22) u86 86),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z5693 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2936 57),(R (R Z7027 u44 44) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z387,Z4552,Z387,Z387⟩,⟨Z1430,Z5462,Z1430,Z1430⟩,⟨Z2403,Z5774,Z2403,Z2403⟩,⟨Z3211,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z596 u108 108),(R Z4830 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1756,(R Z5542 u93 93),Z1756,Z1756⟩,⟨(R Z2582 u52 52),(R Z6411 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3610,(R (R Z7483 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨Z811,(R (R (R (R Z5223 u22 22) u86 86) u93 93) u100 100),Z811,Z811⟩,⟨Z1963,(R Z5623 u96 96),Z1963,Z1963⟩,⟨Z2761,Z6848,Z2761,Z2761⟩,⟨Z3824,(R Z7688 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4235 u22 22) u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1235,(R (R Z5305 u22 22) u86 86),Z1235,Z1235⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5710,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2962 121),Z7068,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z447 14),Z4654,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1560,Z5482,Z1560,Z1560⟩,⟨Z2433,Z5794,Z2433,Z2433⟩,⟨Z3323,Z7302,Z3323,Z3323⟩⟩,⟨⟨(R u14 Z654 14),Z4858,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1791,(R Z5565 u93 93),Z1791,Z1791⟩,⟨(R Z2634 u52 52),Z6715,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3656,(R Z7530 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u20 Z880 20),(R (R (R Z5239 u22 22) u86 86) u96 96),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u71 Z2007 71),(R Z5641 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2828,(R Z6883 u52 52),Z2828,Z2828⟩,⟨Z3861,(R (R Z7723 u44 44) u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3895,(R (R Z7757 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5259 u22 22) u86 86),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2052,(R Z5665 u100 100),Z2052,Z2052⟩,⟨Z2862,Z6934,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z325 71),Z4361,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,(R (R Z5431 u96 96) u100 100),Z1341,Z1341⟩,⟨Z2306,Z5740,Z2306,Z2306⟩,⟨(R u121 Z3048 121),(R Z7128 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z531,(R (R Z4777 u22 22) u86 86),Z531,Z531⟩,⟨(R u1 Z1663 1),(R (R Z5510 u93 93) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z5833,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3428,Z7411,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),Z4886,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1893,(R (R Z5588 u96 96) u100 100),Z1893,Z1893⟩,⟨Z2661,Z6780,Z2661,Z2661⟩,⟨Z3739,(R Z7592 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4024,(R (R Z7791 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z5275 u22 22) u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),(R Z5681 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2900 u52 52) u64 64),(R Z6993 u28 28),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4473 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1381,(R Z5448 u100 100),Z1381,Z1381⟩,⟨(R u62 Z2351 62),Z5760,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7179,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z573,Z4812,Z573,Z573⟩,⟨Z1723,(R (R Z5528 u93 93) u100 100),Z1723,Z1723⟩,⟨(R u121 Z2541 121),Z5864,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3525,Z7455,Z3525,Z3525⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5211 u22 22) u86 86),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1926,(R Z5606 u96 96),Z1926,Z1926⟩,⟨Z2720,Z6820,Z2720,Z2720⟩,⟨Z3786,Z7634,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4208 u22 22) u86 86) u100 100),(R (R Z7827 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R (R Z5291 u22 22) u86 86),Z1182,Z1182⟩,⟨Z2145,(R Z5697 u100 100),Z2145,Z2145⟩,⟨(R u57 Z2940 57),(R Z7043 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4578,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1459,Z5466,Z1459,Z1459⟩,⟨Z2409,Z5778,Z2409,Z2409⟩,⟨(R Z3234 u64 64),(R Z7270 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4835 u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1760 u100 100),(R Z5546 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2589,Z6513,Z2589,Z2589⟩,⟨Z3615,(R (R Z7497 u44 44) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5627 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6854 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3830,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4241 u22 22) u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5309 u22 22) u86 86),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2210 u44 44),Z5714,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7073,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z470,Z4702,Z470,Z470⟩,⟨Z1574,Z5487,Z1574,Z1574⟩,⟨Z2439,Z5806,Z2439,Z2439⟩,⟨Z3335,Z7344,Z3335,Z3335⟩⟩,⟨⟨(R u14 Z665 14),Z4864,(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R Z1813 u100 100),(R Z5571 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2642,(R Z6729 u52 52),Z2642,Z2642⟩,⟨Z3677,Z7538,Z3677,Z3677⟩⟩,⟨⟨Z917,(R (R (R Z5243 u22 22) u86 86) u96 96),Z917,Z917⟩,⟨(R u71 Z2016 71),(R Z5648 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2839,(R Z6891 u28 28),Z2839,Z2839⟩,⟨Z3866,(R (R Z7729 u44 44) u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3983 u22 22) u86 86),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u65 Z31 65)⟩,⟨Z1041,(R (R Z5263 u22 22) u86 86),Z1041,Z1041⟩,⟨Z2059,(R Z5669 u100 100),Z2059,Z2059⟩,⟨Z2866,Z6939,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z329 71),(R Z4396 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5435 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,Z5745,Z2318,Z2318⟩,⟨(R u121 Z3058 121),Z7137,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z541,(R (R Z4781 u22 22) u86 86),Z541,Z541⟩,⟨(R u65 Z1692 65),(R (R Z5514 u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5837,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3439,(R (R Z7430 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z745 71),Z4894,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1902,(R (R Z5592 u96 96) u100 100),Z1902,Z1902⟩,⟨Z2665,Z6788,Z2665,Z2665⟩,⟨Z3757,(R (R Z7601 u44 44) u108 108),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R Z7801 u52 52),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R (R Z5279 u22 22) u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),(R Z5685 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2914,(R (R Z6999 u28 28) u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z364 71),(R Z4501 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,(R Z5452 u100 100),Z1388,Z1388⟩,⟨(R u62 Z2360 62),Z5765,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7198 u44 44) u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z578,(R Z4822 u93 93),Z578,Z578⟩,⟨Z1729,(R Z5532 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z5871,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3577,(R Z7466 u52 52),Z3577,Z3577⟩⟩,⟨⟨Z778,(R (R Z5215 u22 22) u86 86),Z778,Z778⟩,⟨Z1937,(R Z5610 u96 96),Z1937,Z1937⟩,⟨Z2729,(R Z6837 u52 52),Z2729,Z2729⟩,⟨Z3792,(R (R Z7656 u44 44) u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4215 u22 22) u86 86),(R (R (R Z7838 u44 44) u52 52) u108 108),(R u20 Z161 20)⟩,⟨(R u20 Z1200 20),(R (R Z5295 u22 22) u86 86),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2160 u44 44),(R Z5701 u100 100),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u57 Z2945 57),Z7055,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4614,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1470 u30 30),Z5471,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2415,Z5782,Z2415,Z2415⟩,⟨Z3257,(R (R Z7289 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨Z618,(R Z4840 u100 100),Z618,Z618⟩,⟨(R Z1764 u100 100),(R Z5550 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6543 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3619,Z7515,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1984 7),(R Z5633 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2780 62),(R (R Z6865 u44 44) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3837,Z7699,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z4245 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u121 Z1277 121),(R (R Z5418 u93 93) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z5723,Z2230,Z2230⟩,⟨(R u57 Z3020 57),(R (R Z7078 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u90 Z482 90),Z4716,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1598,Z5496,Z1598,Z1598⟩,⟨Z2446,Z5814,Z2446,Z2446⟩,⟨Z3351,(R (R (R Z7358 u28 28) u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),Z4868,(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1817,(R Z5576 u93 93),Z1817,Z1817⟩,⟨Z2646,Z6739,Z2646,Z2646⟩,⟨Z3708,(R (R Z7561 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z954,(R (R (R Z5247 u22 22) u86 86) u100 100),Z954,Z954⟩,⟨(R u71 Z2022 71),(R Z5653 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2848,Z6901,Z2848,Z2848⟩,⟨Z3875,(R Z7736 u28 28),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5252 u22 22) u86 86) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2041,(R Z5658 u100 100),Z2041,Z2041⟩,⟨Z2853,Z6923,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z317 7),(R Z4316 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5423 u93 93),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R Z2237 u108 108),Z5730,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u57 Z3031 57),Z7098,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,(R (R (R Z4770 u22 22) u86 86) u93 93),Z514,Z514⟩,⟨(R Z1604 u96 96),Z5502,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2452,Z5823,Z2452,Z2452⟩,⟨Z3385,(R Z7375 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z714 7),Z4876,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5581 u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2652,(R (R Z6760 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3716,Z7579,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3998 u96 96),(R Z7774 u52 52),(R u1 Z36 1)⟩,⟨(R Z1072 u86 86),(R (R Z5268 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2076,(R Z5674 u100 100),Z2076,Z2076⟩,⟨Z2874,(R Z6961 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z334,(R (R Z4422 u96 96) u100 100),Z334,Z334⟩,⟨Z1373,(R Z5441 u96 96),Z1373,Z1373⟩,⟨Z2336,Z5751,Z2336,Z2336⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z7148 u44 44) u108 108),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z547,(R Z4801 u100 100),Z547,Z547⟩,⟨(R u65 Z1701 65),(R (R Z5521 u93 93) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z5852,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3458,(R Z7445 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z754,Z4899,Z754,Z754⟩,⟨Z1914,(R (R Z5597 u96 96) u100 100),Z1914,Z1914⟩,⟨(R Z2713 u100 100),(R (R Z6802 u44 44) u108 108),(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3763,(R (R Z7614 u44 44) u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4196 u22 22) u86 86),(R (R Z7812 u44 44) u108 108),Z87⟩,⟨(R u71 Z1167 71),(R (R Z5284 u22 22) u86 86),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R Z5690 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2928 u118 118) u128 128),(R (R Z7012 u44 44) u108 108),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4524,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,Z5457,Z1393,Z1393⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5770,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R u62 Z3188 62),(R (R Z7244 u44 44) u108 108),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z593,(R Z4827 u96 96),Z593,Z593⟩,⟨Z1744,(R Z5539 u93 93),Z1744,Z1744⟩,⟨Z2566,Z6313,Z2566,Z2566⟩,⟨Z3594,(R (R Z7479 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5220 u22 22) u86 86),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1951,(R Z5616 u96 96),Z1951,Z1951⟩,⟨Z2744,(R (R (R Z6844 u28 28) u44 44) u108 108),Z2744,Z2744⟩,⟨Z3810,(R (R Z7682 u44 44) u108 108),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4227 u22 22) u86 86),(R (R (R Z7849 u44 44) u52 52) u108 108),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5301 u22 22) u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5706 u100 100),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u121 Z2956 121),Z7061,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4636,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1555,Z5479,Z1555,Z1555⟩,⟨Z2430,Z5787,Z2430,Z2430⟩,⟨(R Z3263 u125 125),Z7298,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z4847 u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1773,(R Z5560 u93 93),Z1773,Z1773⟩,⟨Z2613,Z6597,Z2613,Z2613⟩,⟨Z3647,(R Z7526 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z859,(R (R (R Z5236 u22 22) u86 86) u96 96),Z859,Z859⟩,⟨(R u7 Z1995 7),(R Z5638 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2825,(R (R Z6878 u44 44) u108 108),Z2825,Z2825⟩,⟨Z3858,(R (R Z7708 u44 44) u108 108),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R Z7749 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z973 20),(R (R (R Z5256 u22 22) u86 86) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2047,(R Z5662 u100 100),Z2047,Z2047⟩,⟨Z2858,(R (R Z6928 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z321 71),Z4342,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u90 Z1328 90),(R Z5428 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2241,Z5736,Z2241,Z2241⟩,⟨(R u121 Z3045 121),Z7119,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z522,(R (R Z4774 u22 22) u86 86),Z522,Z522⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5507,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,Z5830,Z2463,Z2463⟩,⟨Z3424,Z7400,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),Z4883,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1873,(R Z5585 u93 93),Z1873,Z1873⟩,⟨Z2658,(R Z6769 u28 28),Z2658,Z2658⟩,⟨Z3735,(R Z7588 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4012,(R (R Z7783 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R (R Z5272 u22 22) u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u100 100),(R Z5678 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2888,(R (R Z6988 u44 44) u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R Z4440 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1377,(R Z5445 u100 100),Z1377,Z1377⟩,⟨(R (R Z2345 u110 110) u125 125),Z5756,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3106,(R (R Z7163 u44 44) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4808,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1712,(R (R Z5525 u93 93) u100 100),Z1712,Z1712⟩,⟨(R u57 Z2522 57),Z5860,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3521,(R (R Z7451 u28 28) u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z762 14),(R (R (R Z5208 u22 22) u86 86) u93 93),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1922,(R Z5601 u96 96),Z1922,Z1922⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z6814 u44 44) u108 108),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3780,(R (R (R Z7628 u44 44) u52 52) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4203 u22 22) u86 86) u96 96),(R Z7817 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z5288 u22 22) u86 86),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z5694 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2937 57),(R (R Z7031 u44 44) u108 108),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4556,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1436 90),Z5463,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2404,Z5775,Z2404,Z2404⟩,⟨Z3231,(R (R Z7255 u28 28) u52 52),Z3231,Z3231⟩⟩,⟨⟨(R Z597 u108 108),(R Z4832 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1757,(R Z5543 u93 93),Z1757,Z1757⟩,⟨(R Z2584 u52 52),(R Z6493 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3611,(R (R (R Z7484 u44 44) u52 52) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5624 u96 96),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6850,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3825,(R Z7689 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4237 u22 22) u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5306 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2189,Z5711,Z2189,Z2189⟩,⟨(R u121 Z2963 121),Z7069,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u14 Z453 14),Z4668,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1562,Z5484,Z1562,Z1562⟩,⟨Z2434,Z5800,Z2434,Z2434⟩,⟨Z3327,(R (R Z7303 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u14 Z656 14),Z4861,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1802,(R Z5566 u93 93),Z1802,Z1802⟩,⟨(R Z2635 u52 52),Z6716,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3658,Z7531,Z3658,Z3658⟩⟩,⟨⟨(R u90 Z899 90),(R (R (R Z5240 u22 22) u86 86) u96 96),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2010 71),(R Z5642 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2829,Z6887,Z2829,Z2829⟩,⟨Z3862,(R Z7725 u52 52),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3939,(R (R (R Z7759 u28 28) u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z5260 u22 22) u86 86),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2053,(R Z5666 u100 100),Z2053,Z2053⟩,⟨Z2863,(R Z6936 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z326 71),Z4364,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1355,(R Z5432 u96 96),Z1355,Z1355⟩,⟨Z2308,Z5741,Z2308,Z2308⟩,⟨(R u121 Z3055 121),(R Z7132 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z535,(R (R Z4778 u22 22) u86 86),Z535,Z535⟩,⟨(R u1 Z1672 1),(R (R Z5511 u93 93) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5834,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3430,Z7412,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),Z4887,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1898,(R (R Z5589 u96 96) u100 100),Z1898,Z1898⟩,⟨Z2662,Z6782,Z2662,Z2662⟩,⟨Z3741,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4028,(R (R (R Z7792 u44 44) u52 52) u108 108),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R (R Z5276 u22 22) u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),(R Z5682 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6994 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4475 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1384,(R Z5449 u100 100),Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z5761,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7186 u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z574,(R (R Z4813 u93 93) u96 96),Z574,Z574⟩,⟨Z1724,(R (R Z5529 u93 93) u100 100),Z1724,Z1724⟩,⟨(R u121 Z2542 121),Z5866,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z7456,Z3572,Z3572⟩⟩,⟨⟨(R u14 Z772 14),(R (R Z5212 u22 22) u86 86),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1928,(R Z5607 u96 96),Z1928,Z1928⟩,⟨Z2722,(R Z6829 u28 28),Z2722,Z2722⟩,⟨Z3787,(R (R Z7639 u44 44) u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4209 u22 22) u86 86),(R (R (R Z7828 u44 44) u52 52) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z1187 20),(R (R Z5292 u22 22) u86 86),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2154,(R Z5698 u100 100),Z2154,Z2154⟩,⟨(R u57 Z2941 57),(R (R Z7049 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4584,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5467,Z1461,Z1461⟩,⟨Z2411,Z5779,Z2411,Z2411⟩,⟨Z3254,(R (R Z7274 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u14 Z605 14),(R Z4836 u96 96),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R Z1761 u100 100),(R Z5547 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2590,(R Z6527 u52 52),Z2590,Z2590⟩,⟨Z3616,(R Z7499 u52 52),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5630 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R Z2771 u125 125),Z6855,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3832,(R (R Z7695 u28 28) u52 52),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4242 u22 22) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5310 u22 22) u86 86),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2213 u44 44),Z5715,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7074,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4704,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1578,Z5492,Z1578,Z1578⟩,⟨Z2441,Z5809,Z2441,Z2441⟩,⟨Z3337,(R Z7351 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u14 Z667 14),Z4865,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R Z1814 u100 100),(R Z5573 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2643,Z6732,Z2643,Z2643⟩,⟨Z3689,(R (R Z7542 u44 44) u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u20 Z919 20),(R (R (R Z5244 u22 22) u86 86) u96 96),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2018 71),(R Z5650 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2840,Z6892,Z2840,Z2840⟩,⟨Z3868,(R Z7732 u52 52),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3984 u22 22) u86 86),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R Z1044 u22 22),(R (R Z5264 u22 22) u86 86),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2064,(R Z5670 u100 100),Z2064,Z2064⟩,⟨Z2868,Z6941,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z330 71),(R Z4408 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),(R Z5436 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,Z5746,Z2319,Z2319⟩,⟨(R u121 Z3059 121),Z7138,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z543,(R (R Z4782 u22 22) u86 86),Z543,Z543⟩,⟨(R u65 Z1694 65),(R (R Z5515 u93 93) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5841,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3451,Z7435,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),Z4895,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1903,(R (R Z5593 u96 96) u100 100),Z1903,Z1903⟩,⟨Z2693,(R (R Z6789 u44 44) u108 108),Z2693,Z2693⟩,⟨Z3758,(R Z7603 u52 52),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4042,(R (R Z7804 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),(R (R Z5280 u22 22) u86 86),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),(R Z5686 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2923,Z7001,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z365 71),(R Z4503 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,(R Z5453 u100 100),Z1389,Z1389⟩,⟨(R u62 Z2362 62),Z5766,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7200 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z580,(R Z4823 u93 93),Z580,Z580⟩,⟨Z1731,(R Z5534 u93 93),Z1731,Z1731⟩,⟨(R u121 Z2550 121),Z5872,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,(R (R Z7470 u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨Z791,(R (R Z5216 u22 22) u86 86),Z791,Z791⟩,⟨Z1942,(R Z5611 u96 96),Z1942,Z1942⟩,⟨Z2735,(R Z6839 u28 28),Z2735,Z2735⟩,⟨Z3801,Z7659,Z3801,Z3801⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4216 u22 22) u86 86),(R (R Z7839 u44 44) u108 108),Z163⟩,⟨(R u20 Z1201 20),(R (R Z5296 u22 22) u86 86),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2161,(R Z5702 u100 100),Z2161,Z2161⟩,⟨(R u57 Z2946 57),Z7056,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4616,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1471 u30 30),Z5472,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2423,Z5783,Z2423,Z2423⟩,⟨(R (R Z3258 u125 125) u128 128),Z7293,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z638,(R Z4841 u100 100),Z638,Z638⟩,⟨Z1765,(R Z5555 u93 93),Z1765,Z1765⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z6561 u28 28) u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3620,(R (R Z7518 u44 44) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5232 u22 22) u86 86) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1986 7),(R Z5634 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2783 62),(R Z6867 u52 52),(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3839,(R (R Z7701 u44 44) u108 108),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4247 u22 22) u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5419 u93 93) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2232,Z5724,Z2232,Z2232⟩,⟨(R u57 Z3021 57),(R Z7080 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 Z486 90),Z4722,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1600 u93 93) u96 96),Z5497,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2448,Z5816,Z2448,Z2448⟩,⟨Z3372,(R (R Z7360 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4869,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1819,(R Z5577 u93 93),Z1819,Z1819⟩,⟨Z2647,(R (R Z6744 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3710,(R (R (R Z7562 u44 44) u52 52) u108 108),Z3710,Z3710⟩⟩,⟨⟨Z958,(R (R (R Z5248 u22 22) u86 86) u100 100),Z958,Z958⟩,⟨(R u71 Z2023 71),(R Z5654 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2849,Z6918,Z2849,Z2849⟩,⟨Z3876,(R (R (R Z7737 u28 28) u44 44) u108 108),Z3876,Z3876⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7745 u28 28),(R u65 Z20 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5253 u22 22) u86 86) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2042,(R Z5659 u100 100),Z2042,Z2042⟩,⟨Z2854,Z6924,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z318 71),(R Z4318 u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u90 Z1322 90),(R Z5424 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2238 u108 108),Z5731,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3032 57),(R (R Z7103 u44 44) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z515,(R (R (R Z4771 u22 22) u86 86) u96 96),Z515,Z515⟩,⟨(R Z1605 u93 93),Z5503,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2453,Z5824,Z2453,Z2453⟩,⟨Z3386,(R (R Z7392 u44 44) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z716 7),Z4877,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5582 u93 93),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2655,Z6761,Z2655,Z2655⟩,⟨Z3719,Z7581,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4002 u100 100),(R (R Z7778 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5269 u22 22) u86 86),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R Z2077 u100 100),(R Z5675 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2876,(R Z6969 u52 52),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4424 u96 96) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,(R Z5442 u96 96),Z1374,Z1374⟩,⟨Z2339,Z5752,Z2339,Z2339⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7150 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z548,Z4802,Z548,Z548⟩,⟨(R u65 Z1703 65),(R (R Z5522 u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2512 57),Z5855,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3512,(R Z7446 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z758,Z4901,Z758,Z758⟩,⟨Z1919,(R Z5598 u96 96),Z1919,Z1919⟩,⟨(R Z2714 u84 84),(R Z6804 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3775,(R Z7616 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4197 u22 22) u86 86) u93 93),(R (R (R Z7813 u44 44) u52 52) u108 108),Z88⟩,⟨(R u71 Z1169 71),(R (R Z5285 u22 22) u86 86),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),(R Z5691 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z7014 u52 52),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),Z4528,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1423 90),Z5458,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2401,Z5771,Z2401,Z2401⟩,⟨(R u62 Z3191 62),(R Z7246 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4828 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1746,(R Z5540 u93 93),Z1746,Z1746⟩,⟨Z2579,(R (R Z6333 u44 44) u108 108),Z2579,Z2579⟩,⟨Z3595,Z7480,Z3595,Z3595⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5221 u22 22) u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1954,(R Z5617 u96 96),Z1954,Z1954⟩,⟨Z2757,(R (R Z6846 u28 28) u52 52),Z2757,Z2757⟩,⟨Z3817,(R (R (R Z7683 u44 44) u52 52) u108 108),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4232 u22 22) u86 86),(R (R (R Z7851 u44 44) u52 52) u108 108),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5302 u22 22) u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5707 u100 100),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u121 Z2957 121),Z7063,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z436,Z4638,Z436,Z436⟩,⟨Z1556,Z5480,Z1556,Z1556⟩,⟨Z2431,Z5788,Z2431,Z2431⟩,⟨Z3319,Z7299,Z3319,Z3319⟩⟩,⟨⟨(R Z651 u93 93),Z4853,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1788,(R Z5563 u93 93),Z1788,Z1788⟩,⟨Z2630,(R (R (R Z6695 u44 44) u52 52) u108 108),Z2630,Z2630⟩,⟨Z3649,(R (R (R Z7527 u28 28) u44 44) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z864,(R (R (R Z5237 u22 22) u86 86) u96 96),Z864,Z864⟩,⟨(R u7 Z1996 7),(R Z5639 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2826,(R (R (R Z6879 u44 44) u52 52) u108 108),Z2826,Z2826⟩,⟨Z3859,(R (R Z7714 u44 44) u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5257 u22 22) u86 86) u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2048,(R Z5663 u100 100),Z2048,Z2048⟩,⟨Z2859,Z6932,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z322 71),Z4350,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z5429 u93 93),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨Z2295,Z5737,Z2295,Z2295⟩,⟨(R u121 Z3046 121),(R (R Z7124 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z525,(R (R Z4775 u22 22) u86 86),Z525,Z525⟩,⟨(R (R Z1630 u30 30) u64 64),Z5508,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5831,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3425,(R (R Z7407 u44 44) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),Z4884,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R Z5586 u93 93),Z1879,Z1879⟩,⟨Z2659,(R (R Z6775 u44 44) u108 108),Z2659,Z2659⟩,⟨Z3737,(R Z7589 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4014,(R (R Z7787 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u7 Z1139 7),(R (R Z5273 u22 22) u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u100 100),(R Z5679 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2894,(R Z6990 u52 52),Z2894,Z2894⟩⟩,⟨⟨(R u7 Z342 7),(R Z4464 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,(R Z5446 u100 100),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z5758,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z7168 u44 44) u52 52) u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4810,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1718,(R (R Z5526 u93 93) u100 100),Z1718,Z1718⟩,⟨(R u121 Z2535 121),Z5862,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3522,Z7453,Z3522,Z3522⟩⟩,⟨⟨(R u14 Z769 14),(R (R (R Z5209 u22 22) u86 86) u96 96),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1923,(R Z5602 u96 96),Z1923,Z1923⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6816 u52 52),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3782,(R Z7632 u52 52),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4204 u22 22) u86 86) u96 96),(R (R Z7823 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5289 u22 22) u86 86),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z5695 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2938 57),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4564,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5464,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2405,Z5776,Z2405,Z2405⟩,⟨(R Z3232 u64 64),(R (R Z7261 u44 44) u108 108),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4833 u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1758,(R Z5544 u93 93),Z1758,Z1758⟩,⟨Z2585,(R Z6495 u28 28),Z2585,Z2585⟩,⟨Z3613,(R Z7491 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1973 u118 118),(R Z5625 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6852 u44 44) u108 108),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3827,(R Z7690 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4239 u22 22) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1250 57),(R (R Z5307 u22 22) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2200,Z5712,Z2200,Z2200⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7070,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u14 Z458 14),Z4698,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1566,Z5485,Z1566,Z1566⟩,⟨Z2435,Z5802,Z2435,Z2435⟩,⟨Z3328,(R Z7310 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u14 Z657 14),Z4862,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1805,(R Z5569 u93 93),Z1805,Z1805⟩,⟨(R Z2637 u52 52),(R Z6721 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3670,(R (R Z7535 u44 44) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u90 Z910 90),(R (R (R Z5241 u22 22) u86 86) u96 96),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2012 71),(R Z5645 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2830,Z6888,Z2830,Z2830⟩,⟨Z3863,(R (R Z7727 u44 44) u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3955,(R (R Z7761 u28 28) u52 52),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5261 u22 22) u86 86),Z1023,Z1023⟩,⟨Z2054,(R Z5667 u100 100),Z2054,Z2054⟩,⟨Z2864,Z6937,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z327 71),Z4365,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z5433 u96 96),Z1358,Z1358⟩,⟨Z2310,Z5742,Z2310,Z2310⟩,⟨(R u121 Z3056 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z538,(R (R Z4779 u22 22) u86 86),Z538,Z538⟩,⟨(R u1 Z1678 1),(R (R Z5512 u93 93) u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2489,Z5835,Z2489,Z2489⟩,⟨Z3434,(R (R Z7419 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z740 71),Z4888,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1899,(R (R Z5590 u96 96) u100 100),Z1899,Z1899⟩,⟨Z2663,(R Z6783 u28 28),Z2663,Z2663⟩,⟨Z3754,(R (R Z7595 u28 28) u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4030,(R (R Z7793 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5277 u22 22) u86 86),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),(R Z5683 u100 100),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2910,(R Z6996 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z362 71),(R Z4486 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1386,(R Z5450 u100 100),Z1386,Z1386⟩,⟨(R u62 Z2356 62),Z5762,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7192 u28 28),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z575,(R (R Z4814 u93 93) u100 100),Z575,Z575⟩,⟨Z1726,(R (R Z5530 u93 93) u100 100),Z1726,Z1726⟩,⟨(R u121 Z2544 121),Z5868,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3574,(R (R Z7457 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u14 Z774 14),(R (R Z5213 u22 22) u86 86),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1930,(R Z5608 u96 96),Z1930,Z1930⟩,⟨Z2723,Z6830,Z2723,Z2723⟩,⟨Z3789,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4211 u22 22) u86 86),(R (R Z7833 u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z1189 20),(R (R Z5293 u22 22) u86 86),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2157 u44 44),(R Z5699 u100 100),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z2942 57),(R Z7051 u52 52),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4594,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z5468,Z1464,Z1464⟩,⟨Z2412,Z5780,Z2412,Z2412⟩,⟨Z3255,(R (R Z7283 u44 44) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u14 Z609 14),(R Z4837 u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R Z1762 u100 100),(R Z5548 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2596,(R Z6533 u28 28),Z2596,Z2596⟩,⟨Z3617,(R Z7502 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,(R Z5631 u96 96),Z1977,Z1977⟩,⟨(R u62 Z2774 62),(R (R Z6859 u44 44) u108 108),(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3833,(R Z7696 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4243 u22 22) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5311 u22 22) u86 86),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2226,Z5716,Z2226,Z2226⟩,⟨Z3018,Z7075,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z480 90),Z4710,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1579,Z5493,Z1579,Z1579⟩,⟨Z2443,Z5810,Z2443,Z2443⟩,⟨Z3339,(R Z7353 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z4866,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R Z1815 u100 100),(R Z5574 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2644,Z6733,Z2644,Z2644⟩,⟨Z3696,(R (R Z7548 u44 44) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u20 Z924 20),(R (R (R Z5245 u22 22) u86 86) u96 96),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2019 71),(R Z5651 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2842,Z6894,Z2842,Z2842⟩,⟨Z3873,(R Z7733 u28 28),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3990,(R (R Z7766 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R Z1046 u22 22),(R (R Z5265 u22 22) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2070,(R Z5671 u100 100),Z2070,Z2070⟩,⟨Z2869,(R (R Z6942 u44 44) u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z331 71),(R Z4410 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z5437 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2320,Z5747,Z2320,Z2320⟩,⟨(R u121 Z3060 121),(R (R Z7141 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z544,(R (R Z4783 u22 22) u86 86),Z544,Z544⟩,⟨(R u65 Z1695 65),(R (R Z5516 u93 93) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5845,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3452,(R (R Z7440 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),Z4896,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1905,(R (R Z5594 u96 96) u100 100),Z1905,Z1905⟩,⟨Z2694,(R Z6791 u52 52),Z2694,Z2694⟩,⟨Z3759,Z7604,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4044,(R Z7806 u52 52),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R (R Z5281 u22 22) u86 86),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R Z5687 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7002,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4504 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,Z5454,Z1390,Z1390⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5767,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7211 u44 44) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z583,(R Z4824 u93 93),Z583,Z583⟩,⟨Z1732,(R Z5535 u93 93),Z1732,Z1732⟩,⟨(R u121 Z2551 121),Z5993,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z7471,Z3589,Z3589⟩⟩,⟨⟨Z802,(R (R Z5217 u22 22) u86 86),Z802,Z802⟩,⟨Z1943,(R Z5612 u96 96),Z1943,Z1943⟩,⟨Z2740,(R Z6840 u28 28),Z2740,Z2740⟩,⟨Z3803,(R (R Z7663 u44 44) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4220 u22 22) u86 86),(R (R Z7843 u44 44) u108 108),(R Z188 u84 84)⟩,⟨Z1202,(R (R Z5297 u22 22) u86 86),Z1202,Z1202⟩,⟨(R Z2162 u44 44),(R Z5703 u100 100),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z2947 57),(R Z7058 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4624,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1472 u30 30),Z5473,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2426,Z5784,Z2426,Z2426⟩,⟨(R (R Z3259 u125 125) u128 128),Z7294,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z4842 u100 100),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1768,(R Z5557 u93 93),Z1768,Z1768⟩,⟨(R Z2610 u122 122),(R (R Z6563 u28 28) u52 52),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3632,(R Z7520 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5233 u22 22) u86 86) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1987 7),(R Z5635 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z2786 62),(R (R Z6870 u44 44) u108 108),(R u62 Z2786 62),(R u62 Z2786 62)⟩,⟨Z3840,Z7702,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z295 u78 78),(R (R Z4248 u22 22) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1316 90),(R Z5420 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2233,Z5725,Z2233,Z2233⟩,⟨(R u57 Z3022 57),Z7086,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4726,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1601 u93 93) u96 96),Z5498,(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨Z2449,Z5817,Z2449,Z2449⟩,⟨Z3380,Z7363,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z707 7),Z4872,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,(R Z5578 u93 93),Z1822,Z1822⟩,⟨Z2648,(R Z6746 u52 52),Z2648,Z2648⟩,⟨Z3712,(R (R Z7563 u44 44) u108 108),Z3712,Z3712⟩⟩,⟨⟨Z961,(R (R (R Z5249 u22 22) u86 86) u100 100),Z961,Z961⟩,⟨Z2030,(R Z5655 u100 100),Z2030,Z2030⟩,⟨Z2850,Z6919,Z2850,Z2850⟩,⟨Z3877,(R (R Z7739 u28 28) u52 52),Z3877,Z3877⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R (R Z7746 u28 28) u52 52),(R u65 Z21 65)⟩,⟨Z969,(R (R (R Z5254 u22 22) u86 86) u100 100),Z969,Z969⟩,⟨Z2044,(R Z5660 u100 100),Z2044,Z2044⟩,⟨Z2855,Z6925,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z319 71),(R Z4322 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z5425 u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R Z2239 u108 108),Z5732,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u57 Z3033 57),(R Z7105 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z518,(R (R (R Z4772 u22 22) u86 86) u100 100),Z518,Z518⟩,⟨Z1614,Z5504,Z1614,Z1614⟩,⟨Z2454,Z5826,Z2454,Z2454⟩,⟨Z3388,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z719 7),Z4881,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5583 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2656,(R Z6762 u52 52),Z2656,Z2656⟩,⟨Z3722,(R (R Z7584 u44 44) u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4006,Z7779,(R u1 Z38 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5270 u22 22) u86 86),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z2078 u100 100),(R Z5676 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2877,(R Z6982 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z338 7),(R Z4434 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z5443 u100 100),Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),Z5753,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7154 u44 44) u108 108),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z551,Z4803,Z551,Z551⟩,⟨(R u65 Z1704 65),(R (R Z5523 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z5857,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3515,Z3515⟩⟩,⟨⟨(R u14 Z759 14),Z4902,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1920,(R Z5599 u96 96),Z1920,Z1920⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z6808 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3776,(R (R Z7623 u44 44) u108 108),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4199 u22 22) u86 86) u93 93),(R (R Z7814 u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5286 u22 22) u86 86),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),(R Z5692 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2933 57),(R (R Z7018 u44 44) u108 108),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z386,Z4542,Z386,Z386⟩,⟨(R u90 Z1424 90),Z5459,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2402,Z5772,Z2402,Z2402⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7248 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4829 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1755,(R Z5541 u93 93),Z1755,Z1755⟩,⟨(R Z2581 u52 52),Z6345,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3596,Z7482,Z3596,Z3596⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1957,(R Z5619 u96 96),Z1957,Z1957⟩,⟨Z2758,(R Z6847 u28 28),Z2758,Z2758⟩,⟨Z3823,(R (R Z7684 u44 44) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4233 u22 22) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5304 u22 22) u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5709,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),(R (R Z7064 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4644,Z440,Z440⟩,⟨Z1557,Z5481,Z1557,Z1557⟩,⟨Z2432,Z5792,Z2432,Z2432⟩,⟨Z3321,Z7300,Z3321,Z3321⟩⟩,⟨⟨(R u14 Z653 14),Z4857,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1790,(R Z5564 u93 93),Z1790,Z1790⟩,⟨Z2632,Z6713,Z2632,Z2632⟩,⟨Z3651,(R (R Z7529 u28 28) u52 52),Z3651,Z3651⟩⟩,⟨⟨(R u20 Z868 20),(R (R (R Z5238 u22 22) u86 86) u96 96),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1997 7),(R Z5640 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2827,(R (R Z6880 u44 44) u108 108),Z2827,Z2827⟩,⟨Z3860,(R Z7716 u52 52),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3886,(R (R Z7752 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u20 Z982 20),(R (R Z5258 u22 22) u86 86),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2050,(R Z5664 u100 100),Z2050,Z2050⟩,⟨Z2860,Z6933,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z324 71),Z4358,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5430 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2299,Z5739,Z2299,Z2299⟩,⟨(R u121 Z3047 121),(R Z7126 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z529,(R (R Z4776 u22 22) u86 86),Z529,Z529⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5509 u93 93) u96 96) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5832,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3427,(R Z7409 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),Z4885,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1885,(R (R Z5587 u96 96) u100 100),Z1885,Z1885⟩,⟨Z2660,Z6779,Z2660,Z2660⟩,⟨Z3738,(R Z7590 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4022,Z7788,(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R (R Z5274 u22 22) u86 86),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5680 u100 100),Z2083,Z2083⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6992 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4472 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1379,(R Z5447 u100 100),Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z5759,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7173,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4811,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1720,(R (R Z5527 u93 93) u100 100),Z1720,Z1720⟩,⟨(R u121 Z2538 121),Z5863,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3524,Z7454,Z3524,Z3524⟩⟩,⟨⟨(R u14 Z770 14),(R (R (R Z5210 u22 22) u86 86) u100 100),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1924,(R Z5603 u96 96),Z1924,Z1924⟩,⟨Z2719,(R Z6819 u28 28),Z2719,Z2719⟩,⟨Z3784,(R Z7633 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4206 u22 22) u86 86) u100 100),(R Z7825 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1177,(R (R Z5290 u22 22) u86 86),Z1177,Z1177⟩,⟨Z2131,(R Z5696 u100 100),Z2131,Z2131⟩,⟨(R u57 Z2939 57),Z7037,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4570,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1458,Z5465,Z1458,Z1458⟩,⟨Z2407,Z5777,Z2407,Z2407⟩,⟨(R Z3233 u64 64),(R (R Z7268 u44 44) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,(R Z4834 u96 96),Z599,Z599⟩,⟨(R Z1759 u100 100),(R Z5545 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2586 u52 52),Z6497,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3614,Z7494,Z3614,Z3614⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5226 u22 22) u86 86) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5626 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6853,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3829,(R Z7692 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4240 u22 22) u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1251 57),(R (R Z5308 u22 22) u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,Z5713,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z469 90),Z4700,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1571,Z5486,Z1571,Z1571⟩,⟨Z2437,Z5805,Z2437,Z2437⟩,⟨Z3333,(R Z7343 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u14 Z663 14),Z4863,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1808,(R Z5570 u93 93),Z1808,Z1808⟩,⟨Z2640,(R (R Z6727 u44 44) u108 108),Z2640,Z2640⟩,⟨Z3675,(R Z7537 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z5242 u22 22) u86 86) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2013 71),(R Z5646 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2836,Z6889,Z2836,Z2836⟩,⟨Z3864,(R (R (R Z7728 u44 44) u52 52) u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3963,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z5262 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2058,(R Z5668 u100 100),Z2058,Z2058⟩,⟨Z2865,Z6938,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4372 u93 93) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1362 u28 28),(R Z5434 u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2316,Z5744,Z2316,Z2316⟩,⟨(R u121 Z3057 121),(R (R Z7135 u28 28) u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z540,(R (R Z4780 u22 22) u86 86),Z540,Z540⟩,⟨(R u65 Z1689 65),(R (R Z5513 u93 93) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5836,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3437,(R Z7421 u52 52),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z742 71),Z4892,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1900,(R (R Z5591 u96 96) u100 100),Z1900,Z1900⟩,⟨Z2664,Z6784,Z2664,Z2664⟩,⟨Z3756,Z7597,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4036,(R (R Z7799 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5278 u22 22) u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z5684 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2911,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z363 71),(R Z4494 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1387,(R Z5451 u100 100),Z1387,Z1387⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5763,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7193,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z577,(R Z4818 u93 93),Z577,Z577⟩,⟨Z1728,(R (R Z5531 u93 93) u100 100),Z1728,Z1728⟩,⟨(R u121 Z2547 121),Z5869,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3575,(R (R Z7464 u44 44) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z777,(R (R Z5214 u22 22) u86 86),Z777,Z777⟩,⟨Z1934,(R Z5609 u96 96),Z1934,Z1934⟩,⟨Z2726,(R (R Z6835 u44 44) u108 108),Z2726,Z2726⟩,⟨Z3791,(R (R Z7650 u28 28) u52 52),Z3791,Z3791⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4212 u22 22) u86 86),(R (R Z7837 u44 44) u108 108),Z141⟩,⟨(R u20 Z1199 20),(R (R Z5294 u22 22) u86 86),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2159 u44 44),(R Z5700 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z2943 57),Z7054,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4610,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1469 u30 30),Z5470,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2413,Z5781,Z2413,Z2413⟩,⟨Z3256,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3256,Z3256⟩⟩,⟨⟨Z615,(R Z4839 u100 100),Z615,Z615⟩,⟨Z1763,(R Z5549 u93 93),Z1763,Z1763⟩,⟨Z2602,(R Z6535 u28 28),Z2602,Z2602⟩,⟨Z3618,(R Z7512 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5230 u22 22) u86 86) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1981 7),(R Z5632 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2777 62),(R Z6861 u52 52),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3835,Z7697,Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4244 u22 22) u86 86),Z247,Z247⟩,⟨(R u121 Z1276 121),(R (R Z5312 u22 22) u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,Z5719,Z2228,Z2228⟩,⟨(R u57 Z3019 57),Z7077,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z481,Z4712,Z481,Z481⟩,⟨Z1597,Z5494,Z1597,Z1597⟩,⟨Z2444,Z5812,Z2444,Z2444⟩,⟨Z3341,(R Z7356 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),Z4867,(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨(R Z1816 u100 100),(R Z5575 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2645,(R Z6738 u28 28),Z2645,Z2645⟩,⟨Z3707,(R (R Z7557 u44 44) u108 108),Z3707,Z3707⟩⟩,⟨⟨(R u20 Z926 20),(R (R (R Z5246 u22 22) u86 86) u96 96),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2021 71),(R Z5652 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2843,(R (R Z6897 u44 44) u108 108),Z2843,Z2843⟩,⟨Z3874,(R Z7734 u28 28),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3992,(R (R Z7768 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z1062,(R (R Z5266 u22 22) u86 86),Z1062,Z1062⟩,⟨Z2071,(R Z5672 u100 100),Z2071,Z2071⟩,⟨Z2872,Z6945,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z332 71),(R Z4412 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1366 u28 28),(R Z5438 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2332,Z5748,Z2332,Z2332⟩,⟨Z3069,(R Z7143 u52 52),Z3069,Z3069⟩⟩,⟨⟨Z545,(R Z4799 u93 93),Z545,Z545⟩,⟨(R u65 Z1698 65),(R (R Z5518 u93 93) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5848,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3454,(R Z7442 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),Z4897,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1909,(R (R Z5595 u96 96) u100 100),Z1909,Z1909⟩,⟨Z2697,(R Z6796 u28 28),Z2697,Z2697⟩,⟨Z3760,(R (R Z7608 u44 44) u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4193 u22 22) u86 86),(R (R Z7808 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R (R Z5282 u22 22) u86 86),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z5688 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z2926 u118 118) u128 128),(R (R Z7005 u44 44) u108 108),(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4508 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1391,Z5455,Z1391,Z1391⟩,⟨(R u62 Z2365 62),Z5768,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u62 Z3181 62),(R (R Z7223 u44 44) u108 108),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z586,(R Z4825 u93 93),Z586,Z586⟩,⟨Z1735,(R Z5536 u93 93),Z1735,Z1735⟩,⟨Z2556,Z6173,Z2556,Z2556⟩,⟨Z3591,Z7473,Z3591,Z3591⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5218 u22 22) u86 86),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1945,(R Z5613 u96 96),Z1945,Z1945⟩,⟨Z2741,(R Z6841 u28 28),Z2741,Z2741⟩,⟨Z3805,(R Z7665 u52 52),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4223 u22 22) u86 86),(R (R (R Z7844 u44 44) u52 52) u108 108),(R Z189 u100 100)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5299 u22 22) u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2171,(R Z5704 u100 100),Z2171,Z2171⟩,⟨(R u57 Z2948 57),Z7059,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4628,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,Z5475,Z1553,Z1553⟩,⟨Z2428,Z5785,Z2428,Z2428⟩,⟨(R (R Z3260 u125 125) u128 128),Z7295,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4843 u100 100),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1770,(R Z5558 u93 93),Z1770,Z1770⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6567 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3642,(R Z7522 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5234 u22 22) u86 86) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1990 7),(R Z5636 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2789 62),(R (R Z6874 u44 44) u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3841,(R Z7703 u52 52),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4249 u22 22) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u90 Z1317 90),(R Z5421 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2234,Z5726,Z2234,Z2234⟩,⟨(R u57 Z3029 57),(R (R Z7091 u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,Z4732,Z493,Z493⟩,⟨(R (R Z1602 u93 93) u96 96),Z5500,(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2450,Z5820,Z2450,Z2450⟩,⟨Z3382,(R (R Z7366 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z710 7),Z4874,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,(R Z5579 u93 93),Z1825,Z1825⟩,⟨Z2649,Z6751,Z2649,Z2649⟩,⟨Z3713,(R Z7566 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5250 u22 22) u86 86) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2035,(R Z5656 u100 100),Z2035,Z2035⟩,⟨Z2851,Z6920,Z2851,Z2851⟩,⟨Z3878,(R Z7741 u28 28),Z3878,Z3878⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39366 ok39366)
