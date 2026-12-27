import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s24932 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94566053412904) (lf 155653) (lf 155653)) (node (lf 22542605918217) (lf 117656200872022) (lf 22542605918217) (lf 22542605918217)) (node (lf 1053962173263995074) (lf 882780299661443080) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 132507124957360) (lf 1044936275599687736) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1302673) (lf 819749698234925100) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 134699570364428) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 6051225691885624573972) (lf 52232641372183) (lf 52232641372183)) (lf 991329)) (node (node (lf 14429905047) (lf 981884780365217846) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651925158) (lf 1103483074781839396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 720660607472500762) (lf 53332689952801) (lf 53332689952801)) (lf 3391797)) (node (node (lf 12819095707) (lf 963882476215304256) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 138004682096720) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 882795692287361060) (lf 66528037642341) (lf 66528037642341)) (lf 3506547))) (node (node (node (lf 2483101701) (lf 100059853537320) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 8855473108646722584676) (lf 57728185999369) (lf 57728185999369)) (node (lf 1062970472097415308) (lf 666609716033650700) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023603) (lf 1044939574134636606) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 94566456688684) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1103469879702585366) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 6493992585651732906004) (lf 6510288981) (lf 6510288981)) (lf 3227913)) (node (node (lf 101165137297544) (lf 954863185017077814) (lf 101165137297544) (lf 101165137297544)) (node (lf 11511056563710617616424) (lf 137999850012710) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 15772475619) (lf 84667764621338) (lf 15772475619) (lf 15772475619)) (lf 3211591)) (node (node (lf 123705863938193) (lf 1035947767908483136) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377182403) (lf 6789068426640514777096) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 8560118003799113007142) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060679744))) (node (node (node (lf 319495) (lf 123151745286184) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 1130485978969063432) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 720652911562194956) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800663) (lf 122052099571782) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094675) (lf 98964100087860) (lf 10403094675) (lf 10403094675)) (node (lf 1387139475112869908) (lf 137998776336406) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9224371956933029675162) (lf 1071938082557181972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293463)) (node (node (lf 1286173) (lf 1080963974583681078) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 138001057890360) (lf 12685107357) (lf 12685107357)) (node (lf 9003074085041039229124) (lf 828750297735561248) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3539285)) (node (node (lf 55528894308389) (lf 128651317035072) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047012421) (lf 8781370829800298774536) (lf 7047012421) (lf 7047012421)) (node (lf 16175177901) (lf 855780690921766960) (lf 16175177901) (lf 16175177901)) (lf 837755296893321244))) (node (node (node (lf 81000834017446539126980612) (lf 119854821228584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 134699301928968) (lf 3288719399) (lf 3288719399)) (node (lf 48933972254741) (lf 7010591487311040937996) (lf 48933972254741) (lf 48933972254741)) (lf 2056413)) (node (node (lf 12147925125) (lf 1053941277307781172) (lf 12147925125) (lf 12147925125)) (node (lf 31339772698647) (lf 1130493677161185312) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701915) (lf 855766398478565398) (lf 69825498701915) (lf 69825498701915)) (lf 3162407)) (node (node (lf 8117414157133615890572) (lf 954865383637680186) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 105015911309471) (lf 138002265882694) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143526567) (lf 6789149506826970382372) (lf 131407143526567) (lf 131407143526567)) (lf 3539301)) (node (node (lf 56628003282983) (lf 981901275053113428) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047159817) (lf 792708307113869320) (lf 7047159817) (lf 7047159817)) (node (lf 132507192058031) (lf 1071953475720118320) (lf 132507192058031) (lf 132507192058031)) (lf 954848890963263516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918833285130780712) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1026940569861783642) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921869) (lf 1044909887320539144) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 1071957873766629432) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 1026915279751872556) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 1103469879568367636) (lf 62126769446953) (lf 62126769446953)) (node (lf 135254830145746) (lf 693635711173345300) (lf 135254830145746) (lf 135254830145746)) (lf 3162371)) (node (node (lf 10134659209) (lf 1053942375476887606) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 134701180829732) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958095008) (lf 6493992588950267789338) (lf 123709958095008) (lf 123709958095008)) (lf 3522869)) (node (node (lf 14966841503) (lf 963886874261880896) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 5682227753418909384712) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738601) (lf 1071946878650204196) (lf 66527500738601) (lf 66527500738601)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1008906378532012072) (lf 9463472261) (lf 9463472261)) (node (lf 15772000419) (lf 1080989262948466788) (lf 15772000419) (lf 15772000419)) (node (lf 6376005711) (lf 6051225687487578062860) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1044942872669372484) (lf 1859795) (lf 1859795))) (node (node (lf 10805715085) (lf 819754096684089396) (lf 10805715085) (lf 10805715085)) (node (lf 12550840499) (lf 1130494776001740822) (lf 12550840499) (lf 12550840499)) (node (lf 1794139) (lf 738671708655091732) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 50031738724379) (lf 981884782378696758) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 1130534359494672422) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 6125057710773940551712) (lf 15772442787) (lf 15772442787)) (lf 3391821)) (node (node (lf 11208532131) (lf 1053965465221333056) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 5903651732698609958920) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 882796791798988838) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 9060728952))) (node (node (node (lf 1368199) (lf 131948912050216) (lf 1368199) (lf 1368199)) (node (lf 11879686309) (lf 1130493675550572552) (lf 11879686309) (lf 11879686309)) (node (lf 6107619411) (lf 7010501415318493364236) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 130849266401350) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 7896161325630509187124) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 1130493676758532122) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305051) (lf 5903651740395191353366) (lf 15101305051) (lf 15101305051)) (lf 3244315)) (node (node (lf 18143888187405) (lf 981886979388473402) (lf 18143888187405) (lf 18143888187405)) (node (lf 851282596235411612) (lf 134702523154488) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 9003074085041038983332) (lf 882793492593016864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359067)) (node (node (lf 125905692565667) (lf 954875279242330188) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436399625) (lf 738665111585325064) (lf 5436399625) (lf 5436399625)) (node (lf 1957999) (lf 882802288686039088) (lf 1957999) (lf 1957999)) (lf 981870486714056732))) (node (node (node (lf 112710479126669) (lf 1080989262411497512) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 1130484879725854732) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 855760899712466956) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007229)) (node (node (lf 117110136348821) (lf 7527109351664846848054) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 1130504672277626912) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123710025195727) (lf 882787996242837526) (lf 123710025195727) (lf 123710025195727)) (lf 3522857)) (node (node (lf 4228128799) (lf 8265123232001670463546) (lf 4228128799) (lf 4228128799)) (node (lf 105015575691422) (lf 16845045830) (lf 105015575691422) (lf 105015575691422)) (node (lf 1108016365787996326) (lf 6789194542823244169252) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3457383)) (node (node (lf 88859811120685952419553286) (lf 1026937271326900308) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99739700883462732043010058) (lf 828737102924939272) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1080995317913796782) (lf 855785089639366712) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 8486484144393913319452)))) (node (node (node (node (lf 1335431) (lf 1008905279020367912) (lf 1335431) (lf 1335431)) (node (lf 31339370061861) (lf 8855491117547673960538) (lf 31339370061861) (lf 31339370061861)) (node (lf 1495239061920055308) (lf 1044909887320621064) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1666396739890462770) (lf 882809986475393086) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187857) (lf 918828890037256236) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 1103483073708097556) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135254830145686) (lf 6051252713483388846100) (lf 135254830145686) (lf 135254830145686)) (lf 3252619)) (node (node (lf 12416376969) (lf 7896125297933001785398) (lf 12416376969) (lf 12416376969)) (node (lf 66524279136309) (lf 134701180977188) (lf 66524279136309) (lf 66524279136309)) (node (lf 1859683) (lf 738675007189975066) (lf 1859683) (lf 1859683)) (lf 3227961)) (node (node (lf 10625612834976808796176) (lf 116556688949312) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 7231754255613330292744) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 792724798580326438) (lf 7584161833) (lf 7584161833)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 102258876825640) (lf 10000375941) (lf 10000375941)) (node (lf 15772115119) (lf 1080990362460094566) (lf 15772115119) (lf 15772115119)) (node (lf 7449731147) (lf 693631313126834188) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1044942872669454404) (lf 2007269) (lf 2007269))) (node (node (lf 11879587985) (lf 954862082686713908) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 1130507970141470742) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 828743701202665492) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244303)) (node (node (lf 120409073885339) (lf 1026920778652483638) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819341499) (lf 1130514568956166192) (lf 12819341499) (lf 12819341499)) (node (lf 1603338648727339076) (lf 6494001599448057430048) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3539277)) (node (node (lf 1368227) (lf 1080989262411497536) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 6051252706886319079432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15772442827) (lf 91265371258918) (lf 15772442827) (lf 15772442827)) (lf 85769960357916))) (node (node (node (lf 79174032212100) (lf 112158642372648) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611185293) (lf 1130504670667014152) (lf 11611185293) (lf 11611185293)) (node (lf 14295916691) (lf 7010510422517748121612) (lf 14295916691) (lf 14295916691)) (node (lf 135805122822326) (lf 130849266401360) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 46732801187861) (lf 8265105214304626065460) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759972) (lf 1130507970409906202) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101305045) (lf 738672807629848598) (lf 15101305045) (lf 15101305045)) (lf 3490077)) (node (node (lf 88521223397525) (lf 1080966172667019322) (lf 88521223397525) (lf 88521223397525)) (node (lf 69823350956087) (lf 138001460543550) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808136231) (lf 87966299504672) (lf 61029808136231) (lf 61029808136231)) (lf 3490139)) (node (node (lf 125905692565637) (lf 1026932873280389196) (lf 125905692565637) (lf 125905692565637)) (node (lf 5973352517) (lf 747672309632122888) (lf 5973352517) (lf 5973352517)) (node (lf 69826438324327) (lf 96762929397808) (lf 69826438324327) (lf 69826438324327)) (lf 85769960554524))) (node (node (node (lf 774704907479523460) (lf 126451891093544) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12819243183) (lf 1103472078054785036) (lf 12819243183) (lf 12819243183)) (node (lf 1098999269653364884) (lf 8781532961585907662860) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1126034063100707004)) (node (node (lf 10256632915856606773254) (lf 8412553067204515938358) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 1130514567882424352) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708973774) (lf 82469278318614) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3506477)) (node (node (lf 4228112407) (lf 1026922978078392378) (lf 4228112407) (lf 4228112407)) (node (lf 4362592313) (lf 138002265931850) (lf 4362592313) (lf 4362592313)) (node (lf 66527500755045) (lf 7231952429390097743908) (lf 66527500755045) (lf 66527500755045)) (lf 3457387)) (node (node (lf 127005875364007) (lf 981902374564741206) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410282221763) (lf 8781478916191355863048) (lf 120410282221763) (lf 120410282221763)) (node (lf 1974385) (lf 882806687940509752) (lf 1974385) (lf 1974385)) (lf 1008892086491807772)))) (node (node (node (node (lf 1597603) (lf 1080962874132037672) (lf 1597603) (lf 1597603)) (node (lf 57728185999397) (lf 119855224127578) (lf 57728185999397) (lf 57728185999397)) (node (lf 990904631520952460) (lf 6124985642184786214924) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007219) (lf 999903577189695550) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 1008900882584829996) (lf 5435957261) (lf 5435957261)) (node (lf 131953275027628) (lf 1130514567077117972) (lf 131953275027628) (lf 131953275027628)) (node (lf 66526426882133) (lf 720657308937617428) (lf 66526426882133) (lf 66526426882133)) (lf 3514795)) (node (node (lf 12416458889) (lf 918834387595395126) (lf 12416458889) (lf 12416458889)) (node (lf 35737953542185) (lf 1130504672680280102) (lf 35737953542185) (lf 35737953542185)) (node (lf 15504023779) (lf 7010591495007622332442) (lf 15504023779) (lf 15504023779)) (lf 3506491)) (node (node (lf 10805829789) (lf 1035945568885194816) (lf 10805829789) (lf 10805829789)) (node (lf 6778691653) (lf 630578720528236552) (lf 6778691653) (lf 6778691653)) (node (lf 15638249700) (lf 7010591501604692099110) (lf 15638249700) (lf 15638249700)) (lf 85766202163207))) (node (node (node (lf 13221666949) (lf 112155286831144) (lf 13221666949) (lf 13221666949)) (node (lf 128655344124076) (lf 128651317149802) (lf 128655344124076) (lf 128655344124076)) (node (lf 14966972619) (lf 6125039685380314759180) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 1071964470836396100) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 1026919677798383668) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 1130514567211335702) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610245066955) (lf 882786896731209748) (lf 122610245066955) (lf 122610245066955)) (lf 3195157)) (node (node (lf 981871590655615122) (lf 1035927978309894198) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550824091) (lf 1130534360165761072) (lf 12550824091) (lf 12550824091)) (node (lf 128108474425541) (lf 7010555469509138186272) (lf 128108474425541) (lf 128108474425541)) (lf 3391829)) (node (node (lf 1859747) (lf 126451891093568) (lf 1859747) (lf 1859747)) (node (lf 6912925767) (lf 7010483398720960593928) (lf 6912925767) (lf 6912925767)) (node (lf 15906726093) (lf 91265371340838) (lf 15906726093) (lf 15906726093)) (lf 819740898383806492))) (node (node (node (lf 1155085) (lf 116556688949288) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 137997836664840) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 7010555458514021908492) (lf 14698569923) (lf 14698569923)) (lf 2056427)) (node (node (lf 14295408787) (lf 1008905281033994292) (lf 14295408787) (lf 14295408787)) (node (lf 9002857885867424645268) (lf 137999044771866) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832803997) (lf 792716003695263766) (lf 14832803997) (lf 14832803997)) (lf 3244321)) (node (node (lf 88521223348365) (lf 8486421110491804434490) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823216705567) (lf 1130525565012131902) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777123) (lf 87966836457504) (lf 131407277777123) (lf 131407277777123)) (lf 3391845)) (node (node (lf 1026915284114751620) (lf 112158642733132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973254153) (lf 6789194527430081380360) (lf 5973254153) (lf 5973254153)) (node (lf 132507192090855) (lf 909823887658270768) (lf 132507192090855) (lf 132507192090855)) (lf 918820093944234012))) (node (node (node (lf 918828892453707908) (lf 8456699944) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1958063) (lf 134699570216972) (lf 1958063) (lf 1958063)) (node (lf 1761367) (lf 1071933684510670860) (lf 1761367) (lf 1761367)) (lf 1040497)) (node (node (lf 12282159251) (lf 837769594302578742) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 1130534359092019232) (lf 100617327796375) (lf 100617327796375)) (node (lf 1004422578034032798) (lf 6051252716781923729434) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244337)) (node (node (lf 10805829783) (lf 1035930177333149754) (lf 10805829783) (lf 10805829783)) (node (lf 35737953509409) (lf 16442392656) (lf 35737953509409) (lf 35737953509409)) (node (lf 62129454243881) (lf 8560118002699601379364) (lf 62129454243881) (lf 62129454243881)) (lf 3482023)) (node (node (lf 1035927981531652230) (lf 1008923972731666518) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314768067) (lf 855758701897170952) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192074417) (lf 1044936275599605816) (lf 132507192074417) (lf 132507192074417)) (lf 1053928082765594652))))) (node (node (node (node (node (lf 286725) (lf 94566456066088) (lf 286725) (lf 286725)) (node (lf 57727112241189) (lf 8855446081551400173658) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 74772159971336) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132506990739632) (lf 1071957873766563896) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1433745) (lf 837764096744439852) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 1130525561656688652) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 6125012668180596998164) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 991297)) (node (node (lf 118209782145171) (lf 1008906378532094006) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 1130504672546062372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287299617) (lf 720660608143589402) (lf 53332287299617) (lf 53332287299617)) (lf 3424565)) (node (node (lf 14966579355) (lf 1035940071326974016) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 134705744511064) (lf 5033746499) (lf 5033746499)) (node (lf 7584161893) (lf 882795692824231972) (lf 7584161893) (lf 7584161893)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 918834384642424872) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678582308) (lf 1035953266674679908) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695823) (lf 666609716570521612) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 1071961172301512766) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 819754092523339828) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 1130491477466808342) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 6789140490831622602772) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 101165808402568) (lf 963870383869182006) (lf 101165808402568) (lf 101165808402568)) (node (lf 11511308769138242404404) (lf 134701315194918) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 15504007363) (lf 999883785980395546) (lf 15504007363) (lf 15504007363)) (lf 3227975)) (node (node (lf 15100813457) (lf 119854821228608) (lf 15100813457) (lf 15100813457)) (node (lf 125908377247941) (lf 666607516339306504) (lf 125908377247941) (lf 125908377247941)) (node (lf 199018987479138) (lf 8781478932684030279718) (lf 199018987479138) (lf 199018987479138)) (lf 9060728896))) (node (node (node (lf 581639) (lf 125351036977192) (lf 581639) (lf 581639)) (node (lf 164929965760548) (lf 1130488177992351752) (lf 164929965760548) (lf 164929965760548)) (node (lf 1728595) (lf 720652912099065868) (lf 1728595) (lf 1728595)) (node (lf 8523800631) (lf 127550328799302) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013707411) (lf 98964502741044) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 1130525562327777302) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9224371956933029609626) (lf 81369766690836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326231)) (node (node (lf 18143888236565) (lf 100064014827574) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685058221) (lf 1130514569493037112) (lf 12685058221) (lf 12685058221)) (node (lf 9003074085041039229092) (lf 828750298272432160) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3359063)) (node (node (lf 55528894341157) (lf 131949449314368) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294601) (lf 6789140484234552836104) (lf 4765294601) (lf 4765294601)) (node (lf 15906676941) (lf 855780691592855600) (lf 15906676941) (lf 15906676941)) (lf 837755300651417628))) (node (node (node (lf 81000834017453136398098442) (lf 123153356161064) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228259887) (lf 1130525561388253192) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 828739301948194828) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2056381)) (node (node (lf 14295408773) (lf 1080962874669400116) (lf 14295408773) (lf 14295408773)) (node (lf 30239992635415) (lf 1130494776672829472) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701911) (lf 8191210135125922136086) (lf 69825498701911) (lf 69825498701911)) (lf 3227943)) (node (node (lf 1302559) (lf 954865384040333370) (lf 1302559) (lf 1302559)) (node (lf 105015844192430) (lf 16442327110) (lf 105015844192430) (lf 105015844192430)) (node (lf 1108016365787996386) (lf 747687702794911780) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3359079)) (node (node (lf 56628540153895) (lf 8412724220483030745172) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 8560081958509419560968) (lf 1663051) (lf 1663051)) (node (lf 131407411994831) (lf 8781695110963702595632) (lf 131407411994831) (lf 131407411994831)) (lf 954848891365916700)))) (node (node (node (node (lf 1204357) (lf 954862082686615592) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 8855473103149164445786) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 1071931485487415304) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 8781695115361749106744) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 1035922479140831276) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 1130491477332590612) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122060220809366) (lf 693635711844433940) (lf 122060220809366) (lf 122060220809366)) (lf 3187075)) (node (node (lf 12416376981) (lf 1080963973643763766) (lf 12416376981) (lf 12416376981)) (node (lf 1515577) (lf 1130514568150859812) (lf 1515577) (lf 1515577)) (node (lf 123709958095008) (lf 6789140494130157486106) (lf 123709958095008) (lf 123709958095008)) (lf 3359031)) (node (node (lf 1318945) (lf 1008922871206674496) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 5903588682303826657288) (lf 14161633475) (lf 14161633475)) (node (lf 7047258153) (lf 90165859713060) (lf 7047258153) (lf 7047258153)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 1026920777309929512) (lf 10000343173) (lf 10000343173)) (node (lf 15772115117) (lf 1080989263351119972) (lf 15772115117) (lf 15772115117)) (node (lf 7449747535) (lf 6125012663782550487052) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1071964470836248644) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 837768491032854580) (lf 11879456909) (lf 11879456909)) (node (lf 12148170915) (lf 1130500273559961622) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 7010555462912068419604) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 50031738740763) (lf 981884782781349942) (lf 50031738740763) (lf 50031738740763)) (node (lf 172627486793778) (lf 1130504673351368752) (lf 172627486793778) (lf 172627486793778)) (node (lf 1876069) (lf 6493992592248802672672) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 1351843) (lf 1080987063388209216) (lf 1351843) (lf 1351843)) (node (lf 1026937276964839618) (lf 6051225685288554807304) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407411962059) (lf 882796792335859750) (lf 131407411962059) (lf 131407411962059)) (lf 819740897712603164))) (node (node (node (lf 1122313) (lf 8053588008) (lf 1122313) (lf 1122313)) (node (lf 12685025453) (lf 1130494775062216712) (lf 12685025453) (lf 12685025453)) (node (lf 14430150867) (lf 7231862344203410636812) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 1071978764487606342) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 8265096207105371308084) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 1130494776270176282) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853205) (lf 7010456384819777716246) (lf 14832853205) (lf 14832853205)) (lf 3375389)) (node (node (lf 1279039888305635348) (lf 1026922976333267002) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1564735) (lf 138001058037816) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 882793493264105504) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 125906229436579) (lf 8043744298613848326220) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159879) (lf 6494001586253917896712) (lf 7047159879) (lf 7047159879)) (node (lf 62129856929895) (lf 882802289357127728) (lf 62129856929895) (lf 62129856929895)) (lf 1026906483658850332))) (node (node (node (lf 112711552868493) (lf 125352379449384) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 1130485979237498892) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 855760900920426508) (lf 117112149942421) (lf 117112149942421)) (lf 1941725)) (node (node (lf 117110136283269) (lf 7822257256844736544822) (lf 117110136283269) (lf 117110136283269)) (node (lf 101717107957927) (lf 1130507970812559392) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025162959) (lf 82468741365782) (lf 123710025162959) (lf 123710025162959)) (lf 3375405)) (node (node (lf 2080595991) (lf 981886981401952314) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 138003608223814) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1108016365720846502) (lf 792723699068698660) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359083)) (node (node (lf 88859811120685952352403462) (lf 1035944470581657684) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 828737103596027912) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317913600174) (lf 855785090176237624) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 981870488727535644)))) (node (node (node (node (lf 1597575) (lf 1026919677798285352) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 1053962167626055770) (lf 26940786647049) (lf 26940786647049)) (node (lf 112713566560397) (lf 1071931485487497224) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 8560172060188781084734) (lf 2023669) (lf 2023669))) (node (node (lf 1140957193) (lf 954857687056285740) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 1130507970007253012) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553951382) (lf 6125039689778361270292) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3285391)) (node (node (lf 10805747849) (lf 8043699250522946633782) (lf 10805747849) (lf 10805747849)) (node (lf 35737953558569) (lf 1130525563267301412) (lf 35737953558569) (lf 35737953558569)) (node (lf 6913040483) (lf 747682206444732442) (lf 6913040483) (lf 6913040483)) (lf 3359035)) (node (node (lf 10625756950164884652048) (lf 981902372551442496) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021443) (lf 630578719320277000) (lf 55531042021443) (lf 55531042021443)) (node (lf 8121032745) (lf 7453277330577507614758) (lf 8121032745) (lf 8121032745)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 1080966172666970152) (lf 11074117765) (lf 11074117765)) (node (lf 15772115107) (lf 126452293894246) (lf 15772115107) (lf 15772115107)) (node (lf 6375989319) (lf 693631313797922828) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 1071964470836330564) (lf 2007253) (lf 2007253))) (node (node (lf 792721505079361672) (lf 963869282075672628) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12282388627) (lf 1103489670912180246) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 855765297758978068) (lf 122610379350219) (lf 122610379350219)) (lf 3260687)) (node (node (lf 120409073901723) (lf 1026920779055136822) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107379) (lf 138000521101360) (lf 12685107379) (lf 12685107379)) (node (lf 1603338648727339044) (lf 747685503771656224) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3178833)) (node (node (lf 12013854883) (lf 125352379449408) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172895966150788) (lf 6125039683181291503624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9224444023324234498250) (lf 999890383050162214) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 774704905868115996))) (node (node (node (lf 106507) (lf 963886874261880872) (lf 106507) (lf 106507)) (node (lf 15906218149) (lf 1130507969201946632) (lf 15906218149) (lf 15906218149)) (node (lf 14698602707) (lf 7231871351402665394188) (lf 14698602707) (lf 14698602707)) (node (lf 8121032793) (lf 1044957166320730200) (lf 8121032793) (lf 8121032793))) (node (node (lf 10182836931262867980292) (lf 963869284357554228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857885867424759956) (lf 137999044624410) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305037) (lf 747680006213517334) (lf 15101305037) (lf 15101305037)) (lf 3522845)) (node (node (lf 88521223397517) (lf 102262634971194) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956063) (lf 1130514569895690302) (lf 69823350956063) (lf 69823350956063)) (node (lf 108203214782563847118798918) (lf 87966836375584) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3318163)) (node (node (lf 125906229436549) (lf 1035940072535146572) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047094341) (lf 747672310303211528) (lf 7047094341) (lf 7047094341)) (node (lf 61030076833839) (lf 999895880608301104) (lf 61030076833839) (lf 61030076833839)) (lf 85770363207708))) (node (node (node (lf 918820095555379332) (lf 126452293746728) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040468655) (lf 1130494775330652172) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 76971183226892) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523735103)) (node (node (lf 10256777031044682629126) (lf 8486340043499488362550) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 101717107859607) (lf 137999447359520) (lf 101717107859607) (lf 101717107859607)) (node (lf 1008928926708973726) (lf 1071939182068891670) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3522861)) (node (node (lf 6375596055) (lf 8634112156672061128762) (lf 6375596055) (lf 6375596055)) (node (lf 35738356162593) (lf 138002265997386) (lf 35738356162593) (lf 35738356162593)) (node (lf 7047274597) (lf 828752496087728164) (lf 7047274597) (lf 7047274597)) (lf 3506539)) (node (node (lf 819750800901554310) (lf 981902374967394390) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129206375243971) (lf 7231979435594699227144) (lf 129206375243971) (lf 129206375243971)) (node (lf 7584210993) (lf 909828284765225016) (lf 7584210993) (lf 7584210993)) (lf 1008892086894460956)))) (node (node (node (node (lf 873787397950718084) (lf 98964099989544) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31339370061833) (lf 1026943868396666976) (lf 31339370061833) (lf 31339370061833)) (node (lf 1062962225558880396) (lf 6789068428839538032652) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056439) (lf 104459510874174) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 1026915281094344748) (lf 2214731785) (lf 2214731785)) (node (lf 131953275027600) (lf 134700107169812) (lf 131953275027600) (lf 131953275027600)) (node (lf 6510288983) (lf 720657309608706068) (lf 6510288983) (lf 6510288983)) (lf 3383707)) (node (node (lf 828750302433935496) (lf 918834387998048310) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 66524816023605) (lf 1130507971215212582) (lf 66524816023605) (lf 66524816023605)) (node (lf 15772459235) (lf 828746999737548826) (lf 15772459235) (lf 15772459235)) (lf 3244351)) (node (node (lf 123705863954589) (lf 117655797940288) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 5682263782215928414216) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108036326) (lf 828753595599355942) (lf 16108036326) (lf 16108036326)) (lf 100059853537287))) (node (node (node (lf 13221798021) (lf 116553870213160) (lf 13221798021) (lf 13221798021)) (node (lf 128655344107682) (lf 131949852033136) (lf 128655344107682) (lf 128655344107682)) (node (lf 16040714443) (lf 6789122472035066576908) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 111056043720774) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 1035926877187342388) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 134700241387542) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 8781532965983954173972) (lf 122610245066907) (lf 122610245066907)) (lf 3162391)) (node (node (lf 981886983952629915) (lf 1053942376416755766) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 9224227824150620029082) (lf 1130507972423172152) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108474425509) (lf 792721501253402656) (lf 128108474425509) (lf 128108474425509)) (lf 3424597)) (node (node (lf 1351717) (lf 126452293746752) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 720650711867850760) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726061) (lf 7010591507102250238000) (lf 15906726061) (lf 15906726061)) (lf 7527091322972686172188))) (node (node (node (lf 42334217805837) (lf 1008923970718318632) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915728511117) (lf 1130514566271811592) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698569875) (lf 7231916387398939181068) (lf 14698569875) (lf 14698569875)) (lf 2056411)) (node (node (lf 117110136283283) (lf 1026919679140855860) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 1130525562596212762) (lf 1499191) (lf 1499191)) (node (lf 14832738461) (lf 828744800714293270) (lf 14832738461) (lf 14832738461)) (lf 3277089)) (node (node (lf 103914654638221) (lf 8633995063081749282874) (lf 103914654638221) (lf 103914654638221)) (node (lf 96111964126363120197550110) (lf 1130534361105285182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608643239) (lf 1044923081460219936) (lf 128108608643239) (lf 128108608643239)) (lf 3424613)) (node (node (lf 1026919682161262724) (lf 8265105231896812109908) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159889) (lf 7231916385199915925512) (lf 7047159889) (lf 7047159889)) (node (lf 132507192090831) (lf 96762929479728) (lf 132507192090831) (lf 132507192090831)) (lf 918820094346887196))) (node (node (node (lf 385055) (lf 810742495222071340) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 137998105100300) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 76971720179724) (lf 52232775721031) (lf 52232775721031)) (lf 1040481)) (node (node (lf 14429642899) (lf 918834384642506806) (lf 14429642899) (lf 14429642899)) (node (lf 105015642742935) (lf 1103473179177041956) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 6125039693076896153626) (lf 1843297) (lf 1843297)) (lf 3260721)) (node (node (lf 12819112095) (lf 1053944575440011322) (lf 12819112095) (lf 12819112095)) (node (lf 4362543153) (lf 16845045840) (lf 4362543153) (lf 4362543153)) (node (lf 8121032807) (lf 8781478931584518651940) (lf 8121032807) (lf 8121032807)) (lf 3359091)) (node (node (lf 8486322024707295297670) (lf 1026938370838528086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982156300482) (lf 882780298453483528) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 132507124990184) (lf 1071957873766481976) (lf 132507124990184) (lf 132507124990184)) (lf 1080949680529866780))))) (node (node (node (node (node (lf 548875) (lf 819754091852234792) (lf 548875) (lf 548875)) (node (lf 31339370061863) (lf 1008926171352268890) (lf 31339370061863) (lf 31339370061863)) (node (lf 1679437) (lf 74772696842248) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 999900278654959672) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 963864884029161516) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 1130534357749841932) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511405016791359471638) (lf 6789095454835348815892) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 925761)) (node (node (lf 7896026205551422750854) (lf 1026920777310011446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076626847213796245654) (lf 1130507971080994852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025212065) (lf 720660608680460314) (lf 123710025212065) (lf 123710025212065)) (lf 3473717)) (node (node (lf 12819095703) (lf 112158239719488) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1130534363252768862) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227497) (lf 90165322760228) (lf 62129454227497) (lf 62129454227497)) (lf 3375481))) (node (node (node (lf 2483134469) (lf 963870381587218472) (lf 2483134469) (lf 2483134469)) (node (lf 15772016813) (lf 1035953267077333092) (lf 15772016813) (lf 15772016813)) (node (lf 5436465227) (lf 7231799293808627335180) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 107757508804676) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 8264961099116549947444) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 1103472078725873686) (lf 3959873587) (lf 3959873587)) (node (lf 8120901717) (lf 738671707447132180) (lf 8120901717) (lf 8120901717)) (lf 3178765)) (node (node (lf 101165808386184) (lf 963870384271835190) (lf 101165808386184) (lf 101165808386184)) (node (lf 12416639157) (lf 137999850078246) (lf 12416639157) (lf 12416639157)) (node (lf 15504007331) (lf 1071941381092065306) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 1335331) (lf 119855223881792) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 5903633718300100444168) (lf 117111747289221) (lf 117111747289221)) (node (lf 199018987479114) (lf 855775194571587622) (lf 199018987479114) (lf 199018987479114)) (lf 112158239719431))) (node (node (node (lf 1122439) (lf 126450682822696) (lf 1122439) (lf 1122439)) (node (lf 164929764360204) (lf 1130491476527284232) (lf 164929764360204) (lf 164929764360204)) (node (lf 5839167571) (lf 6125057699778824273932) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 130849266335814) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 7822338320538517733428) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112755220) (lf 1130534358420930582) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9224362949183415074970) (lf 1044916484390453268) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162395)) (node (node (lf 18143888236557) (lf 954865381221597242) (lf 18143888236557) (lf 18143888236557)) (node (lf 12685058205) (lf 134702523088952) (lf 12685058205) (lf 12685058205)) (node (lf 9003056068993060733092) (lf 855771894828744736) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408215)) (node (node (lf 88255274414891845003001860) (lf 131949851967552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973352519) (lf 738665110377365512) (lf 5973352519) (lf 5973352519)) (node (lf 15906676909) (lf 855780692129726512) (lf 15906676909) (lf 15906676909)) (lf 837755301054070812))) (node (node (node (lf 112709673787525) (lf 123153758814248) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 1130531058946473992) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 7453313345080875483148) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007277)) (node (node (lf 14295670933) (lf 98964503199796) (lf 14295670933) (lf 14295670933)) (node (lf 34638307581975) (lf 1130500274231050272) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825364451415) (lf 882787995034877974) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 2214846491) (lf 963872582892437562) (lf 2214846491) (lf 2214846491)) (node (lf 105015844192414) (lf 16844980294) (lf 105015844192414) (lf 105015844192414)) (node (lf 1071984270166999206) (lf 747687704002871332) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3408231)) (node (node (lf 88858040197222780681601030) (lf 1008922872817385556) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979623499) (lf 7010591485112017682440) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407411994799) (lf 7231979461982978293816) (lf 131407411994799) (lf 131407411994799)) (lf 8265105201110486532124)))) (node (node (node (node (lf 1335429) (lf 963869282075574312) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 1035947769116541018) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535388872717) (lf 909801896888844296) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 882809985267433534) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 94566053576748) (lf 1695919) (lf 1695919)) (node (lf 91882494582086001678942224) (lf 1103472078591655956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108007568553951382) (lf 693635712381304852) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195139)) (node (node (lf 10805764233) (lf 100063611715638) (lf 10805764233) (lf 10805764233)) (node (lf 35737953558581) (lf 134701180911652) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101313184) (lf 738675005982015514) (lf 15101313184) (lf 15101313184)) (lf 3408183)) (node (node (lf 35736342749213) (lf 1026937269984591936) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235375299) (lf 6051162634893771505672) (lf 15235375299) (lf 15235375299)) (node (lf 8121098345) (lf 1071946878650286116) (lf 8121098345) (lf 8121098345)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 100063611633704) (lf 11074084997) (lf 11074084997)) (node (lf 12550791331) (lf 125352782266468) (lf 12550791331) (lf 12550791331)) (node (lf 5302214727) (lf 6789095450437302304780) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 909834882774548548) (lf 1728691) (lf 1728691))) (node (node (lf 10805715081) (lf 837768494790950964) (lf 10805715081) (lf 10805715081)) (node (lf 12148170899) (lf 1103483073842315286) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 792714903646765076) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 1008906380142968886) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629402) (lf 1130507971886301232) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 57731139264581) (lf 6789140497428692369440) (lf 57731139264581) (lf 57731139264581)) (lf 3457357)) (node (node (lf 12013838499) (lf 123153356161088) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 6789095448238279049224) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040943843) (lf 8560172046994641551398) (lf 16040943843) (lf 16040943843)) (lf 85766202261532))) (node (node (node (lf 9740061023700435124228) (lf 8456241192) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879686285) (lf 1130500272620437512) (lf 11879686285) (lf 11879686285)) (node (lf 14698586323) (lf 738667310608580620) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 122052099637328) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 8412670159695316156468) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1130500273828397082) (lf 101716973625493) (lf 101716973625493)) (node (lf 14832853197) (lf 7010483406417541988374) (lf 14832853197) (lf 14832853197)) (lf 3440925)) (node (node (lf 1279039888305635340) (lf 1035930175722225722) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244535) (lf 1130525564609478712) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 882793493800976416) (lf 61029942616103) (lf 61029942616103)) (lf 3440987)) (node (node (lf 99517413499013) (lf 981896877006602316) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973270537) (lf 6789149491433807593480) (lf 5973270537) (lf 5973270537)) (node (lf 69826572574827) (lf 882802289893998640) (lf 69826572574827) (lf 69826572574827)) (lf 1035913683047809052))) (node (node (node (lf 95118293049477) (lf 125352782102568) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450159) (lf 1130488178260787212) (lf 1450159) (lf 1450159)) (node (lf 121510330671253) (lf 882782497476739084) (lf 121510330671253) (lf 121510330671253)) (lf 1941693)) (node (node (lf 7822230220957683957892) (lf 7896044233139708969014) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015777091751) (lf 134700912394272) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025162911) (lf 82469278236694) (lf 123710025162911) (lf 123710025162911)) (lf 3440941)) (node (node (lf 4228112411) (lf 981886981804605498) (lf 4228112411) (lf 4228112411)) (node (lf 35738356228145) (lf 134705744511046) (lf 35738356228145) (lf 35738356228145)) (node (lf 1908841) (lf 792723700276658212) (lf 1908841) (lf 1908841)) (lf 3391851)) (node (node (lf 100617059360931) (lf 1053958869091172436) (lf 100617059360931) (lf 100617059360931)) (node (lf 120410416455883) (lf 828737104132898824) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 882806686732550200) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 981870489130188828)))) (node (node (node (node (lf 1335443) (lf 1035926877187244072) (lf 1335443) (lf 1335443)) (node (lf 57727649128485) (lf 1080983765390327898) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793800333) (lf 1044909887320686600) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 104458973921342) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 963864886311043116) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 1103489670777962516) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348821) (lf 6789122476433113088020) (lf 53332287348821) (lf 53332287348821)) (lf 3318163)) (node (node (lf 12416458901) (lf 8486421108292781178934) (lf 12416458901) (lf 12416458901)) (node (lf 66524816023607) (lf 1130534359360454692) (lf 66524816023607) (lf 66524816023607)) (node (lf 7181475939) (lf 792718202718519322) (lf 7181475939) (lf 7181475939)) (lf 3391803)) (node (node (lf 87046201075363972919820304) (lf 1008923970718318656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5704884293) (lf 7453115184498247565320) (lf 5704884293) (lf 5704884293)) (node (lf 132506789404901) (lf 792724799788285990) (lf 132506789404901) (lf 132506789404901)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 102262634922024) (lf 13221601413) (lf 13221601413)) (node (lf 102266259734690) (lf 1080992561483350122) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731143) (lf 693631314334793740) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 999906875724726340) (lf 2007221) (lf 2007221))) (node (node (lf 1204243) (lf 981883680853590068) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 134700241305622) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350171) (lf 855765298966937620) (lf 122610379350171) (lf 122610379350171)) (lf 3293455)) (node (node (lf 120409073868947) (lf 8634112154473037873206) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107355) (lf 134701986283568) (lf 12685107355) (lf 12685107355)) (node (lf 1603336999258325028) (lf 747685504442744864) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342673)) (node (node (lf 15235080355) (lf 125352782102592) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839556) (lf 6493974564656153624584) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16175177963) (lf 1071947978161831974) (lf 16175177963) (lf 16175177963)) (lf 810733702887145500))) (node (node (node (lf 221195) (lf 1008922871206674472) (lf 221195) (lf 221195)) (node (lf 12684992653) (lf 1130511267736879112) (lf 12684992653) (lf 12684992653)) (node (lf 14430134467) (lf 7453232280287582666764) (lf 14430134467) (lf 14430134467)) (node (lf 8120901689) (lf 1071978764487606360) (lf 8120901689) (lf 8120901689))) (node (node (lf 10182981059645083369476) (lf 981883682867068980) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9002839869819446395028) (lf 1130514567479771162) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101304989) (lf 747680007421476886) (lf 15101304989) (lf 15101304989)) (lf 3178785)) (node (node (lf 86322065875085) (lf 102263037624378) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 138001460625470) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 999887084515278880) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3514795)) (node (node (lf 810742502000967812) (lf 1035940072937799756) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5436383241) (lf 747672310840082440) (lf 5436383241) (lf 5436383241)) (node (lf 69826438324303) (lf 1044931877553094704) (lf 69826438324303) (lf 69826438324303)) (lf 8265060165114212745244))) (node (node (node (lf 918828891648401540) (lf 128650914381864) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433767) (lf 1130500272888872972) (lf 1433767) (lf 1433767)) (node (lf 9003002017000365523092) (lf 76971720097804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69826438225983)) (node (node (lf 10256777044239291965446) (lf 8633913996089433210934) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802102669463) (lf 134700912541728) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008928926708908190) (lf 1044917583902081046) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178801)) (node (node (lf 6375858207) (lf 8855473085556978401338) (lf 6375858207) (lf 6375858207)) (node (lf 4362592305) (lf 1130525565817438282) (lf 4362592305) (lf 4362592305)) (node (lf 57731273498665) (lf 828752496758816804) (lf 57731273498665) (lf 57731273498665)) (lf 3285391)) (node (node (lf 1035923583015338118) (lf 8412724221582542372950) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314784459) (lf 855758700689211400) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856716849) (lf 101160439038008) (lf 62129856716849) (lf 62129856716849)) (lf 1026906485001322524)))) (node (node (node (node (lf 872488965) (lf 98964502642728) (lf 872488965) (lf 872488965)) (node (lf 57728186064937) (lf 1035951068054077536) (lf 57728186064937) (lf 57728186064937)) (node (lf 1062970472097464460) (lf 7010429357724455305228) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023651) (lf 1071961172301447230) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 1035922480349102124) (lf 3288473609) (lf 3288473609)) (node (lf 131953275011216) (lf 134700107235348) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526963769431) (lf 720657310145576980) (lf 66526963769431) (lf 66526963769431)) (lf 3178761)) (node (node (lf 87970997764232) (lf 8265096208204882935862) (lf 87970997764232) (lf 87970997764232)) (node (lf 66524279119913) (lf 137999849930790) (lf 66524279119913) (lf 66524279119913)) (node (lf 15369789635) (lf 855768596293861402) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 15100813471) (lf 117656200593472) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 5903624711100845686792) (lf 117111747289283) (lf 117111747289283)) (node (lf 16108036324) (lf 828753596270444582) (lf 16108036324) (lf 16108036324)) (lf 100059853537291))) (node (node (node (lf 73735) (lf 117653516058664) (lf 73735) (lf 73735)) (node (lf 128655344124066) (lf 1130480481410842632) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040845519) (lf 7010483400919983849484) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1071967769371164742) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570224147) (lf 1053941275965259828) (lf 5570224147) (lf 5570224147)) (node (lf 31339638464533) (lf 137998776270870) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245001371) (lf 81369229738004) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 981886983818403986) (lf 1053942376819408950) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107381) (lf 1103489673193881656) (lf 12685107381) (lf 12685107381)) (node (lf 128108474179749) (lf 7010591498306157215776) (lf 128108474179749) (lf 128108474179749)) (lf 3473749)) (node (node (lf 29140078370853) (lf 1080992560946430016) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436399685) (lf 720650712538939400) (lf 5436399685) (lf 5436399685)) (node (lf 16175177957) (lf 828759094365454384) (lf 16175177957) (lf 16175177957)) (lf 819740902141902876))) (node (node (node (lf 80999653353768227677749252) (lf 117655797940264) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577741) (lf 134699301863432) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043744303020015894674) (lf 792710504929165324) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2056379)) (node (node (lf 12147990677) (lf 1035926878395613236) (lf 12147990677) (lf 12147990677)) (node (lf 34638441930791) (lf 1130534358689366042) (lf 34638441930791) (lf 34638441930791)) (node (lf 1826911) (lf 855766397270605846) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 8117414157133615939724) (lf 918836586618650682) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96114251527134608588390430) (lf 134703328313412) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 135805726957799) (lf 1071944679627096096) (lf 135805726957799) (lf 135805726957799)) (lf 3457381)) (node (node (lf 8412526040113556504708) (lf 963886876543598676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973352457) (lf 792708305905909768) (lf 5973352457) (lf 5973352457)) (node (lf 132507192090799) (lf 1071953475720052784) (lf 132507192090799) (lf 132507192090799)) (lf 7896161312436369653788))) (node (node (node (lf 647215) (lf 810742498980167724) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 1130514566540247052) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 1044912086343942156) (lf 52232775720983) (lf 52232775720983)) (lf 1040449)) (node (node (lf 12282224791) (lf 954863182198341686) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322663) (lf 1130494776941264932) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690018385) (lf 6789122479731647971354) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)) (node (node (lf 14966595743) (lf 1080966173204283450) (lf 14966595743) (lf 14966595743)) (node (lf 4362543137) (lf 138003608223824) (lf 4362543137) (lf 4362543137)) (node (lf 66527500754985) (lf 7231979450987862016036) (lf 66527500754985) (lf 66527500754985)) (lf 3391859)) (node (node (lf 26940786663461) (lf 1035945570093285462) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053955576194228418) (lf 7453367386077380771848) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1085498367919587504) (lf 909828285704781880) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 85770363666460))))) (node (node (node (node (node (lf 286739) (lf 98960341893160) (lf 286739) (lf 286739)) (node (lf 26940786663433) (lf 1008926171754922074) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388921925) (lf 999873890375745544) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 1044936275599753272) (lf 974931) (lf 974931))) (node (node (lf 1433735) (lf 1008900880973955116) (lf 1433735) (lf 1433735)) (node (lf 62126769446957) (lf 1130488178797658132) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804653068439) (lf 7010456383720266088468) (lf 135804653068439) (lf 135804653068439)) (lf 794689)) (node (node (lf 10805764245) (lf 1035927976698970166) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651826838) (lf 1103489671851704356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101313244) (lf 6125057707475405668378) (lf 15101313244) (lf 15101313244)) (lf 3506485)) (node (node (lf 14966579351) (lf 112158642372672) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 5460866824533992112136) (lf 14161584323) (lf 14161584323)) (node (lf 8121032805) (lf 90165859631140) (lf 8121032805) (lf 8121032805)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 981884780365135912) (lf 4630618117) (lf 4630618117)) (node (lf 12550774947) (lf 1053967665184194660) (lf 12550774947) (lf 12550774947)) (node (lf 5436465223) (lf 675616915825278988) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 107758045675588) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 819754096281436212) (lf 9731940489) (lf 9731940489)) (node (lf 12282405043) (lf 1130493676490096662) (lf 12282405043) (lf 12282405043)) (node (lf 8120967257) (lf 738671708118220820) (lf 8120967257) (lf 8120967257)) (lf 3195149)) (node (node (lf 1269787) (lf 8486484158687564480566) (lf 1269787) (lf 1269787)) (node (lf 12416630964) (lf 1130525563401519142) (lf 12416630964) (lf 12416630964)) (node (lf 15772442819) (lf 84668301574170) (lf 15772442819) (lf 15772442819)) (lf 3195211)) (node (node (lf 2617548835) (lf 1026943867054456896) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 675614715594063880) (lf 125907840311429) (lf 125907840311429)) (node (lf 199018786078794) (lf 882796791127900198) (lf 199018786078794) (lf 199018786078794)) (lf 126452293746699))) (node (node (node (lf 1237127) (lf 128649974513704) (lf 1237127) (lf 1237127)) (node (lf 1351106279510409228) (lf 1103472077786349576) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107603027) (lf 6789140486433576091660) (lf 6107603027) (lf 6107603027)) (node (lf 7986798647) (lf 127550328864838) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 918833288083767348) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 1130491477735243802) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956382669815962) (lf 1071938082557329428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195163)) (node (node (lf 15944730714125) (lf 963872580610555962) (lf 15944730714125) (lf 15944730714125)) (node (lf 12684992669) (lf 138001057972280) (lf 12684992669) (lf 12684992669)) (node (lf 9003074083391570215076) (lf 855771896036704288) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3473751)) (node (node (lf 99517413499043) (lf 8456699968) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094343) (lf 738665111048454152) (lf 7047094343) (lf 7047094343)) (node (lf 15906480301) (lf 8781505959779352690736) (lf 15906480301) (lf 15906480301)) (lf 963856087936139292))) (node (node (node (lf 95118293082253) (lf 1035953265466703912) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1130534357481406472) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 828739303156154380) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2007261)) (node (node (lf 117108525670533) (lf 837769590544482358) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 1103483074513403936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123710025195735) (lf 882787995705966614) (lf 123710025195735) (lf 123710025195735)) (lf 3408169)) (node (node (lf 2214846487) (lf 963872583295090746) (lf 2214846487) (lf 2214846487)) (node (lf 105015844126878) (lf 16442392646) (lf 105015844126878) (lf 105015844126878)) (node (lf 1108013067185963174) (lf 8560036937906308562980) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3424615)) (node (node (lf 88859811084653856798556166) (lf 1008922873220038740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 7231952413996934955016) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317913796814) (lf 855785088968278072) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 963856090218020892)))) (node (node (node (node (lf 1597573) (lf 981883680853491752) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 1035947769519194202) (lf 57727112241161) (lf 57727112241161)) (node (lf 1495237412451287052) (lf 74772696924168) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 679987) (lf 882809985938522174) (lf 679987) (lf 679987))) (node (node (lf 927837191354318982) (lf 94566456229932) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 91882494649641645491191824) (lf 1103478675661520916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135254360342678) (lf 8559982885914686996500) (lf 135254360342678) (lf 135254360342678)) (lf 3227907)) (node (node (lf 12416458903) (lf 100064014368822) (lf 12416458903) (lf 12416458903)) (node (lf 31339772813353) (lf 137999715794980) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101296800) (lf 738675006653104154) (lf 15101296800) (lf 15101296800)) (lf 3178809)) (node (node (lf 53330676293661) (lf 116556286296128) (lf 53330676293661) (lf 53330676293661)) (node (lf 1017928978064244931) (lf 6789032397843495747592) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66528037642281) (lf 6789194543922755797030) (lf 66528037642281) (lf 66528037642281)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 100064014286888) (lf 13221568645) (lf 13221568645)) (node (lf 15772016803) (lf 1053968764695822438) (lf 15772016803) (lf 15772016803)) (node (lf 6375989323) (lf 7010456379322219577356) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 107758045757508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 918833285130879028) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 1130504671606538262) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 792714904183635988) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211535)) (node (node (lf 85232590957989897477251082) (lf 1008906380545622070) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 172627285393434) (lf 138000521019440) (lf 172627285393434) (lf 172627285393434)) (node (lf 57731139018789) (lf 738678305724858400) (lf 57731139018789) (lf 57731139018789)) (lf 3490125)) (node (node (lf 15235063971) (lf 123153758814272) (lf 15235063971) (lf 15235063971)) (node (lf 1026932878448541828) (lf 693629114774667272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943819) (lf 91264834388006) (lf 16040943819) (lf 16040943819)) (lf 1080949679992406044))) (node (node (node (lf 9731907717) (lf 112158239719464) (lf 9731907717) (lf 9731907717)) (node (lf 12684992677) (lf 1103483072902791176) (lf 12684992677) (lf 12684992677)) (node (lf 14295916739) (lf 8781388846397831544844) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 127550328864848) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220629) (lf 954862085102796852) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 1130504671874973722) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853149) (lf 720658409657204758) (lf 14832853149) (lf 14832853149)) (lf 3473693)) (node (node (lf 1279039888305586188) (lf 1053944574500143162) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956091) (lf 1130534360702631992) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731273252903) (lf 8191237162221244547104) (lf 57731273252903) (lf 57731273252903)) (lf 3473755)) (node (node (lf 125906229502117) (lf 981896877409255500) (lf 125906229502117) (lf 125906229502117)) (node (lf 7047012361) (lf 7231871349203642138632) (lf 7047012361) (lf 7047012361)) (node (lf 69826572574823) (lf 96762392526896) (lf 69826572574823) (lf 69826572574823)) (lf 1053928081825726492))) (node (node (node (lf 112711552966797) (lf 1080990361923141672) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 1130491476795719692) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364932) (lf 882782498684698636) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1810621)) (node (node (lf 1237015) (lf 8043618185729653817398) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 137999447277600) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245099727) (lf 1071939182068809750) (lf 122610245099727) (lf 122610245099727)) (lf 3457325)) (node (node (lf 6375596059) (lf 1026922977675739194) (lf 6375596059) (lf 6375596059)) (node (lf 35738356228129) (lf 138004682096710) (lf 35738356228129) (lf 35738356228129)) (node (lf 62129454243941) (lf 8560081973902582349860) (lf 62129454243941) (lf 62129454243941)) (lf 3441003)) (node (node (lf 127005875298467) (lf 116556689244244) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 8560117987306438590472) (lf 129206509478091) (lf 129206509478091)) (node (lf 1076488969238724782) (lf 882806687403638840) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 8486511165991677591580)))) (node (node (node (node (lf 1597587) (lf 1053941275965161512) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 1080983765792981082) (lf 31338833158153) (lf 31338833158153)) (node (lf 1062970472097464516) (lf 6051198665889813790732) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007251) (lf 104459510792254) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 981879284820557868) (lf 3288473613) (lf 3288473613)) (node (lf 97318457409680) (lf 134700107087892) (lf 97318457409680) (lf 97318457409680)) (node (lf 5973401685) (lf 7010483405318030360596) (lf 5973401685) (lf 5973401685)) (lf 3350935)) (node (node (lf 12416360585) (lf 8633995060882726027318) (lf 12416360585) (lf 12416360585)) (node (lf 66524279136297) (lf 1130500274633703462) (lf 66524279136297) (lf 66524279136297)) (node (lf 7181492323) (lf 8560081968405024210970) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 10625756967207516225552) (lf 1026938369496236096) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6778626117) (lf 630578719991365640) (lf 6778626117) (lf 6778626117)) (node (lf 131957033582820) (lf 8560081975002093977638) (lf 131957033582820) (lf 131957033582820)) (lf 3383707))) (node (node (node (lf 11074183301) (lf 102263037575208) (lf 11074183301) (lf 11074183301)) (node (lf 128654538801314) (lf 1080992561886003306) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449862223) (lf 6051252709085342334988) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 1044942872669519940) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 1008905279020466228) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 137998776188950) (lf 12550824083) (lf 12550824083)) (node (lf 121510733373595) (lf 882786895523250196) (lf 121510733373595) (lf 121510733373595)) (lf 3326223)) (node (node (lf 837756402579759250) (lf 1035927977907241014) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819325083) (lf 1130525564072607792) (lf 12819325083) (lf 12819325083)) (node (lf 1603338648727093284) (lf 747685504979615776) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3375445)) (node (node (lf 1466531) (lf 1080990361923141696) (lf 1466531) (lf 1466531)) (node (lf 6912860231) (lf 6789122469836043321352) (lf 6912860231) (lf 6912860231)) (node (lf 15906726117) (lf 909818390100131878) (lf 15906726117) (lf 15906726117)) (lf 6863008536317934354460))) (node (node (node (lf 614411) (lf 116556286296104) (lf 614411) (lf 614411)) (node (lf 103915728511141) (lf 134699301781512) (lf 103915728511141) (lf 103915728511141)) (node (lf 14430134419) (lf 747674509863337996) (lf 14430134419) (lf 14430134419)) (lf 13872496543862660726840)) (node (node (lf 12147925139) (lf 1008905280631341108) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 137999044706330) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804045) (lf 792716003158392854) (lf 14832804045) (lf 14832804045)) (lf 3211553)) (node (node (lf 121506572230805) (lf 8043699252721969889338) (lf 121506572230805) (lf 121506572230805)) (node (lf 69823216705583) (lf 138001460691006) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214755541699262988326) (lf 1071944679626948640) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375461)) (node (node (lf 1026919682631049378) (lf 1053954471044661324) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7047159877) (lf 8560036922513145774088) (lf 7047159877) (lf 7047159877)) (node (lf 110621361578709332567638062) (lf 1071953475719970864) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 8486421093999130017820))) (node (node (node (lf 918828892453732493) (lf 131949449314344) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564847) (lf 1130507969470382092) (lf 1564847) (lf 1564847)) (node (lf 1098999269653250196) (lf 1044912086343794700) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 1040505)) (node (node (lf 84023517546408279781031942) (lf 8855274924974350483510) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 1130525562998865952) (lf 105015642841255) (lf 105015642841255)) (node (lf 1008928926440472734) (lf 1071939182068957206) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211569)) (node (node (lf 10805829787) (lf 1035930176930496570) (lf 10805829787) (lf 10805829787)) (node (lf 4362592289) (lf 1130534361910591562) (lf 4362592289) (lf 4362592289)) (node (lf 66528037642343) (lf 828752497295687716) (lf 66528037642343) (lf 66528037642343)) (lf 3309935)) (node (node (lf 1035927981061849222) (lf 1008923972329013334) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 855758701360300040) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129454063665) (lf 101160975908920) (lf 62129454063665) (lf 62129454063665)) (lf 1035913684256079900)))) (node (node (node (node (lf 1409359877) (lf 837769590141796392) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 123153759010912) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854107422429315212) (lf 666609715362562060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 999903577189843006) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 1080958476622889004) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1130488178931875862) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 6125057704176870785044) (lf 8120901719) (lf 8120901719)) (lf 3211529)) (node (node (lf 101165808402580) (lf 954863184614424630) (lf 101165808402580) (lf 101165808402580)) (node (lf 66524816023593) (lf 1130514568285077542) (lf 66524816023593) (lf 66524816023593)) (node (lf 15369789603) (lf 855768597501820954) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 15100813469) (lf 1008926169741606976) (lf 15100813469) (lf 15100813469)) (node (lf 125907840311491) (lf 6051198663690790535176) (lf 125907840311491) (lf 125907840311491)) (node (lf 1925227) (lf 828753596807315494) (lf 1925227) (lf 1925227)) (lf 126450682822667))) (node (node (node (lf 188423) (lf 119852807749672) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1130484879457419272) (lf 1417261) (lf 1417261)) (node (lf 130856783569098) (lf 720652910891106316) (lf 130856783569098) (lf 130856783569098)) (node (lf 8523800679) (lf 5906235462) (lf 8523800679) (lf 8523800679))) (node (node (lf 10134659219) (lf 1080962874132135988) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869924) (lf 134700241453078) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 9224371956933029675210) (lf 81369766608916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3277079)) (node (node (lf 981886983952621714) (lf 1080963974181027894) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107373) (lf 134702523007032) (lf 12685107373) (lf 12685107373)) (node (lf 130307497435301) (lf 828750297064472608) (lf 130307497435301) (lf 130307497435301)) (lf 3490133)) (node (node (lf 55528357437477) (lf 128650914381888) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973270597) (lf 720650713075810312) (lf 5973270597) (lf 5973270597)) (node (lf 16175177933) (lf 8560118009296671146032) (lf 16175177933) (lf 16175177933)) (lf 819740902544556060))) (node (node (node (lf 81000833945388945089052676) (lf 1080983764853276712) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 137997836746760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 792710506137124876) (lf 1744981) (lf 1744981)) (lf 2056429)) (node (node (lf 14295474325) (lf 1053941276905127988) (lf 14295474325) (lf 14295474325)) (node (lf 34638441930775) (lf 1103472079396962336) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690034775) (lf 855766397941694486) (lf 53332690034775) (lf 53332690034775)) (lf 3195173)) (node (node (lf 8117414155484147122316) (lf 918836587021303866) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 105015911309487) (lf 134703328460868) (lf 105015911309487) (lf 105015911309487)) (node (lf 131407277777063) (lf 6494001601647080685604) (lf 131407277777063) (lf 131407277777063)) (lf 3506533)) (node (node (lf 1026919682631049348) (lf 963886876946251860) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 7047094281) (lf 792708306576998408) (lf 7047094281) (lf 7047094281)) (node (lf 132507192058063) (lf 999895880608448560) (lf 132507192058063) (lf 132507192058063)) (lf 8265096193911231774748))) (node (node (node (lf 81605370723245044590002182) (lf 810742499382820908) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 134699570298892) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 1071933684510818316) (lf 48934106488855) (lf 48934106488855)) (lf 991345)) (node (node (lf 14429708439) (lf 963870381587300406) (lf 14429708439) (lf 14429708439)) (node (lf 7010591510958326464662) (lf 1103478676735262756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018337) (lf 7010483408616565243930) (lf 53332690018337) (lf 53332690018337)) (lf 3375413)) (node (node (lf 10671579287) (lf 102263038083130) (lf 10671579287) (lf 10671579287)) (node (lf 4362477601) (lf 134705744511056) (lf 4362477601) (lf 4362477601)) (node (lf 7047274537) (lf 855774095059959844) (lf 7047274537) (lf 7047274537)) (lf 3424627)) (node (node (lf 31338833174565) (lf 1035945570495938646) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398221003) (lf 882780299124572168) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 132507124990128) (lf 101160975990840) (lf 132507124990128) (lf 132507124990128)) (lf 94562295316520))))))
set_option maxRecDepth 524288 in
private def p24932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b627bec7cf0d061fe2799c0ab04b23cca470c8df0cee238234bc6970e693dee0d8827504793de6005802902c204f276dcedb03293dde3ba86b28d331a6439f4f75833e143a7b9c1fd16093d7e7b98f750cb23d7a3a5c7950e953dd67b9865913813dce34186591ee319f451c4f6f95a23b8455847398f2a1ce27b6c2a30581253e151832c9213196432e8909129d24f602086590cba3ca40f249098cb224241a683551381242632c893d069e24227b5c65f0bfd3da62f885e8946f19fc51b4f6785460afa7b2cb5308622d6a7b1c6590cba08ec11c801501120d927b0c1a504753d7e33b89be9ebb1a0c51c4ee182fe3b820aac65b0cba03040aa813c9eb70a941aa832c82b302a40ac46b98d721e4c34f4f599596081456744f389e6290a545cb4d040a2c9a543c0a71e5929a65458a8714d2050c5364a87829205145434a8b95162b1c0a38a6e9eaf2bc40b38ab89e7f0a8c79f4f399e722a7c0b28aa29eab03c405d80b7150d3b1e76388a09ea710d42158b649ea31e0c3714f4f813a025c51e4f4d83fa081c5244f4b8db21a863c186a09dc701041038ee29e8b02847a28ae29e9305040c84f47807e01fc78b80f69e8b02747a1c11914953d06052807e9e7f0afc75c832c8e271e5c3894f3d814202745224f3b937e19dc4e04f3982ce05ac5634f37963e15445b04f358f261a9a76ecedd05193ba63088ee90ead3cce01980708dfb1bf43714f3182ca051403f805f1e5f1ab43c886a49e5b00a403849738cba19644bc85cd12e51ade218843516c11a5e03f86970d6d2c76020804316393cae21c84f89e53069411e4b2f965e3c9e2a88f2587060eea791c38309020eea790c435165d3c267848ee48d2700fc3494f1f809a00040784695814a10ac34a428f851e01fa35ac6b50856297a37bc6a70f261bda78ec0bb0d253c6e01f80f09e333c5c03f46938d2601fa4dec7830d7926de32c89c5137a17444db4f178d7a1bf63c186b08d271a4c35946b584ca3c5452f869580fe17d4147c6b5051e1a5437e4f15814a027452f415982b23b5a777c7910d750bb613d804905da07ca345c65d0cb21a2c13d81b1047927d60c083668d2307044fa468b9dde2c543458f0d16521a441008a67008a3bde01480508d23197434881630d7f09dc1b346918d222ce4772824d0d151a4e34986bf01e11a467778b151652069c32e865904ee08f400a8ef315ba015478a869101423bdc57c4f158cba09dc32c823d00223c342118ed5011e06245c2469184c2010432e807f0d621a441b186e305b60792777c68b04a23b92370ceef0dc13c4e0b580f09e2309ec182415382a63be2771c01f00991b1e3c986c68d172a147728f091e062be404a8ee304e2014c11f865d0cb61964124823d162a005400c80251de62b740a2805d0d4a1a2c3628367011606240c28403170a2b145bb8f0f817612ac0964f098cc6197c32e865904be09dc7844f0d8cba3b2a785c25f1e1306ac11e4f0796ee3c162128b809e0705ec32e8f0184e20d9a77fc68b1dfb1b540c94efb83223b6e03f8edb0da93be632e865b02753bde32e8ef582f60d9a779c18106c93bc6078804d0d763bbe3c8869c9ddb1e4c35c470f80fe1ab4345870f064719dc1914eeb864a075a774c7970ef53b9632e86591dc91db63ca876c9dcf1b9403f86950d693b8632e865b1dc13b9613b823883bf3b645c041d783ae00340ef42ef8cba0bbc1b14ee382c6197432d816502ce2b745628ee1818e04fa76fc28b1dbb01fc37a8edb8f221ab276cc0a505161bd434586ad00fe109c5b74ed7806201c276ac43316dd3b4e040808306d53b46024827b035207ca767c04904f606a40fa4ecd89ba142a765c08101060d9a764c6771d8f1a0c4474ec5801e00640ea43658cba196c09f436386ca02241b14ec38cba196413f85ef01160d9a75cceb90e2506ce0d981b50c5d1a6634c878c9d8304041824ebf8252052a380c7950e013af631a8ebc890719141dc84829d7b0a9c1694ebb835a006a385c7970e153ae63cb86fe9d6f18cc15480e505a53ad622384648eff1dfc3084eb38d9a1cee3c4873a8e9319b42ff469b8d361d2425647198ea21d5438c4eb18e6e3abe3cb87489d5b02c414b4eab8346143a754c4af0c221d343c4877e9d4f120c752c7370e871e5c3a14ea38d9a1c0e3c487029d43136c03481a102b93a7e0dc8279046d3a7613b82349d3709d411b4e998b7213341fa84169d2f125c74ac44508c53a4e005801707593a4619d81ab1d1f09dc11b4e8d8356093c11a4e8b9d16354c1e38d589d170f6c1e58d509d133a2460783c718093a266048c110796300a743c6e10f221bd2604c3db078a30220d7c33d05520b420d6c1ad035e18ba742c65914c63a0e21c84029d0317ec30182731cff10f40474e7d818a117273dc4d3083939e626984209cef223419f89529ceb011405780509ce701140284e7181ae071c00d44918922187c24544f394b612ac53144f189e6022c2784e6f83a6072c00d4e6d89b619c2735c279047139a60d882349ccf0f942d247598f2a1d62732c4d30ce1398e316861f02fe06041814e6187ca12c272fc0cd027139762278451003520660e788189cb70a941a6832a83f706c413a81fa9cb3396418a831f105212744124e599cb20c5c47f849d1205396641e849d1081395e0f183130445) (q (ReplayFast.packedGroup 6 0x6944ab448982ea022c7cb8ee70d6e2c7402a86270c3605e40c384931f260444180890109562c4c5be8af716b61224541468f80aa2e047e486a315f212262048099004a3cc20bac48902ea2b745658ad515a22d6c33086270c46186c32f856b15a615443478309153e0b9420e87d48d1f186c0ba86230ad6122456e8acb16d2290c56a8ad116b61984313865f02220c04567841d05ba1fba244c4891f8a3e4c5828025163601040ba8f6516a60154773865d0cb209b411e81a516a20e0c3478ab1017605ac004868d0f261abc03f809916a91a3e58d81750d162d442a8861b0c4615ac5b48a531f8a2d4c5ad86630cc2197c20e8b5502120434204815f14d21f5a244c16d00aa05d477386270c46186c2b5848906121a3c58f8ab916ee3cdc1728fec8d1f197c3308b5b083a3e4c13686590cba08e411f823d00aa05b43db861b0c4615ac35b8b1d034a1a3c3f7891515523f345908afd05be102404c802516323cc408c8ae2922b197c330841d05ca2af45358ab7081225642a8835513a91fbe5ad86590faa24447e687ef16411f5632d86590faa249a488c6590aa22d9453d87ef8812245c2e8891a8fab24d41f289148d1f01545628b811f921a8c5b780bb0d1d1ede35b8b1d1fe1122630d81750c4615ac35b8b1d0cba1964136823d002a004411c823f16b63e4c33186610c4e197c244841d1fe202bc088808f06020414084810d09d6057c53487b71fce1fbc7e68b2516422b8c28187d508123f8a3f7c2dd16822ba45a38b4b0aa2140c3f747b78cba1efc3db834f0f7112260ba865d0cb209b411e84890927186c311856b16d2196c5258a6714b213cc5078a6282eb197432c826d047a2d6c5b486610c4e186c32f8625083a273c21e817515b62b4c5688ad514862b2c56b8a6d091210241848a9f09260b94240891082eb273c21e865f0cc22d6c20e865d0cb209b411e8b690cb6186c312817514a62d4c5aa8fc516b22d44244840909562ac424989cb8902272a4e7c65d0cb209b411e80111fa617aa0bac05502ea1964136865d047208fc11e8b5b1f262c747d28fbf1fe212244e78b1f15722d845b88a7d16ea099c17280bb090202647a349cf9f4a186c3138309163a01545ad865d0cb209b411e81a5047208fc7c9891312af02ec4ab84ab1201255e5be8b6b16262a0c347c383004a102404c806100121a3c35449138cbe198420e865b0cba3ec455e8a6b0812255c4e7835512253fc65b48ff114b5122600a80110c4e186c3128111060212240824ff196d2292c52f8a49147a099c012840901323cbe797806082eb3fc45688fa502e93fc67d28fd49fdf12ac7d882e5164d1f063db83510f813fb633989389fd72aa416e8aae9fd3143c27a4fe796520b745a74fe596d229140518a5e9fc72c7c16e8b429fc3109456b4fdf9f022c6a7eec373032105d60b8817515863b8456d4901929224027edc37312013c867908b388dcb3edc7df41e980fe1ab43c886f50cb219740f486e505b606944a4823b047e0a2a7b0c23f1ec1285e2a98a118efa1d92505c5f51415283e33a8551141d282e32d8659142e28442e88a0a9ed3152c7b4472780fe1c9c3574fd9887a2df27ebcf7f032d3f560b6816f16b107a60f4807e9f8714040cb4b6996d23f0c5b247278f261c9a5b4c3c907ba2da27e9c6590cba08e47e8c295011d3f3e136808e9f9b2d6c5394fc596b629da78bc07f1e2e03ca4bac65f0cb23f124b9c65b0cb2100a4adc65d12e625d24acc6610cbe0164204841d0cb219744ad895f0ba225627e5c04904de023a7e4cb5b15093f1e042808d052d3f1613e85eb0bde157c3014fc3879a2dea7e0c43d17013efe7df8b61084a2d927dfc42d084e2dc27dec26304ce2c5a7ddc2790bdd3e9621e8f978c46186c32c82731f492d6e1368f968d171a2c5ad4fb984fe0d9a7dbc65d0cb209e411e80190cb610ec2014fb584f2023a7d9c43b0806006413c823c9f632b0c2558ab88d1f1e0c3474faf8116020432d865907fe01cc53e84ab15053e9e0408089052d3c1e7d38b5902f62bda35bc6b71e0d3eb65ac818715613ea6356807e9ea73ea4147443388662b4a773cee704d209ac58d4ee79652099c5ad46e59dce079a1aecf5300fd03de0b186e50dc61d4c3c186c10e3603dc1ae84e512013eae21a8aee9f5308fc11c4fa38116196404485eb0bde188c30d8fa29d0f098404580890cb217bc2f5854b0be2079c74382909f4f05f40c48aea8efb1e543be86109f431974417881f869e207a4b6cadb02fa2b1a4a4c65b0cba3e841a6835112d9240632d865d120226941aa89489e3f00f4100802100993bc635086f89dab022432c865d1e511a8e7c98b14800f0dcc1484003807a1a8c3a986e503ca001c0018ef08d4700f435186c11e3d1bf621b8ed483d31bf40f44fa58bde17ac7d1c5f90acd3e8632d865d12560d3c4774f9f885e01fa7cec42908662d927cdcb2d05ca2aaa7ccc2730bdd3e4e0d58f928e4b1c743924f978cb2197412682389e5f3cbc03f4f958066094435cc1ab03a9034e35c80d29eab196c32e8f5501e202d409e4f938cb21974124823a85db06a41764f91835207527c7c0bb01e13e3622484df095d3e2e32e81811e013dde7bb807e9f13177c32f85fa9f0f08fc7b14f8584be3e0e136823c9f03196432e8f7a8e2b1e5438a4f7f937a) (ReplayFast.packedGroup 6 0x23dc1a7894083d3189c30d8b1703d20c0459582dd06e219ca0efc493069e246a0cacfbd02da015432c865d16722ca45c08041084a029403f86b10f061b8c0ca8fe7169e0db410281df1ec207921aec11916d2196432e8a4b1e2a297c020807f0bea1ad4356823f0f2208ec37a81ab1e9a0a420f4cb69023229320cacb690232299a0bac00702c63ef40b680550c4e186c32c865d032a02240ba8b1f16622ddc578804106e602840f48b75030e0c2455c890905ca243c2ea85cd1ea505d60ca808902c6001c313861b0cb219740ba8187061208e40d2825106ba2b8c5728af915462b8417281fd1f4219ca1aec23f0c4e186c18489011f7a05b402a835d06e6028448483e706ee108c554803f0be60a3a211c90900820a3c76f85cd03fa243c1728aa686ef2ca458a804103fa3b7a1aec6270c360c2458b8b391f360ddc339417582c62da40ba87bb149906560b180071f7a05b402a865b032a2c7c5988b7715e201041b980a103d22dd4244842309ea1a3c36d87750d660d72211c4230d2912265988af10142015433186610cb6196453e815d034a051404687d30f9e13d42ea84fb1db507a65788b7702da015432d865d0dfa19d403f89a512aa1ab409487910daa06420cac163000e3ef40b680550cc2196c0f48175032a12245718af91fd201047d586590cba023411c8af3047e094405285f515c207f476e46738ce6243a244cfbd06e6122459486230c36197c2ff8b2101ef15ac07b448981420dcc0b680550cb60104244843100fe1ab43c886d50d2a1a3c27a46958082196432e808d047208fc12886951dbe07f45874489808202841b9816d00aa196c24484f50d1e1b6c3ba86b31e0a01fa347c4fb032d122602086590cba02347e08239047e094476c81fd162906567de816d00aa198c330865b02ba069404684f509f213ec23c819515c62be47d58a6f0082025c03f86b10f061c8c7938aee832b05b402a83730142122453981450f320652244c16d00aa01040ca8145150a10c403f86b114f61e0c1c185510e460eea0cac65b0cb206520bac00709121a8c3478175164d1a8e313861b0e422bda347c68f02ea0dcc311861b0ad62dac2a8867313751a3e313861b170a12ac3db448996d2196c5338a4509e6298c1b98675134907a67de8b69149a2c5c5728f21167205d459b81e90052029c5b48e73149907a6020816d00aa196c53a809500fe1ac43c18723034a023427c8479165d0696331865f0cb21974785823882eb189c30d872081ef17d44db400782c63ef40b6805516d2196432e8279047208f411f81ab000e03dc37281e914b62c7c5988b0b16e22c7408c81fd014a12245a140f78cbe198c0b1865904f2197411c823d0356097c00380a9034a00447de86270c36022c0bc85ef0612152c0ba8ef702fa05e45b48a4b09e6298c7a68a41008225240f380bb05ca03da0f4c65f0cc6058c32c82790cba08e411e81ab04be001c0548011047e3ef40b680550dca023c21e8b1d0d4607a408c868f09563f645458b4d014a12261b68ede83d3197413c8659047a06ac11c823f16d2292c2798f151e9a07a47b48edc800f197413c8659047a06ac11c823f02c63ef40b68055000e2c7c5988b0b15e201040fe837301421b9476f400782c6196413c865d047a06ac0d28011001a001c040817500a22da45258a451e7a3d3402083731d0d05d6008800d16d2014452640078cbe198c32c82790cba08e411e81ab04be0694008823f1f7a05b402a8b690dca001c21e808f014e1f6c52640079f7a05b402a86610cb61f5c3ed850b163a001c5908ae302ea2c9a003c05502da3ef424486b10f061b8c313861b000e0c2448084ab1fde2c4c0fe81e4800f01540b68fbd09121ac43c186e30d5a1e4437a86590fd2152c2f485f1000e12ac088868e800f2bdc58980a103fa001a3f4c1eb03ce0b740fe811116051f6e5b48a4b148a3cf47a6804106e63b7a3ebc6610cb619745728b370956142c5998501133e25a41a78a068fab0294214807e8d472da452686a3166d06560ca87cf0f921b6c1f38f768f77189c30d8b370e4312ac347872112011ede7ed868f0e43044418446b7884a3d02351c4ab02321a3e313861b06022402244c48916662bcc5be80a11f3d1226212807f014a028c572417586e612ac280899e82c7189c30d86590cba18940ba808902c612245688ad51596015c02082671f462b747c98b5b047210c45648a6d047e00943468f2f012a25b456384dd0cea05e41848a9f15b21234172847d12491a362048ad68927196c32c865d11ea23bc1f288e8891301540ba816301162c747cb86b71dce12245a98b1b0d162d4476a83830aa2124c55880bb1f8a3e4c582802500121a343c986af0e4201fc79180951e0d124e58d808b1f2e1a2c5a885510c36188c2b586630cc2196c07781791f5a2bac2558fc516b605140ae87e88913186c0ba808b1f2e188c2b586270cba122458f8b771e6e124c1848ab905ca23cc49c834f120d124e5b8866102f2061c578850b16ea140433a8a1c891305d40458f971dce186c31384890612124c0be8b5b0c36188c2b586b7163a198c330865f083a057434786a3164229cc571840912b205143dd83550fb51a8e32f8661083a245448887d48927189c30d8489061205d458e80550112196432e8f9316b608e411e8913047e))) (q (ReplayFast.packedGroup 6 0x186c3138063060a06141b3406385b6001c781827100ae198c33086590cba0bbc1b38f39031201fc0318f9316b63b940ae823f02a6045c5348f7c80c701fc003865d04e20d9c0c48f0305de3ce40ba80570696198c3308f9316b63b941ae815d047e00340a980f1022e3d5453486bb0d7a1e443c186a50d92018c5638f0f1e0d018e11f805702aa29b4346806282ab015c05d812d1f5e0f94031c09500c5054e5b48a43148a13cc5248a3d017600940a2809500ba04b435287910d8901fe00382ef0cba09c41b38189153e3ec47818aa30cc6198432d8b5b02ba29ac0a287c90cfa1fb2003cf810c4e186c0038ee100fe0c0c0b1815315722cc45a98b4306da065458f41539f02077c58d807f03be2cec0b18b2d040a001c0938f6f05c2196c0aa817702a6189c30d8ee106063d7c078882707ca208a0efcf81000e189c30d8ee100fe0c0c7af815502ee054c330865f03d210740f54155800e058c03f81550c4e186c7708303024e3dbc5758b3b165a0de47ef819585c208144104155800e01fc0aa86270c363b841818f5f1f0206520aac00700fe3b840aa80f18cc2197c20e407f82c6001c5b4807f0232296c529805702ee3be40a8814102a63b845b48a4d14823d3c51e8a3f04c600fc0b880231f0e017435387930d5e1adc52f407f9f02058c0038ee1024e2da40ba807f1ede294c5a98b1b15d62cb40b3811700ae02841308a93016e2d5c0788ef903062d647ce847d1e2d03c65ab8aeb163609840b3817502822d5405080570d6e140c77f86ac80ff001c770817502c62da403f8a5b163e2cc47ab8af11572045c17280a106e62a641b286bb16e61e4436a81970a062dc203fc0071dc2189c30d830902c624047de8f5f02ea015c1f3837502e2077c040809101e201fa0efc00702c63b84313861b06120dc40ef8e7281e33b840ba865b0cba3be409f8141016a05c435686b10f221e0c36a86bd01e20b9458b8ae31e8a3f721bacee115462aac0b480a106e601fc35687910daa065c0c88ac109fe050456181831df10dc64808f5f07ce015c7de8ee102ea2da432d865d1496293479e8a41148a0b940b8837300fe1ab435887910f061b5435e8365147e03047a4813c86cb02dc07841639f02001c32d865d02c605dc09f801506bb196432e8f8283d707ac48041e983d23faa0b1c00702c62da45298aeb1636049c7b78ee10c4e186c18486630cc2196c32c865d0c4a2d6c136823d002a0d9409e818302c22d6408b8b3b16ae142424682e11cb213fc4964195832a24020b1c0071dc2189c30d830902c639d40efc02b0cc6198432d865d1ef106561f2819503d2077a0aac155023d07ae1f281de83d30b7c1728b1883bf077c47d419595522a8c557836f05ba23ea0bac03f00822aa20b1cf5f1dc22da432d86590cba292c52d8a4514820104133805702d20b940b18a6708623d8c7c98b5b04da08f411f8a49147a005404a80251e5e0d941f28183125619d4531416380ae01045b486590cba09cc52f8fe5084a01fc35887830dc6058c79481ea82c709cc5b486590a9617a42fc8a650a9e2962003cf81000d03de0d481d8800f189c30d865f02c6001c5688ad5159a03dc0ca8add0bfe05d41808acf06da0dc20cacacd15ae2da45218acb0082015c5688fbd032a1adc0b8810d153d06565b48a430d621e0c371811915962b445678f5905ba09e449e417596d2046452140f7800e2b540b18ad11f7a2b34563837302ea065456e8acd0c46186c32f85ff01ee2b5a0cacad115963f8405081690082015c03f86b10f061c8c0ca80a102d201041b986590cba0a3c11f8e6a832b10f432d86590be217ac2f380890a9613e40ca8ad282eb058c0038ad115963ef45668ac701422b5402b816900822b6c219807f0d5a1e4436a837315b62b1c0508fc315ad001e0b18b690cbe01540038a5316a62c6c596804104c205d40f48b550bfe0ddc35b835d0d620dd459d43778d162c6c311861b0ad62d4450585510256256a0f4cb1b165a09840208b6914a601542118119167608140f4816b091107a632d843d02fa13d427d8b55014a10945b48a53015a1adc35686b10f221e0c399872303d23b74220819f047e10241bb4423965a2c6c1ae8423167512260868ab088472d647ea8b6914a60984020805516aa1f5435883758f061af40868ab101760b84078435d96d204645294175800e058c5a9805515d605940ba8f6506ea2cb457580a116360104130868b0cb219745aa85f506ba08e411e823f03563dcc76e435d811202341ae437596a62d642558b590d162bac59686610cb6197c2ff8b550a1614042fa8a0282eb0dd40ba4051808a01421bbcf2d14ed0146016805086eb10f45b48a53008a0d7404480811dee06921aec6610cb63fa20f4c425087a196c32c85f10bd6179c044854b09f22d440cac4791e4905d65758b2d16b212ac330865b16aa142c280837f133d001e02a816316d205b47de800702ea065452d8b1f16622ddc5b880410856029403f86b10f061af4086811915723f8c7c74195800e058c32f81750bfe189c30d819503d20d74180837506e30ddc2fa837116410dde32e8951138a0d544854371921217d42e68b4705ba243a1aec17516d23d0c02a816d02c63ef400381750cbe17fc0ca843103d20d7408c8b690c4e186c32e8a5f0bea043c1848a4105ca) (q (ReplayFast.packedGroup 6 0x2c5e327862e962b0e64558c5150a61181e303860915610a76192829c962705ec52c4b0f8732255a505c51b141613ca585c3f5083d2c16356875e936f13142a0803b136d280e28a8a030b412c0e15680db05ad2bf628a87570d16168257cc14f1d66119a57bc1bf0506091a579c03500f12bc628a8533133f267c3b04aeb872211ca574c1bf0a6d17ae2f58ae58d5e118a571c5bd0ce12b862ec85fc95b73254642814518352b662998ad78d1a1c12568c2a105812b36325848e959313444934ac79922051460b4ac58a2a14ca561c62b05ad168e28a85a2957b3a942324ab98a2a2ade1f285a695631194557c2c115571aec3a045598ab218ba554c68d0a612a2e0df8a4a950b2a145454aa7996a051c6354a85950a325c0a38c3c95471c543864a8b951633fa069c09301a6013254fcd1f1a8e05146354a9988a612fa549c149028630ca545cc87029230ba542c143028a3072541c147188529f66588d1b028e319a53dc275036207d253bc26f14e906de0db81b90c5d29d60d481f4801301040d3800894e729cc27e85031a9d29ce71a85011a9929be058817b011d29b60588a6b82fa023a534c26d0492299e0d5823494cb29945f1820b1b2d299610e820504362f5a4e2c67f1389298e52f8a630cf219f44e14a6394761a144e34a5f8cfe19dc4e2c683138903a626a844b01d1296e28a853487d312ac1f44061804a018252cc277011d2956138836894a700ec00d46f78a460a36326862e80c3102412080610dee0a32528c17f018e011a26dc1671e3203d214ec2a7068a0b4a03ac0ab00e90a6614e8083053101be26d806f02c12936268850e85bf367c16f8cd49497144c2994a498d121d5a522c7590a65290e26a8508948313443384a3f89a211ba51ec453098128760608136942309dc1b44a0f889a11ba505c2791d19281e2da8670940714c44eac6d10edd273e161860d0a690ed62de860287570eac00783b4936f0e141d6499f8d760afa4b6c62b0a8d25a6273850692b71a3c20749598996113423849578e721d64298860b08c5254622684749293073c16b49418c9e0c0a49ec0b10a0e05f474049358c5213142a0803b070e0eb2493c44b08e1245e15382d48dd71a2c37549158746151a489c64f02020c0a488c51b09e5242632781010919240628f801a91f71d3439d846491ef147c28e801a91eb0a4c7e841a1867e19c20cdc1a10336023a477c0df08e11cc639886b7048923a638986ca904f0a8c1974823835608da3d3c5150b4d1e7e3cf867d0f4d03a607484708fdf111c25847ed801607523f4c66d0cde105a3edc4cd097d1cb6508855480bb0644396805c8faf00d403947d587fe100c1c28e788f9f0b3401b81da8f9309941358c588f7737741318e1c8f33008c01f80950f320d943dbceef0d491e660a4805c8f2f14842794795812e102c01386f48f2713540b04791805201ca277c4ef08a604123c4c17f018e04da3c1c4bb1cbd1e0616f8f1a8eff017439681928ef702bc3bcc02f1ce51dde22984c909ce04123bac1d703b20aac16947718132009c206806082eb14a40ba476b89b219c23b4c25b0ce11d9e1a282d08ec7134c20b475d8d420eb23adc6db0e9a12b2370c447095907960d38f1f0dc207923aac2a705a11d4e21486bc8ea309c414b473f8a2614d21c9c18907251cd62ed808e8e6700ec1d6472f8326017c396cf350dad1ca635083b0872709fc73f41c587260712391cf4b03251c86151832a8e3f020c04083688e3b00641d746738d7a3bf22ebc6730bad1c4626b867082b7056c038470984fe0da2183c05d060e1aa237ec28d0d0a0a2a350c389070e18ba183c6a100990bfe17f8621060d1bd60298f2e8de7025479846ef81c239c2374c56d1d111b9632e8e9086cb059c1b246e387ba302236fc65b1d09013601e804c83cb01040f2406180a60182096c05502590176029805c8777010c1dd412f80aa04ba0f3c04103cd03ce01f80f281eb00fc07a43e980ae0fa202fc05300bd1b6e3c4877e8da71e243b346d18f121d6a364c7950e511b163c187108d7b1e447d440098f22002235dc71f0e111ade38f86f28d6b1c7c37446b38e3e1b4a358c7550ea11abe3aa873e8d5b1d5439746a78eaa1b42351c7790ee11a563bc87688d1f1de4396468d8ef21d722eac7970ba91a2e3cb876a8d131e5c3b146758e3a1cd2339c7530eed18463ba86da8be71e4c36f45eb8f0218422eac77b0c21002634480088b6702ec01f8f128a870cf475b44c58c62150a16ac63505a90b5e31a82d683e701240f941f7809207da0fac04903e907e602481f88677197419d44718c6611c2260c65b0981130e32d84c2897f196c26241058cb612fa023c0470209150631885408a9318c42a445458c6215122a3c6310a8d11de319847688e718cc239446f8c6611ba23ac63308e913ce32c85b285a718d416942d98c6a0b62168c63505a1131e32d84c680c70f8c03141af8c6a06ba249c02d1ce907ee02481fa89132da4533443396d2298a211cb6914bd0f9e5b48a5a86ef2da452c437596d229521b8cb6914a10d765b48a4c86972da452542ef96d229220f5cb69147907a65b48a4283bf2da4529419596d229920bac5270035058e2dc867082ab1de43774153813a3b8a078c5b50c0501fe7bf819080c7001c7c580070cba0d8c32e800704e2) (ReplayFast.packedGroup 6 0x3e7e22285d49f3b03447ab8a5a9f371a0c4c348038382200a61fc5170ba230fa480c549098a0e9c4804f9985420afa56bcad705893e5e7cc86029f2719341824f9188a624227c7c58716293e2e2078b050a693e1e2078b0515613e0e2e485fe9eff00cc03c4b2187162c8244cc8a10cf622627a9c1c307363d4a61ec019001e30f27b2c08d010a3d927bec05b081d3de614085fe9eef185c3384f738386016c1224f6f8d760b0a7b4c26d1d093d9614b8ea4987b0e341c28c3c9ec30eb42a347f38d021fca7afc0d11ebb3d2c76ac6831da93d5e3af87610d761abc7ab82c29eb307044264f578c1e119a7aac63b13393d4e6198b05081d3d3e187884a93531a044d44f4d9e763c1a7a5c7fd0cfa1f427a4c9850cfa2762329c6770d063bec4c387d3136a0e6c06885150f4e1dbc368873b0a62194c2344f47898a16ac2fd4f4586360c744234f43863a20e27a0c5190b2a1312404c31f10113cf622d813509813cee26485069e730e6c74a4f378cba0abc37b4f319c36385c1de8e109e5f10ec2f747e589321f92796c27f0bfd068632e81a09e53164c2bd88669e4f192c2b54f2589ca12b2791c08b06d13c863b786d115613c7e0cf8f068e331c6433e867713451c664d2868314310cbe38c832e9cdb3c6433e8e6c9e33264434189ee9e2f3c1c78ac4d30a0d3c4e79d867d1eb93c1e7838f0f8d023c2e3418677135d3c1e77f867d1e0b1a1c50f4eff938e19ec4d64efb9df63bf6341877e9df7239433e88c09df31a8c3d34ef7801e076a777c10709213b9e22a801a9dcb04042484eb99d721c82771c4671dc31abc3af4def871a0e142a0417f84da37ba063c17f018e04e276fc7870e021ce4160860f08c93b6e18c830d105d3b6600d82b70dc7115c31743e187c21b8a758c4470fde3ac42314ed58cee1f4a75bc319063621d2759c6130ce13aa62ae8fba9d4b10ec2ff4e9f8cfa1a0c4bf4e9b9d3619f434389e69d37262c33d8990987f0ee42a945a98a2e17442d445a78db61dbc2d348d9987e2362748c3991d2d3a261d38e8783a2151a51bca370cf219dc51a4a37946e28e2742c2790bfd39fe0bb808e93531a0c4d444db807e136a738c687132239b633b898e9cd319dc4da4def84f217f26a7c1ab03b51fce33b87f291b3235c33b88d8990f128c24a88d2987f1a1c60ec8c10eff19dc461415d89aa057204ac0950efd303604a8c0c96d318ac6a74b3b84162cea505c66d14152c2e2668b0a963318cc58c4a43833e290a537c27114dd2b762df860295ab133c6f744f5830613d2569c183187d2b2e0118c1c8e1306243844365807e0d9236fcb690dbd1e7e02a805715aa2b4c7c08acb1f6e2b74311861b0f3d060632d865d027a005c32c813b0116100c0c08006922316dc48844bb830612ea3c9c55b190d0a7606e829c805300a43c9478383061e0a72cc5ad1d3d387613a8e689bdf04c42614d91887a3ed23cfc5510ad61e7a545c575151535ae13781f89ac7005400581da9a9f0cec19f8e9e82b702a40ad4d418a3616dc2624d058c5a0c12680c02d1f213356154833d0675325e01b80ec98670e6c52d4aa7954e347a541cc331506341260ac4d108e13046322863b0c8228ca5cec0b10a19160e2c187908dd3193428c856287c30f8437446e387c230443718c1487c32e741f047918b2216344354093803a024a25dc0cd097501fe05d8145012a01fa053c0a70f2132560d581d8985f11342604099813210ac37a4b4f8a4a006a183c1b11d35024e04983068f032d3c1038c2e809b026c026407f82ce0dbc03f878089eb10e425e84f496730d0c59c43f38b72149c1f984f297130a5c2e0829a8bd313541a38b88830b06141b445e78bce02342f44c878c3a18543118629036609bc0fa4c85806a01c262cc4d708e9310e2238462981b008c6064c3f897a04e261ec1d50a8d017604a805c986b11743174c338292050c61a46998d32195a618c4cd083930be1008d6a983b052404a805e9837193c1844c0d82921cba604c62908e91a5e34b84408d331a642314be3879237fa5ebc3dd1be92e761e683c9079e393a5cdc2c517172b5c29b41e5840207925c4c5c10ce12e1e0b3819680c7018c1f3440b981a102c5cb4b859a820f2469f47238e463c7a1f0c3e107ba0f7c72343e19c7e0f847214b7d8a3213125bbc6290c3a123a379c59d0b3614642a3456980aa1bca2b2c5690c3a15925bac3c31bdd001600283ba8ed31da46808147187d1da60a481431861105620a876896e70fd42794b7183823d9a5b5cb6b173a2e1c0a28b9a96d72dac5c5814717512dae0a4814317112d860e1853696b72d4c5f44b598b7a15025abc5130a612d56222848296a70f241ea8dec96a317143384b4f9ac6084c6c84b4d83fa08045f0499f933e292a5a5c2a10382144c52586471dd101be1a3806e968f0cf43384b4384920a5a5a0c4cf0ce12cee10382011ad12ce62e281cf166f25b41684b338a32159a2d8c5af0b62158a598c2af165f0cfc19d4013801e004c00c8e5d08e52cb604280830bdd2cae1c283fa965305a41b78efa897712ec09f4b27836607ca592c3411cd92c861c6862e963f13341f684ee8f27029c739415d868e05743c980c1027d16ae21d85ab071a0ff23a7c6a30e9d14b637f86bb0baa1e3c2968656963b0a940948ea89637016c57c4b198896)))) (q (q (ReplayFast.packedGroup 6 0x3b044a0907f84f607d24f2c9e5097d41f64bf834d128541ee248849aa0f324440d59062a0ef0a9c58b507587e2105a839c3f9122141c618f8315105d2e165c28bb6a0df3ff425f4f53a05a3d4c4f0506d9d4a0ffa835c55110e141663269055a0ba18ba532ca6520a920de4178837069a213240fd059103e20825e1c23b20c624424a2c94517862cec6b0506991a63ade42e83191335237e75b88de9fb7203445988b1863a20f2405cfdb11620c7c4055067860a032431743df878e0f7c5f450658c9e1b8a831c5dd0469418628d86b909890ab615582ad00354176158905ca0bf2cb42ff4fc189da142a4a2cfc112894176159801aa0b717bc300505986a20d54418505784fa07d2761cec3000d203618d880ca0ab254c1aa890c89c7138c4f8419b96060b5c155801a82bb066c0ae4fc1842607f45e6484190823f0443c8319138d414e5f78dbf040e36827f5c64f08ae0acc317419988921394241415f82c2057c0cc813e9fc73f8c2528feaa0a313547834bcb9796263a760c64f1d81413e06e82d8a06318b418048ed869e0d44476492d925a247a4c5c98b131e12844d6498b894a262a7f1c9ef0942287a76dc9c71ca712944c84bd99bd636f41b98d4286df0db41b78d3a928b363c59d8bd891fb25141aa88fc9797215c18c88ce94cb0d441a788f8916f24844b18e5b132108865328221043a08345e540c38186031431745bb8b761964338421f8c6e40c2107c21f1b1e083c5ec48419fc6239240ec4cf0209204640e8edb1099066e72989ad063a21020aec8d710220c7c45b40678336023c033815ca09b21dc18c89c293ff18e44ff421f8412087c5e648a7900a229a7a7c5bb068e19647f348a79e9e229c460831310353f9e26a8670900b3f9c402504b893e26721f5ce7b0faa0fac7415049893e26225c5cb8b057d411e09884be9e4b3c947305045921a19f44a150438cfa2392820c1c30382200281fc5150b4140f63c38656a03b0a8480e503b911a19f445050399e0e40de26a8f74a06b06fc43c48c5872e2312819d01f048d40c6320864312453a8604284f880230d0478381310ca63a84008808f07da13a456a502f8732162c574502d888e11244ee474f8e9e3982815c64b0c5e2d3e2918b4e862318f418849f9893227e2814c52500353f4e1c88fd2a04f00ec1d7902580320762811c60f095d3ffe4d1831910c13f361c88fcc9f3f3e7c3ab4f218b7e108276ec4550ded17ae7ff87568a5f3c842d1452d814a17d41328edc86230a8418885d50bd614b43c282bf0a5e195a809caab08cd3c968098a5a9007070c4014ee19dc230ca34dc69b0ead21fe1f28f249007200c43f4b6183862d84810c245203f1adc3b0501d83862bc280dc1e30aa940663a785a0a02f006422e501588ce3b845584a4b8ae6292a809ceaf0ead4046770853695cb0e6c5724e2d872a38bc716840918dd403e13e8b26a01b021427b500b88aa39ba804c455071d401e21c83fea00b1154317500387c60e4420b50019d5e12ba7ffceaf1fe12846508833a9ffb10e41fe4ffb872a3a5a7fcc1ab1fb13fde2de8f409feb16f42a44ff38d1e1cf260dc10118353ac61f28eb09fe3111c7304fef801a00641d64fed8202126a146c6310a320a32451c39f0a8d20164028315062e201a402c805063e228a452c8b7062a22927f5c4a713cd24b6250892c9317129c4c54fe99fd2235c25088ce9fd3129c25288ca923b129448e4fdd9fce3d3e7ee830d1e9d3f9e18d831d062220827edc31b063a20ea729c31b0632218a4f2c43909ed240e4818fda8937279425084a7093514067278d5b0a02394a4f2c9e5094a3f9a4f2c9db093e27927f3c49713ed126e24d89dc9fcb18dc31e863912713f8e461831f10393f8619d82b5856a0adc00d4fdf84ce07927eec82d063224327edc92d061a26b27ecc26d046d2b8e3188ae29fab18c432e82b50a3e18ba78ec03f1e393f3626c8fcc9fa7110c237490386220c6c4814b258c62170c59241ad835a0752792c4491e493f461c284009f9b037c23b4fc98b82068275bceb7137d283e2658a0e9f8b09bc2fe4e8f874611ba292c64d0a4a18ba270c4e509c227da406c31f1019194e747833a87b70f6c3294fc3811604e21edcf0707af134428343cb87b60f5c1e58e249f830c6c18e884c9f7f132c226846f12b23ef61c28039075d3ede2de85190b2a15027dac98700b6223a7d8c64b0c5d2b5e56b8a5a8da71dbc36985549f5f132c226803b006e11d261ec5bd1879194e3298e6c962b0e64572cb1515ca1d7a7d6c39b1f393d4e22289f08fff070c0e087fe932b1a0434184991329269e3408683134d3d361cd8eb08ca73d3432985bf08020ffc2e0808d003208da78bc1f30ad52c9632e8b248ca7194c7838a4394863d72764ca2d0cfa26ca4abc39b12ad194e3298f12982f051c20746539e2e194c7a68f6507fd194e3298efb1e9a3c5c1ff84011d4a0e341c282490a8e3b2433e8f491096305c4d94ec99e9221e45168c17873607047ce46539df63d343298f170d0619dc068814107c60ffc20080850032005c0078c3d00ee07740768ec9130e016c7a98c17037a21b2329c1411e9a0f8c78b83ff08023a941c683850492151c3294fab815201c27d4c31b10853e9630986150ac53cbe0bf8f2e9f4710ec2fd4fa19daa1ff2557caaf08d1) (q (ReplayFast.packedGroup 6 0x2034458ceb7063622c2406c63511a6203445948d187922d9a464c6130c6a185c86388a6852318cc31a88d11191027604e820702a609847788290918b3c1c46286331cd926564f481c110ad23164ca84a1033e3d7a230c4611189265631a8efa91a3321c46844a1819e12840928635132a0c9a4edc1c10f61265606784a1023a04044ed899509461a1c4cd4995819e128408e8101132a276a348c69110b52656333850f132910462088b050a6d26564ca89f693b7033c250811d024a3d444ed86331ce1276e31986351d1e276a250c4a11ea2406a250c0cf0cce19a401481610a1e18cc31a8fe901a2128425287f093c718d4318802d1a9d232e31886330c6a278c42a81c11195438628990a59dd214c20f3c26103cd3f060ce8fc0a06319dc76d48cd8d064122462c6310c6618d446288cca03718cc74d4f518cce143a753c67d140109ce13985fa927b180c49e850e9d1f04041934dbf845608cc0ec4da18c8e406a6cbc1f91ad617f23b5c633068e1daa6c7c1c1061e0a845784b278ad62c9c17b862e964f09ec5934d8d871612e42014d858186006a5e3cbc7079a361238ec00d0e393626018807896fb17140e78b7c9af317142624d6f87aa37326b4c4d71d1d359e870801a84e710f41394ad587ea2b526b0c1832149357e2299086807b00f401f8043174d33f667e8d890856361267ec427086a36323e7c1a90f9d327622590c8992718cc32d84cb0ce1323626484d50271320e8448385000d1a6e2238515073614c41f2869a920f2b24268803908dd1bf674a84451d4d0cae1aa82a5065515de4838577028e33f237cc241012e3d4437c86fc9877170c2a44c2d818203142604c1989b211d24a6c5d90f2d241e0a48576843305240a18c2a842b187c8184211937625341aa8906841b06a417d827b03e5082632381e321ed080e1068203183236fc0fe8da08407082410a82031b1d08266b482091ac10836108821d043208346af4211983207fc1088d96983335bc6b382051af128a61cb853090df21bc60f45858b0a3062510cc23191a051464e486f9932051464445859906051464945779876050c616456f8aee161443588770ade21c2433c86b1036070c4004581837a06fc46d457794421604434857710cd16062b8858110dd28862be85890b1e28820d6c02d035916162c28a290af2288a2c2c5750b0a28c237dc58b1451184630886faa21706dc11a510988722caa883c4a902710e261c483ae999705a46655105830207a2196c2a506593f5e0c181369e37059c7eb8f1aa20700b40ed81d50b8a150213ac1b104ea07ca3c9c79314ee151a1c6c38d097e13042a283851ff909f61fa87da83f309f40fc510181a22b420eec03b03b943fe0f781d4a1fb0ab400d80d705a543ee19e82d6a1730b4433684c491530c9415390b911510e3631484c1097e0e347fe40f385ce0ba40b880f2a1f310e41fd50b78c6a42da840cea50bb613ca5ddc66f08e12e8e01d909691530c94840454d8aa215346fc4811902222a41878319121d22a6461831311512e4e0bb813695972eec5d18b9306ca2e9a3dbc1b303ed08e60ea841b1d3904b605c8165025906e611c8235037213ca1b2cacb0f6e0d92617c4cb185d0b961728dea9f1b04a47c640bd817a02dc2324bcd979a15445f44a499492155a87bc2a5069a0b9a3eac3ff0b7e1f5287ac1db03b2432e1a182a7064a0b4a827c345209d42c6269850ea08f133c82348ef89b223ba744c5c71d113ece2d78fb2922b170c48a4b0b8b722c2a84cc4c921611c8e2e290ca88370cf484c409b81361c8a20cc41b0cd61062879c73d0d1a2ba2878c7590a6d43be1a38fe6a1db03447b650eb81ca3052874c3430ce1439e01c83ac9d473afc7518f6c84e709cc5364f979f2e17ea872ce1d0ad5438e081848ea1c3417483250df81f20c1286ec51d0742150286dd0c10cfa280424b89eea18343044c7436f86de37141bc8d46914b240c45250d98a92131428e83ac938326ec28b89c0a1af1b1c34f50d5860203f41b350d3804605a402e50d1888e119a867c18906cd24b677a811a923b247449650558c9a397482a413f889a114409f50cd8802001a865c51f03921312857c53d215d28162ec85e10479138e159813e89c313842718a04a0fb41f44e350c98c9e431e080848ea00b147c8474c118c9e40124ffcc1113fd431612f82930479430e66a817b1421430624b899aa17f19dc4204f43918e0c6442748af9e8622ba85ecfff11a942ee0ea90b983523b0245ac8b5063a20fa85bc2a70ded3b6e3418edaa16b1774859c26d0bfd41262529048a163139c51e50af8b7a1082856c65d06823f9a855c0df12b142a61dc8a008f1f1aec3c78656a14f0e8422784748dc7192c371508f8b7a423a848c5bd0a8e00e484850a583120cea848c5bd21223d822bdc5930af621ca851c26d04712c5e2298b169e8316f45348f40a14309b411a509f9aee319c1208dbca0c3146c262906100761502570c5bd0b2a2b8284ececb0ea1426e0d5823aa1330aa416947ed802a1fb284bc385003542561c28ea507f5424e200851d21230e142a3508f801a00647b0508d8b7a17ea845c0ab20bd3f8e33b8fe2a11325cc003508787160fea48ec4a71239402e31890770c624194805508597da36f41038d9e9d430204750508390e20c6446e50818202) (ReplayFast.packedGroup 6 0x43f40708ebc8aab145c2e88554a11f264406887d28bdb13cc13c85ec84e709cc301507d89ae11ba245c44d1592139c24581070a1941963f68c96a0670a8c1614a5d86060c1413d8a5ca05316f426245a187ca1d3c2d0500b82520cb27f6c2a72015294e2db8a5296bf04047628b5f20ba42ea7e0c2a50ef93d4675e875501c203da5c5c67910f12c2e1518b8a9543170c5298b0b035600cc1288aa083f3157c0fc499f8ae2267a773c137027a060c0824bfd97fe10245fe4d8d80721ca22b4c40d084e15a2217c0a900ed0fa621783e89a630e6c80a4d2b818a3b9a694c2a7216e40a262cc8f7039e2aca611c0c1027105de0608177027101ce0188072976b073c0cdc66b0cde066c4b6c96d05ad235e47688fe914b229446b490389c2287a46bc90311ad2dce2dc8b729767006411a823b04f20fca5d8cbb117662ed41008d309767084c0fe8bb2976334ac5d882071a51308600a800b03b1307e8198532981f16fc7324a4583a62a522d8c5b50b622532503c659140d1cd62ee87348dcf29143734c0186860ab416b4bd9873614c25bcc3a518b12d9e153832501c20b52489c2a7064a244a5aec101169207bc0f88b6316ba11542474b63854e0c944898755035e0d9c3378fc096bb0c945ae8b5f806e00b40904b5d8036035c87a4b51898a19b43aa4b49854e0c947604b4385d607bc1768c8320ca24ca584c1c115e12c06153851920163fda4a4c34312912bd60d1850c95db17043014a6b887229aa271c2af09c52b9e30f862d06051b4e3188b508b5316a428b86d295b723441ea8c04871316d4488838909e52a460248a90957f112c6b4419b87420ea4236819a9577196c2668ab58c6a43a2559c5c50a8d0e366a0838c955b126479c4aa58466006a0e6c1cd01d60b5a550c07101063a6411b49cb88263f42255c4ab13951d4e0518752953700d484b4a9787de16e43cb4a95855243ea0f9c08303e52a460d48932896b12d409c4a898b7a17fa530c26d168529760d981f494a7146c2a3440388060ff426684c0949f2cbc18349798cd6180a4b8c3431d79258e02482f90c5e1a840648e5d08b923c64788c20927302b43bc48f191e2307a499c6a114a5247604180850bd923ce21c8d8c91e30f1461145598aba1562477c47111de2872468c8d118020f2471748d1877a0f0c60745778aee2b6a108c21112f20d3449c48cf926626d41a689709197232c48283551295232e1a8834f11e120361088351069e23ca348ca6520f912864c787d101a22302230d05d12810bce2248c90857b0dbc5ec41b5803206d484783b28523295c15e89630c6a0af4453832705222b9c0868aad11962a4417988c4857b232c14882bd023204445448af51542231423f8aec857b0af45a488cb057a2a441488ae7118a043455682f388fe2cfa15ec8cb052218d415e810d1ea22a242508af4857b232c33386130c320a542e0830505e600a43bc8421119e1a4415e880d1566118455f469195361a4454b480d901a0af44688b5f16ce0ef45bc48d188fe11845ae48cf96222a945848b631519232e14886670c26186431a8617022e044c084850f15ce2bd4453830505e62b7c247910e852318d414882db064e229c88a89628d230ef454a42f3805a29e2148c18b0cce143c148869105e618cc7f6891c85e70bcc5bc8b670ef60ef45af469183160a44179811f00560a5473942f38316293c0914291919e062c46886670c62184c31a8617064e0bcc55a8a61023a1f3c523850f14ba232c281848f0d220a4255ac117119e18d419382f315762a740c586130c2e123c55a4abb822e18d4467832705e6062c11f8b01049a2aea580c8c508f22ad633386330a1e126a53cc6310c6a06a40ed44a189420572467ca79119e293e4688a4f0202062c3198a611ea2126a467ca79031618d408481111ea2233c54e8a9102ba140c54d48cf831629e47a881110c6a233c0ae863514ff19ec42044a18c6618d446284a1092a2f2a467cb49119e09245804a7994ae093411f9113222e29fc1e28a79156a1e6454b511982ce11fc07a51178c26186431a8117060a229c88acb3f078a2d12889c6130c32258c55d81170609295e4688a5714c20f1452e4abb95022afc3cc8a9c94ff29fc54d8799157544461cd84452029443e46588b105212d8e23f88c491a323445b183cd16f123461ee88d0a0a700ec1d94a1b806203b24cac03901d9258e31a8327114e2d22467c8c5119718cc31a89951196125424e88ce9197265431a89631195265631889951196126450d81c110c526563188633092a12744ca4a4f8c6a0c9c4538a4e92c7126446b4221833a1432107c221041e414a47dc44711f612b2490c92112c60d344c8496792ce24941a6899ca21b201c3ff8842a1ef16d413685dd0bf90f4e1e98e3ea18f26dc1d54fb188963ec280cc325122d1196222849908c928865418a2099230f9480c84ac990318843158562958f2b1c6404c39986e33e40a38c9090df051c61c47698ed221ba480c5c3120142e630e86212171407e2e185409813135c1d18c0912293f5e00b84590fb63f5c0824fe1803604d47f04e878b8a0ea4743501b8a3e072448a4fe9835e106c01b8dbe9de3141c75bc66b0bf5128624e84a09d1f0e6c5584e71849a2a1a6a7c247203e14d2643c6310b392c162c38842919319dc4ce480d9192))) (q (q (ReplayFast.packedGroup 6 0x1ec249814b0052083408487c91b8634e465585030046052404a47bb89261eec679cddd078a37823ddc49304c63c74679820d078a1eea679cf1d078a33ca78eccf7041a388a779c4f91cba398e286849a86433bcc1908b269bbf015478e438b8c5e0e2c6c24dd9897210e48434d1598f20f1471c840d18fd31e6715840d18f11b662798f7a8643398c4828c22814302841bc8b87043a1b643628320895737446e68ddf1bb2376c68a840709551e560b38794a1af1a242ab4e1f8c9e123c5bb86250c5a359a4fbce3f0bea374227ec47d09fa27da44fc99b138e13944d1428985060a2444f49258c7624926b3cc111acd2e0662f8d3b0f3232ba5b7cb6f078a2e0247fc8ff090211f470b48ff9c3211fc70f4825904a23fc4cd8317107923fe18a831310b9212633f8848904b2094491831f11fd42de326904c88e742d4239504d854e0c941815043802e2b4a7a1c14115a53cb677490ba920b196c317884388b6116400d482b908624c4415831f1209210e421886b062626ca421c317062a210a785c02d03b614648814ee9871642da40cc21d10ee212418d88189cfb1ed473bc7b106321f42471d04d11c538f67a1898490b71264251885a8ac719340d486e90ac603dc0ed8523068642ea4fbcf0b13ed375e213842b084a38f266fc3c51bad2d0e66f847f06e6373a566c64d159a2ddc5a18ae699bf337c23f8e14850f21dc4008287109533fe21e84f8999b0de478d4ccb82922ca2664cebd0cda15023e2c50f02fa141a381c46b1cf904b664b89950a8d013609690d7009905b60b6816b02ce05c467f416d8e0605940b68ccc8e07332c664428b85161c0c3e247118c661c420f9c1f31ce53616022802b1b09307e24b8a00809b007c02640c58c5e0b4c062893294730a9c75e862f08d61ca2024c03b0352076c0ec8343009209d41538ebd1266036c39445cd8b9a28e25b8c4d30c0610740558a6495b70a0c0df8c1e954711ec23e8cdc94cb107464284168b43112409485a0945319b47fb859504ae180a49ec66f0cda24f24d2c7bf0a263ba24a7c3471eb923a621d8b2a8f7f15cc2898a288f2f0c645b8478f82524472196d11d061b2a8c1044087810e3c1a160c78f1ed9052e0568050810f0d1c1a1814b010e1a0c0678ac91df619f44f780d10ff9021e043814b0f2e0d341529121068e0d0c4749043061a0b0437f87130f7e0cb2474c68302951e5e19f8796810f052c04387c18cfa1a0c4a147a98cfa1a0c3d440878cde143c53188e90a0e0cfc27684eb010e068c3e0808e91d30404531864f0922123c276862d067e19b41388a7b061109c61b382711e591f8e25287e291bf005c00780ec8f8319b447a85e10bfd1e5e74f814b8f821e5c0a58c9d1fb91f06331833f02961e5c46f894f0cde0d1c8908ac9019e08fc16086ff0e261f044d287d111d2268a4d2c2c10e0e1a9c33b87d3134a3afc0c5850e929f0a7c15082a31632239a474c9c70252253c64e8a6491bf052c564866f16ee2306083850e8f2f0d0c60e414b8cde052c28345e58bca1e5a0a5c4dd22420d1c1a1833f0cde143c0c58adb118220440a548c195b619bc287818b22420d1c1a1823f0cee39dc3e888c11346263c486812911be23a47ad4adb8cde143c0c59121067e13741a38343047e2b6c18591230cee052e3e9895511862694847814aa24739dc3e888c1134612840a5c12902952b6e19f84ed010e19bc28781a309d6023c080864f15b5408e14985fe810f04043278049010e123c1b3862d18352b6e247881795ce09ec56d47b9a0ba1ee23e0ce770cee25523dfc67d102d1846487867712190a2e38187c0832f05a4050828b0c22065a381c7bf0e061f4a788ce9313291ee63278f1108c11c0e1aa87b88d9b386c1318dda8d97112c51f414b82961b3436587031d5e408c16051218cde25a4783511f94ca28ea88ec34d06591efe1a7834d0f7d40ce3158a5c96130a8c584480986362022555c4e71e29282e2348aab2065233e28d866d098a26dc50548cb9196233a773cee7097d249631e86371249446e10f864912853dc67b889bea18b138450c50b581b2038c00d45558c7e15527d8c6331f613f5e1f88fd684130c4c10450818b6a420255dc5c715751d8e01680f6839b0d0c0e641778b7e1d8a096c143025905460a88176929b16d44a649078896241a83bc4d108ed419e15990669ec31704862452d885614b204bc5bd1ec1018604b806090070aec4015075899a41d2794c63520ed2c5e32d8b169d7716d485a49ff8c6e27fa292c2b10a4938962c38f289a0b0ef45fb4c0381521f5a5ffc0371d7512d601a838508260eba0abc1830182055c25a4bfb897a3a0a411c2790b5e208a56dc61f1a09234656d88d1079a0f141df8bfe95b72b6c5fd83d907a2300a5fdce2507ba2fea56dcadb1c4d2d6e5ad8df49553144c2b884991551445e0728926a22b162c32483b90a26078c2ab511383ea29dc28f84c495532aa474a510f87721bf287ec5c7034143ee2898da0948318cc52050e989a6142a554caa90e793d161c88fb68aa7144c2b9855295b72b6c71f4a3581a211a246fc0d1029522f61d583b1006a39ea40bca1902521ff22e7c8df1e8a205c18f88bc8b9b173451885d1146917362e685cf145d28e65198a3b0b9628e220fc4cd0b860fc41cf841e8df307f437c50bb864a) (ReplayFast.packedGroup 6 0xb40d48a7903e639cc0b9808314ea158c0098e1f010a02040a580491aa200fc27d84ff09ee390201fc02d1ce60124722814b1aa22d942498dcf008a020c53a81a903e6158c0b9801319d629e470f855b05b602440428081007e10dc2188e411c76093c70a84f906e612f478d80bb1a4100fe022802d1ce6020c53a81a903e6158c0b98013009233ac0a58d5102ce00a46398053007e008c2ad864d05b602442498a7909b61af43498ddf0daa02d405b8d2103262e1c65e81411686045c17b8320809301140168e73010629d40d481f30ac605cc014864d0ab603dc02483d118d90126022802d1ce6020c53a81a903e6158c0b980130c9a156c07b804907a233920c8c5bf0bfd004e01681a903e639cc0418a750c9a156c07b80850102052c53c804502120be407c8101120a006c27c80131cc501260b9802d035207cc739808314ea193402285630ab603dc0a5804907a23522024c03f00a605cc0168029035207cc2498e73010629d432680450ac6156c07b802305b6024453c81670a0609940248d1519be38ac5b78cc1004e030c08b8dfb06f233345c380bb0dae1b546928f350d7a1d4c02f8dd71e86392a024c029005a39cc04881a903e60b6c011808314ea193402285630ab603dc13281730a06059c01f805308561af435286d5170e01241e88cb6809300b40d481f3092639cc0418a750c9a01142b1855b01ee045c024823f0ee237241bc8dec82e7008c0168e73010629d402281a903e6158c2ad80910926052c014820d007e064411c8173022e31d46e88d531bee3924029816706f227dc2158253051d05ce0c8802918ea08e40c8820d004600b4739808314ea01140d481f30ac6156c32682db0122052c53c805306ca32646ab8aef016e10ac349817102e635141c08d5486cb08e40c8820d007e00b401481a903e639cc0418a750c9a01142b1855b01ee008c16d809102ce09946608cb70856103401382530de909960b38053016e0d94349842b18f108e671f8191841a00b401481a903e6124c739808314ea193402285630ab603dc01182db0122052c53c8239032209941928d5918f6330c0ea823f0f3109960168e73010629d402281a903e6158c53c80290296124c04882db0c9a156c01180f7041a08e40c8826487030bdc4828d671d41099607782638296047a0c8c03f022e376c5bd8e511bfe356463d8d85018610d41bc816700a61af46ef84db0daa349c24081911c9a05045698783071d03de53c81a90a7a03dc0ed90f50f9e0d0c7c08a3884730ef411c802918dd08e60d4802d03e6052c2498e730122008c1068239010a020453c8053077a109c077803f05b6011470f8d4d02ce136c35e869309021b5405b8e351972045c27b8df109f60de45c34239877a3732106c023008a00b4739808314ea06a40f98563092608e41068cd9008a00b4739808314ea06a40f98563004608e41068043005a39cc0418a750ab606a40f9864d0122052c0148a791582309c67b8cf1199e014c21a85f504ca045c6c28cdb06f20e0417b86a104c50e0685b8ce103aa05a411f828e84cb06a487a853d04c70ef4674420d808600b4739808314ea156c0d481f30c9a024404280810926052c0148a79008a0834084811105f2040415e90f5120a14f47db84f90a1a098c1c583bb070231ec1328c7e87771434663826519850e2e2868d5904ca35721c0c053008605241c08e551c463824728842916510e062868043086a09946ff8b291c3509962fa89ab077a29ca131cde11a76317c6ed8dc5195e36f42158053199508e60168e73010629d402281a903e6158c2ad823904a708fc024423999da124c0a58029041a042408882bd197e31d470b8d530292434a011c493004608e46e882651c9108e62498023005a39cc0418a75008a06a40f985630ab601241298f810c9a0214040814b14f20e040778e1f04723dec36c824f04c641741fc84f90a1a0e2c13582651b810e2e72284fd1c950e06011802d1ce6020c53a8045035207cc2b1855b0092094c7c0864d010a02040a58a7904721b64127826305f233bc1358cdc84c724143178d671de5093e0d4802d03e639cc0418a750c9a052c53c820d05da0bdc1c5811e84730abc07ac9050c5e359c04ace5d093601f6750850c804700b4739808314ea01140d481f30ac6156c0118049808a00b40d48a7903e639cc0418a750c9a34041538905053a02047c08e1d009218bc19e8e5f067501260168e73035207cc68083251e1a0a9c3b1808314ea193453c8239060e0e2c4884023808a00b4739808314ea06a40f985630a96124c0a58f81049e008c0248cf304c601f46ae8029005a39cc0d481f3047e39440418a750ab6193453c8045012a030c71182f712660ef471c409585b643d429e80950f320ef46384095877a32ea03ec07d00f60b6c23f80f50d861c941df83bb078a38cc1c0853d2176076a024c045005a39cc0418a75035207cc2b18f810c9a124c53c826b04ca02541e283bf1b86372c176853d009102561328023008a00b4739808314ea06a40f9856304a63e0411f855b0c9a0b6c04280810926052c0148a79012a0bdc59389051ace2e046c2838b070e1b6420c833709f212aa04ac26504d63712011c4930f7609ac1328023012a08346e2409589263362011c7bb04ca08fc2498023078a335a011c26504d6)) (q (ReplayFast.packedGroup 6 0x3e424b1c0db0035255e264850e92a33a8457a42b38566437a271c343054e432c19284e305a11bd622a86f4927b111c8098f6c9267192c2d8490581ca25622b2c2750ac92406269847e91ff0a941974309855e061c0c18a4f061123de150899e865f0f942248129065e12c247ac15b181d1d3e3a78ab8881b04a4730440b81ca4062203cb7900350a3e147840b080e10345ca4869856a18ba35ac4d91ee901de0558076819b144c02d8ada816b06fc54582830ec21ad405a407f819a01fa421c0cd1b2120760668e7e9033033470f47cf819a24123e4c0cd10851eee0668d6688e703342394095819a02523dcc0cd17fd1ebe06690b48f53033449e47a3819a1ee23d0c0cd16bd1e6606690ba84e703341394791819a2ed23c1c0cd16b91dc60668b008ec703346004753819a316239ac0cd14d51c960668d2a8df703345a746f5819a40aa0cdc0cd03351bbe0668d288db3033439a46d5819a2a6a366c0cd12651b0e0668ba288c3033423046bd819a4162352c0cd1fc11a4e06688f68bef033476c4591819a425a2c6c0cd1fd90ab606682ac8b07033482e42b5819a0ad22b9c0cd1201158e0668b128ac303347e7455b819a29b2281c0cd14b114060668a6e89ff033447a4393819a0e4a27ec0cd1d01138e06686ee89b70334737408f819a023a00dc0cd003512ae0668e5c81eb18d407a4481a0021d5a23fc5c7156910de31a8345140d10d64ab903c80df0374037432d82520cb2218c3eb01522994218807082b7134c2df8f150a1e0fac054815b14ca10c60078e8288531484872401380262b1220cc03502b50fe654581bf0506004e009876087a70f9479c8ef90e790eee1f28a0286f30f8c7a64337802a405a13ec63104fa187c1bc427d819a08cc13e83371d320cd41d3839f1fc10e3e19e8a06826b0e741d28134871701e4579803314a50cde19b827c86f303342db83810a360dcc1bc8aa087030d045a04379874e08cc1998904826b03341d7827d026a2a920bac0cd02e90dce266816286cb16fc73c4321873a41f2147cbfd172109e61e18da884cb073c12f42538b7e1c42127cc9f173e081c650423980b6091a10ec5751695084e2ba8b56841b18b460a41f38992281a0edc4cb12a1075647f8ce2832f13e41eb41738992142a066c7a9019905c66b985511af5059e2e08ab4819b03343d1414184262f5207bc8ff19c103d619e8c0e819b19dc3d040c58c5e0ce488540c3818615fc2c58a22818721ac2b98870817718ac31086270c5a159c8078c80816f13cc13c910a816b15d472b40a1815a1de423b40958c6219747ea8ed880ff18cc061846b17fd017628f81a90989014e6fc8e0107922fba01fc03f158d01160228147028a326a022c8f10286310201fcc390292050c61440238992134422e40138d6e090a002c0050b0e1e442c98868800b160c37d8876800306a401681f31ce6020c53a864d05b602140408493029600a453c8045000a157c2b089750026000415d82a7064a0a744828d670c5e397c0118ea100a60cf40628f2d083200fc0248e8b00ba019e1e083d280bb33a47178df114e60282029c02d1ce63b2c85b40499c6e391c1de8e4e807f12ac66c4023808a00b40d48a79092639cc042800512ea07cc0418a750ac200041538d670c9a2414192855f0212258c66490f480030004022802d035229e40f98e73010629d40028561092602144ba81db0abe3c2c011864d007e075411f801305b6052c014811705da0bac499862f0eba03340378b2f1442281402480530f5e164c3fd40538b2216343d8404999ea356c63e879919890006022802d035229e40f98e73010629d40028561092602144ba81db0abe3c2c011864d007e052c00082af0d42361408f402387424152000c1a9092600b4739808314ea00142af8f0b008a29e40f9864d0ac202144ba803f0002052c067811e800306a40168e73010629d400281d503b6157c50280130002008c022802d035229e40f98e73010629d432680050ac2124c04289750abe3c2c01f81db03aa004c0a58029023e01246c28cf51ab6381c63e86a100fe0bdc71040238926052c6ed8d591bfe0de47278819043a163442540018352124c0168e73010629d4002855f1e16011453c81f30c9a15840428975007e004c01182f7159a0002011c0450d4224cc3178d85019a008a000c02d03aa076c7858a05008a41741c282b3005a39cc7658ae705b6024404280810926052c01482bd023e325c0a0800109f613dc40e850109c601246934001847e000474580490d9a376c6ff8e1b043a065a024c3c71ba237dc2fb8818800333d47108d5b18fa3c6c0b880008047322464783c71915004e249802d1ce602140028975010629d42b0855f035207cc326814b14f2011401181d503b63c2c29f803f1c3e004c421890520b20bac15990dd023e2654877849a8003000402e4013808a00b40d48a7903e639cc0418a750c9a00142b08493010a25d42af814b00463c2c01f8e1f03b614fc0ea808100260bac157905d0566047c86e8c9700ce126a01fc2f9020224144b140238c9a011415380f4802702543174005835200b40f98e73010629d4326814b008a158c2ad802301ee05cc009803f078a00141df8d4a800b152c16d8091009211fc88c86c30e4a014c21a800509b5014e1df8e3280930efc673403f808a) (ReplayFast.packedGroup 6 0x18f42c984710b263c3c1608677064e011c067899d093e18f432b8e070f0e1e2c2ca87010d2a2b442984471a092195c3c3878b0e021ce434a855508e226222aace6d1d2a0e447db8499220214c65b2880686230c44736404789a2011c050850e89331eb42aa87cc88e31f1c45942c185820c5633b8b4e85832b0416086770c7a164c73683150eb23e3a18ac7870cae0c4624c899c85830b04787863d0b261344072847108ee110c1c88311062a0a945f7882a862b0c2c2a1831486232b04072863d09a211dc33b83910b262ac4346878b2096195a160c8a705822d4418888b90f96263429880d10e0e1abc4f943118582164c77d851505422bc40e0883b062220f2298c8b90f9644044c642c1914e0b02023cc15024a0484228819d008d0b06787863d0b260b04442849f0cae1e1c3808bb5019e2ffc5758ac0858319fc268863d11560b040678c1508ee110c1c88bfc858322ac26886330c7a30246008531132e22e44d8849f1f920b044a545318a2a14c47e985d4980318f43b0868d0d761e2c6004c098c7a1bfc3c28c0195a2195c24f88b297ff0a8477d4bfd95822fbe28a90a49157134431982a111563f2445f4bb595a23bea3c8c3910ea50d863c881cf06c2252485383a905591fce74d87f3220223623e3d1010f8d2bae28a87590efa2ac42218aea91df0e7c156457391de136c2b94ba38b8a2ad25cac739088a1df428b8ffb13051bce2e186f318752e46226906f185d2e1e33b8efb1582407444748859166221480e899691570a844554b81a00e001a5bec5c3073e41d25bdc1c11f31182615f86090cad2dc637985488ce70594339455583c615543e94b6f87420ab25b2c8bb0a2e2d7e0f183b90aad21ee32d84c902cd1ffe3ff910d037e21ea455c2a511552d7633b898685ef18d417b45df922a177c604436186862c0c3a98ab30c560732184c36106110e0632e838086e7196c1b940c39c4a030a31dc63b223506d60d481b48ae723bc2b94b5789da0882381c3870e0525ce2668fd691df14744b946f984c21be23c1c64b0f0517de32e85f68b5317442d446ef8c6a1bba3efc26f222506d600681b4827f04fc47747dd8b6e4182251c67705d512763ef84a3093a1f7250ec5c1148121b655283fd011628744364aaf8d420ece01c83b293f33fdc531446b8c5e1a8423590e693bf127c25289de93e7265c232898c84b30394564407584b201d2188c499088a0c42437c127029920361508aae8fcb3ad423289f289871f9425189f8826704cc40684c30c5a3582406c133097d16161ed84c28423203410840bb8c3202ea07fc0ff1ac2124210cc585043221bc67d495f8a2e0f94594440d888e103248dca3d0f1212421a6c91b130e0d344af4b51a06e3c3a5a7d071109a0c5c487483182523ac218ac317062a20c25a5c00f00e12d0e3418b418cee243a594c2a50b4d2c9e7f9840e96271a0c4c14aaf81a22aba582c0e515292b6e5528958924f437428043df8b8e1c421e7c3df17d60f3c6fa43218896135c19087af124d2b1e06888f08b27164c5374a29981e3c1a502c4c91dcd24be33b8681125d25ce1cf901e860701ac20e40c981920c0a42dc1ef06012156019803702c120fe3d68831025220fa399c6830f59115e22b8ada82ff05fc52f46e989ca1bf2132c5c504c9177e28e851f12c515ee42d88548acf0c945a842f7868a3f9a175c6831f6a3b520bfcf0f140a16f42b682eb09a2437417b817f0e46140625587af182911d6268843d887a141a0bfcf0f0ada28142de817f0c060bac17cc4d114050bde00583a9158e15b486e86310a8218a4311861d08e90bae50290391e1e15b42b387d50af628142de856d126a3edc28c8b7d1e221ccc4db83b5140a15b437485df1fee193459980010c620a5417582f70a020e4c37b86610a150bae3268b33000e0a3417582f902411f562de863114462b7426987d512e610ec7cb8d4104ae281a4b9ce7b1d86096c60747d5944618c47db8ff70bbe28a41cf8c0f12e642222b3ca0520723c3c2bd86311f6e3fdc01d8567002e0e7c1c383851d8a2bcc79b86ef000e427478445679f6e3fdc01d85190c9a16f4318856d0ace1ccc2c181ef14462b745b887cf0bb2177c79987d4960318c432c851b1fd52bd60fa90571f892bbe07e836105fd279e07e82fe8fcb279c24e89de8fbf1f943ef4adb8c9e438a399c5bd16b21ccc2624acd82fe08da02ec62b00b92b1e2b68549098a0ea4349405d8c3a0172131c26302410176182830300ba41fa2bdc6770af525ce2de865d0cc225cc13883b5083a09647d34ac18d0639a207ac65d01e92ae633b89ba944b288c2df8f2f16e121ce4ac8c2f099630b43c48b930245204e26486708afb3ea440941d98032003c0ec45718ae215f2436cc2f08722a922bec86d0afa28922b8c5710b1221ca552c44d09963b9c06084be954302048064a9b8b6a17642fd4a798c66196c226862e94e7018c784485590a6127442a435f86be0d840474a6f8cee29b6341884c94d719dc4264a058d06281252cc5bf16e1258e0758962949f135c1d2847108de0e743d743a589ae113c25587af074a11da27bc4f7030612fa51ccc8d0a15288e2df85fa92f32e744bc8506940b164c5824a039d5a143a4fbc5bf13573c543dcc27321610ebe48383af0d9511d63dc8474933f030409e497589ce))))) (q (q (q (ReplayFast.packedGroup 6 0x265e5dd8ebc93270e6c87044b1825212c2388c5b90e2126363658e6c93173efc56d498994823c1a4c1c65318462606044823692db2554152890e92cf0e6c7718bd882af35840ab8a10902320445cc4947892e1f82293c0190a4d23b61d48b6e877f3cc41df8e0f078a38321dfc3bf07a2385246bc08d1e4522ae4f689eb0ba227ba293c52712050d561aa89668eef16bc11d435591ae0d54476894687970f2c1e283dd18150f2e60983cd1c8903fe3bb80ff1155019e4dc867d1465012602483cb12da38c41e28e28809301240338e2f078e389a4b6c3d1077e390a4a5c4c7129627a24afcac11d9124861608ec891fb3d7433e888d00b62612475c691094a0d4649088fd069e0d44475420d81ca08324a5c39507322742263c39707322722201c4c1098e19ac7d18402921719e448541638cb2058a409c65b1025083610682d29237386c5fc83c91c2d1c4632c8710920716d483184f2871316448318388915704e450844ef888e34c2270c9e509810fde1fb84ee89bf138448190c509be2802452c02905b2097c0158e748fe7198432d865f0cb2001c64187f2907714f42cc4811914a31ea1ecc81110760f641ee8dca90772f7c1e88bda902320ec5f046f5807620421e1c6f511560f0c1ea8e148deb383c5f983c91c191b8e37186f5003523d632c85211f6123be27c850a8acb17642b244298bb210a2459c1f90bfd22ae6828bf4910f1eb444348a587ba0f2463a48a39b6236ac1de8db8911729a42ff48879bee2f8c5f64877971621da0a0c141169a2f241038d6c828336540a08d64910b2f246c583c91b0d214629e88d0907b3234287483b9ade376a41cc53d10211f1e3e38bd3078a2f423e3c3cd07ba36ba172d08505c30b84102820b17c10b865ea821b1b290b7e16f82e105ca336a170c2e105ba338216fc2df1b4909e613c87c6902340941d847f388420ffa3e6c2491ff11f1e3e38bd28f972bf456247c7979e0ef45e8427984f20f541e48da684f309e46d7401d803e0074478476388921d8a1bac42306ea0ef41bb43cf879e014a3b6cb5b0eda2dd45f547ad8f5a2fac1e28be88f5b0f345eb47918d121cda3b6cb53077a2f9a3b1c3b9142d153e6fd8da30a9e382a3a9c39920223a4237bc67710a11af63ac876d1562400c81f469987d63c52288c44d17220e1425f45098dee1bec35e4469868642c43b1811508d111c60ac850e85830b045a1446986861d8c0e78b3905a2038447740479592011a160cf130d060b02218c5bf08610b0623482c10a1211c42888f0f0d32297c26986350b7e42c45558f1502b60d8c0d1867109d60fac5a590888d331424787847101ea297a288c5310a1111a6160850908e214442c980870d32073c3b180e101ae1d4c1cf82ad05a20c2c08a90b10c7a262c32b87870e7211a474d4763839e171c16b87630c56228a234c0cf01c2035c3c884688ec7073c16b87630c563a223beceb51886033c1c8896c8d330b0428484711e1e297c2e380870c6a42c478a8c0f033a068c275827309fe023c7b585e10b31144626b911688e3297c28482c10b2616fc34c85110c622afc5a8847115563c541f588f5100a0c9c543837088e3262c238863d0cae1e1c38087f28a231a6428485bf0582164c3be85110863134c8588aab08623c523bec6990a12164c23285108d330b0428485bf1e1e42c478a819d034613ac27f868f908617fa298c4651e0d142634182c11e1e14c481b850904b218f42c986771cda1c644c38447169e12941ca86988a131324273891b0992139c28484911dde043c20d453194be1a0c1608f0f16a21f2c3be863d0b261eb429886771cda2044461871905d63d744c382a12202111c1f287050dfe1a3c2ea840f1e8a2702298c2c11e1e1df45a887cb0d962bcc7e886770e320bac4c3881107ca14c23d6c67710222e1a3bec68314c60b0478785930efa1f1c3e69037039e1eb42e290930cee3fdc80289bb03ee39b44c3871914de078c1f284a51b6d1f36531859305823c3c3be87c70cee18f481c87cb100a39b44618ed5211e1c641509101088e1bfc38385d50d5e27047a284668f8f1f3453186770f8e21ec33b8e6d136a3b544c387191d1e0e6c22383e50eae1d7c6988eaf0d5a305c7f84807894a10d23e6c677118626d46c78a6e8f971ddc27383da8f8f067c26a85091cda26d44c384dd09ce1a6c38c47ad8992139c3d681af12351eb626484e7123612440858a948efb3c3c16086cb14c60f5c24585c1221213443198087148216967e4855586c6001a298c32718c9144634089a711b2221c452901c88e31a0445242c18d060b02037c19f00dd11960cf90b0874b00a43bd825e85830b0452f4361a0360e946b442c18cee2d3c33b83611e1e0b04238904916a218f42c98657133a1e1c3b687390cee16f431e85931cda111474a84650722033c7db85110a620d940bb8f3307c617fc2e485a48a631e1c39c8ffb0f161a545ca8983107218345af45118b7a151c54a85111f82255224cc9571d410d8623882c10b7a3c3c5a8863d120a13440728361182a429c23b84430c4a11441c883a315e6290419e84db027a011c7fb84991332264c4c0895f128d126624f830b0c7a164c32b87870f161b2434a84991442043c2aa888b162614c44d045558a2e0ee43be8ced05c6155a298c3e51ef911c645382c116a2) (q (ReplayFast.packedGroup 6 0x3940cd9116819b036c0fb80cd050e15e447e867d0622131c4d940cd81b61a441b181f7019a18ac53185bd1fee151c57988fd0cfa019c5758c688597272402d889283ef036c066862d0ffa2764450805b03ee28b429482cb13de0e6c188c3630d2231245798d7c859703944e38c151e0907de06d80cd055618ac3fe89d91142016c43c894306c61a444e38685147616f47fb854703ee28cc57981e318a1036e18a80db050e117433b89250ae22d3c5608e6d0d060c441fc4287819a18b4072828681b7033406d82c114a635042b68315072219dc49289df0cae1e1c39c8e6d0d063a5c4ce40db8ff20b02066c0cd001601e416583630d221574066800b01b6298c00b8015012e146c11d42cb81b6033406b82c105aa0c2c165844301b603340058079002a07dc33b8a6f16861a0c25189bb03c60c4462b42cb819a0b0406d8e9314a5036e06680db160611445dd40cd819a0b2c6c4846b06c61a444fc855d8aba15e447e8c488abb1ff44ec88a10a52016c624446b8af60b2c06680e105821bec235867705822d3c221446b8cb218d452985b71a823fbc23585910aba17940dc457b81ca0b2a25ccb4f128a29b2165c0cd05aa0d8c16589f909721a442bc83ab129635f22bcc5290cfa212c323888c8a5328b481a88a089730c2c22ec2c10887298c54d856d124a19dc4ef86570f0e1c5445b8b0f15810fe621a8986865f244411a808d16550b2e0668905059627e414384430c3e298c21489fb142e3d7478987191e923a7c094874e85970b04143861f0852298a143cc151e0d082624f8354819b18d432882090cb60a1c22e832f155e03341b1892105820fe4348857b1cda0d341cd8d7d0cfa06fc45040cd850e1944104845d065e298c16580cc869b19f443c40cd8af618d478380cd03e50b2e18a83631b120d3416584a318c10b2e31a82cb15a10cbe3288209050e117431a836309720b04348832f200a038439644b98ca20824143865b0c6a146c2358a5288bb196c31a80eb14f205d4552428784120b5c482828714c611742bd8f07019b1ea42b6867d0ffa28b44ec88a110f20334519445d84120b5c482828706c60d34783866f0e1a12e21a6c8cb06a2117433b839b069912e6337850f172619dc3418f5d06222a9a22ec8cb04220d545548350850f3c1c104890506c60a1c1608691065e0cde802823a865f0a642f382850b9a371a143c2d70cde19b432d86510c6a146c3178287200a240c25c8506861b050453742878a363cec27484b90bd9082618682870ca218d41978a6301c2082432c8175066d0cbe0728286861b0a1c328863501ca11741608579142e1fac2de9005212607dc186832e88bb19643c74287850e3c1a104c2c1124239b47a987eb04121f0a143c2d70cc6194431a8a630f7a0a1c29483378c5e117419b8b21120514a63de85290b5a42843a4428785ae305431482868f7b39ac8518748850f19bc3e2850f03460a1c36c879584da1d22143c50f1d5a068c840808e850b0a14143478f8b6e146c50a46ef8f921bba396c6930f9d1c5e26d8a5287f322444e9884f07f22612386c42f0a1d1b6e08c850e8d631ec4427805b10010a263c08bd103fa2f72142c28913860a24142464987de023a323c1bf136517ae06b80e10035172e1ca83b918d910b64c289bf07ca268a021cdbd1bee350c6f88dfd1b3e319c66d8261008610b43ca4075806601d22d0c05b07ca3e2a23dc64703c615d45248a8a87670ecc82982d6850b0a14446440d8b82408a196c6b11cc10826104893711f21ef448c89290aea04a42f58e8e84131454324832d081a0a9410486db13721c5c3c7440d873614544bb896512d6078c2ba821315ca1a6c3ab847b21ad082615285171f821b6c386874d0412268c20687d0865b25743ec89d3130a0cb44e64579858219247a988630f861cb428b8579124623e43de893f1232168449445798a2e25f415285cb0db615e43fd472d93ea28c22e5c1e30a2e1cb436d85cb0ff71c5c3fd4863858221da324c6491246191449b46498c8e19244fe4831825221823fcc8ed14a515ee4d9884b0af6263a3e1c2c1127626fc3e187f88af715ec44647f7a15e09ca2bdc90d1372266c4a982a50c8e144c7cf8a8a892b15ec431885d092a215a3f5c86110ea1ec442e882d106a23fc42747c3912e25ea197c7eb0fb21f9c3e187f70f7a1fe481683e50c8a2bc2186c88105062bf44418831054a225c72d830d065d20c648c8923125224ec1ca84971061225e509832d145d220e4bb88f912d625744bd81e307ca016c6c9807718a922064008881113a220c3d9832d112d1fc63f887e1092a1f9a57ec9e1123e27ac42b832d12c12bc628b8b2895d70ee44cd4a1593ce151a4bec9530d0a25f23fdc7fb12fa447c49f900b14290ab62e1862b055a0e9c2a34ad183e63c1a4ccc61f04ee2662506c08b02750cbe19789768f1f25dc3fb8a0d0f1e24da4fdc9d1144e25bc3fa8931141223fc4fd432f8fee27f4506832f13a52a964368b2115492aae1cd8f24942f1f4448689851336254c4d188ff137d27d634289b88b43172c2d047258a26259a246c2c708d502fe00d8725017e12324f9c3a112c5279e3508c3493cb422c03849c18cee1a0c82549b18cee1a0c38c8f1307ca261a258c4490961269e5d9801a93433a8427c839313cd26664fa90cf0981) (ReplayFast.packedGroup 6 0x3a845ce406181b60182159c61d05661a4a081c10314b901865a88060876f211418e88ba856b2024457406188ba0182092c3b918e901865318125076e018464e89c0824b3c1c33b82b5076e04942c98443094e27fc32b87870e9612e44d886830e323b544ce84b112a912e61d0886d12b1110e1db8677094e110c7cd44a78b7a151c3148a3e888704941db84d10c623f242c982b513fe195c3c386c90722110c4d884a3081d110e09283b70b7a197452084d1066a144215ac3b7193a0182092cf07076e04941db80bd088616dc15a4471816e143a221c3b714a60e841d484431e1d11ae119801a876f0edc22ec0bd217d0ede81880bd0b26082677d8e6d04123b521aac683117e0c74424433980b60f944ad430d8c3a18c40af80f90d250b9e337850e84331e041448bc482bf18a4311903281cf136400580e702bd00fe01f8a8516d63f7c10c405d80ba131215cc10116ed018681c806084b3127c429420981a2181c76f865681c7134405787791ce6038c23b40cb9fe63df2030c0610412032c04389f90582350432c86311452166a065c2c11a82294c104839f0a36018474483a30c62032c4668258819719641fa8b730452006c3e487db01961f3c2ac865084b302f445385930582294c0308209124a195c3c38739064e0e8c1c8822b06c637ac1a88c430e31082603082c10b6e294c05e82590412229c1938087074a1eb2104c2c1017a229c193825900c208ac10483631bd20f146f342598582294c030822b017a350428d86590c6209641738453010e0c347f78e93057218bc3258ad10b350c3603082e7010e096416085b719250b9e05e82c100c208ac19388a714be3fdc1b18deb1bee0d541dc821084b302f4160806114a608ac1b182591e223a4c09e8327114e37ac6588d1b05ce0a2c0a1802918062e12173c3631bd629f4145409984d2026212ccf0705820184092c22914a60e8428d8e870a01018606d8f070582297c03085b709a642c408f80ff8bfe02de0ce81a30db101861608a5314be09d405e88a7064e18c403080b7200a3a4c07f8a6f1fc607cc2648349023e0c340178944823f09b450140ff816e01847f18061016e0b046a08a5f14a60b9c74980bd1e22401457985b70a3609d445383270c62096484a906314de25143bc80ad01fe0ce433b85770fc502de09282c114a60ea41d080611a82297c13a80bd114e0c9c2db851b0cb218c417380b7076e08cc255801b0c5e194422e846b128a1de405680d901f6047a235c677094e219222ec2c10b6e294c1d083a9017a0edc221c2330a010ede16082b58cb20d244c4412592b2132c1608a530742297c05e8631140e0d2411987ae80c302f41608a5f14a601848028f111d260ad45378f07114e0c9c529863103e613241a4830d005e09d44a2826d1d5a0492186c5910f920cd425f42b5856a3c1a173c5f904b10ad652f82c114a6350405e8327114e01848028f111d262bcc28d82750c6209642ed85f91656240c53789450ef202b407f83390aee3d7207fc65905ce03fc5ab866f1d561b62030c0bd0582294c2db851b0cb218c41d083a900c23c1c2268a4109160d24328886880c302f4160806114bd02de32c862d0c420ad405b83fb011a442a156c779015a047a030ca531a822bcc13a88a7064e17c412c85db0bf22cac6de8d7718ce367c6ff8dfd04c207f4030423d8e6a39ea05ec0bd047a18ac55988ed20620c341cf82ac861b08f415380bd0c562acc4768a5f058235e431386311fee18b431087b70b8a0d0c18682c72122229448885f90cee12e2186cf07017a0d0c16c830b14be21ec33b8a5f1fee08f41538fe50b26195c3c38739017a18ac55988ed0b8a0d0c221877d0e3108f605e834305a208f405e834305ae0edc33b8edb0619110e3418990861b02f41a182d1061a08f619282c080e701cc041823c861b0c3478343b794a608a44f9430d94be350428d8659017a0d0c16882d71fee17143188a41181e424453d8911022e17e41864311864a1d5205ed03901790b9e32889e683ef07bc7c9821501fa1afa05ec0bd01b73fdc52f40bd817a036c19281ae81b702f4318831101b60edc17381f711990b9e19287550cc60a9c60882e6876f19dc1db43f98ef6417c3bc43b787f202f419290190622036c2b3859b076e1d540fb844308623c1a221cf0713fe0e44337850709ba1a0c4c889bb221e26721fcc0bd064a1d5418885670b36036c80c83b71d7619bc33682871e0d0ede0fb8fef21222f0a188c51f0a3a17ac80c42e984e20bfa173cb67064a040448987a31d963bd43bc8122850f141c858847103461cd420e4259922216dc2ff8fc7165507de20580bc83371b2c78340db8a8a151c2de859a817b02f454a81af05520cf432e86310582294c6a085b701ae042c07082330b2217ac48886a1070e1564328849102ae19c205ec0cd0bbe164c160859f14a60e4433b86830cfe29bc5a18a631cda2d3c4b6863d1fee129432b89bb0f0e1e2c3c281e30e721a5438582e705d2118c74a80bd0c16036a079c4a51885036e10881e31b42155c079826b076e175c36040cd819a036c341867705822b0453784a31e0e261c447819b037e09644c8839b20422ba206dc6830cee03341b182c114de2d0c2518a6307163fdc13a89bb03c6314406d88eb18ad066e2b685710b12163c4998a2a81b7))) (q (ReplayFast.packedGroup 6 0x17ba0dcc0710616245c3aa83430cde06bc14e8f0702b614ac2848a7b0372266446082fe837319bc4cf85e7003208bc10183ef0372176c2e641b98cda06e43a48fc707f50fbe33783ef0a0e268475082970e91080e2b78597050a0a641018d170f6220c441a45e78cde3a7411a82ff0112023408388ee8b9b26842834509922e1d5433782a714f62304182448193da28bc39289d6834315bc0d0434d9cda444427942fba0ae07d413787488343165c142829903410ac61a6884a8343179c0d0420d83e20bec49641a18b9a378a038cefb1e0e40dc0ad8841080e056c420867d10960704106815b108219f442581c100e2298c2e08f071cee14ac185863309a206844a982b1056a32744c5839711623ffc29b84e50252112424042b189a242c45278f150f8a09cc15882710b32193442d44118cfa212a038c15b108201c4203c67d0b16212a038ca6302b618ac8208e77108219f4038820d9cda12841cc8f570a6d01c6783852b03ae0c2c2688071056a1c341cb805b082231341ee850f01422e32038c4d10c6616fc8588a4f1e2a1f140d180a104e6003400a82b105de166403886fb080e142410683ea8c8f15b4061864d0b6118ee2da85db0bf518ae40083191119185606888568c0f224c06887b28bcb179452645a9854e16a48264601973e32941e48ca68b7316d404786d91d4a06e21f7c5b9010a0fbc53245ed9dc2155a2f2c27307ad0a8e1f2875b05463bea2c7c445092e2c52279cea7133511d64ec839b13dd08c623a85fe841b16fc36c82310c9213ca0cbd0a91465056e295815b217e244c5a48f0704f615643c18a7482b7163c0bf830b032e42fc33b86831e0e298c537899d111e06fc0ad87531cd9056e07a85bf053a102c10689052162056c05b888a8a873cac5324259894a0962284c1f70a11149631b8f54880f18cc32d844d080e150c79b85250f5d150e319865b089a101c5bc82af0a1111de29587fe832f05fc0cb90bf053a03340dd86770d0639b44c3899d0736404455641978b1e14ac18586331e1e13442f282a70816150c072820d120a308460a84770cc6187c54887c506020d9c04681968bcb3c3c2c7852b0d6a075c066417590f625440ba43b78cb61bba156c2ad0241039e1db831b063e2052036c06d01cd177e82b8a770bfd163e787852b0b1e42fc2dbc5590f0622a22c7ca5f0b6e3c3c85f887b06860c440dd830b12e20394067817f09c6163c2ebc6591dd225322dbcf0f217e297c43d852b12a20d0c188830b12e205fc0ba887b03760394067858f8caa16dc33b858e8b6f1cf434685ad958a3c4a0bac5c106860c444b880d701c23fa40ba8ebb14f616b417f80fd011e092484045ad84e2433c11045a99d9e0c122cfc55f1f9215ea2c7c7e513220c7c42c4589863e203a2bdc64d1f260c042b580fd1f7115e6044808b0bdd101e32d8633089a25cc29287af080d15c61b38ae68acb159406145318a6204d22b3c0b1103901a62dc8e7b09e601a4421446b8c363aca1f9c3f308d514461fa9046896319dc401430f80323bda09ac3150269088e75d8734826b298c09a86350582196418785870cee1a0c5378b431e0e24046078303111e06fc4dd84b10a26078c3ab86e704461a2414085110b921d22258c9bb109a2a2c44743038bb216e4269811f0bfd04d62c38134843b0a0456e413594be3c1c09a830f05821964295830304560ccc7f2821d07be021c10485c90e3219dc34189bb12da26742898762843b0c3c160813506660c0c38c8e6d1df619dc3418b43088e213410e89ba866716e432c85d90bfe0a441258c0e8607134c2dc83f50606095420e42098b32288a09acf07061e0b0410487110692134c2dc852b026a19dc25885d9129a17fc75d83ef06663e9c75688f511dd04d622681351d31082673684a504110dce2e486bc8607171c26683f506e6185c30a81050fb62dcc0c183030db10c3e295830f1e0d03ce1cc80f2861f15142c38a63058216d432c830f019a159c52082c9059e011a2b3cb430c7a19dc5a788071cd9157602d81e318a50c3e2a286830b26201406681bb0efe075c160822b061d077638e81dc819b01840668ac08947021c1a4407380e63e12179c4e505e5033625180cd16ba0c7c37b40cd9e1e19dc25180cd0aba102c420455d8d0619dc251830b019a05fc42087550ab239b44ce884d06860e6c55690f3111d15664898b6304f62d222abc39b08cd128e25185458d062d72294c05b15ed128e29480cd0d0619dc537832506222d9c1a180790946223c0df8c468a530334294817f0cee15143198efd0d06298c78384d11f92223c175839716c11516066817f0cee3bf43418e6d211e0e6c42681c1173514a634180cd02fe29ac33b88c303820c3e33b8955072e2c2a066ca6f019a0c5c5a140cd8d062d743418b4114de162406681c1061e147e382868d072e14da066ca6f0cee1f4c5a0863d1186298c78382c10b6a162432c8397019a0d0c5208807132103360308fb5019a223c54a8b05037e36241d58c4a89631a0c5a18efb137612c4447447b8a2611ea288c57521f5131e2658510861f0c3c5bd42658686099223cc4790c7509f632c827c818b3d8c062416b82d6377a15ac2b51c79028608980a0897318fc2d444b1838623da253c39b0a6d117630080f11659110e264896880fb300c03e87d681b7) (q (ReplayFast.packedGroup 6 0x74c03880d70ae6166c4d3812581ea3c1a073c0a106160174011807101ce06bc3aa866d0816038486c859b06fa0cda07cd03b1e920c647ae40cb931e26143e8899b111a10b406540e780ba0c2c3aa866f0cda008c0d780a100e2038406b86930ae6151c1cf859b0bd63c1c85887c5050e041c13881ed05fd0286185805d004601c415382d51e0e02847bf81cb03a6057c169841b14c6039c07c9049063e096207cca6f063e19dc4dd899d0fa63ed409240e782be436c07340a1854e0b4c337866d05aa074c03880a104c6166c07c8572827f05d44dd40ef932226ec4ce87d31f6a172c4c340e78cda057c73680e715ea24d446782b3136e2d6481d83911d2628147a984631e923d74789871906721cf2073cf7f0a7a02fe81d84f31e923d7403383b900b60e5463640a19e2a42c47d587f680e30d0c0e787548047008c4af405da072028402e815b00460a5c2e2830b00e202fc2ca813e817f040428c8c9d06aa1502038c1010a3219343188abf1d1201c40e4826311be02fc2fb87a3219e1182050c02302ba0a5c02e851902b61714318838f027e3fdc7db8595108207240e887d502be0ad474983ad069a431c49a8ffb1e6e253439b8a050b9e3abc43f819880bb056c01182970b8a0c2c02e81010572327422b812d055a0baa02ec15d01ce056c01182970b8a18c4185838f07721914050834d092e111409f821b0ada05fc2bf830d1cfa206c1c880d1146a1cdc3a1848501de01740dd8a0b106a3f241118840843704fc0ae838f01420d3424b80e70c8a0ee4011829702b62104111821b045e0ad41ca8ecd0df908be1dc8645069a088c24b863121d213745aa87470d2a30fc2e78a0704aa0c041b24223892e134c26482b503320e54374421b82ba125c07386450772086c15a83950dfa1374283421b82ba068c0ce8841092e039c3228023052e3c5426e8b550e8e1a5461f85cf1d761b6439a8910827f0c6c33c88408143008c0ae82970c62056c268822f1f92293426880a101ce0e3c1dc85c5027e0ddc520413f845e039c268819d027e02841b0838f07721714185822304e2086a111c4d1033a04fc0d18a0f15b621cc11184c6843721041c785c50332139410d824b0461086e27f84f91ba6301c70c8d2306da086c41f422f8b8a166c1178723124d0a5e14b82fa82bb29fc0ae430d8b8a15242a081d106190e3e7ed906886ab3c44156434d90162f2a0ccc1992179039e073908313710c6e1aa88e2808b011468180451526322a175c2630a8d040e31886290c46147432785830206006a117c5c503a20ea45b8420f902e15c2064c0c90c5d056e85f815a833322d418d858882eb1a0c175899d077231da0afc4d10a0212ac1d0846e82b740e40ad40cb9ff60e5406540719fee040431886f3074e01c476081ef1031056e0ad834d045e298a0adc34d0c620c2c0ad864f02021e8464e815f14c616f4107415b9e0e05d48348e7d2162293415a815b179505ce7d38fc709f1056e4208ffb092e1cdc77d806702b61d0c0cc84dd02e63ffa0adc4451df6056c0334175869a3c1c53181a3033a41a473e817506160e3c21782b500b60fbc7e387511f960bfc10a810d020e204460a849717950fbe73e805b031641a442083ef179610441ca83fd088a2c6a1fec4a101a20a0c46988dd077231721f7c5bd0bfe068c0ce884307ad0e3e0d1819d071e0ede7e38560871f068c2de84d314ca17fc75280b71f7507d642e8879109e21841798874836b16f43ef8793036a07d21bec51b0b7a401404b8547002e0e221a6c02305f50c76750854286330df458d430187221bf217dc86b11b60c644d942978afa0c7c18e88b8845f19347db85951fee2ccc01d90fe841f115c2a3812d0559080e0198faa838f19342ca85b083431ddc5e141758c5621f20adc48301a22af2038c39f074e160a011c0710a563c1c2db8071053a3c1c153863502b60c2c0ba802312e20d0c27180cf01ae038407287550032148c0dd83b71ea6298c2eb81a1037339b478985ed1e9106862698c0f041e3ccc56e859f1ed5008e0ba8f0700e214ac0d081d9004606ac3cc402380460cf484d40238a5630840ec864d054e18d432c85210c5e008c531838f08510686038830b02ea0a9c0d7891716ce035c37d8e1d0af505d60388f0702b60c2c0dc81a112e2033c072817514c6170443d8f53038e2544101856d14c2180a101c481069a3d220e3c5c1038e0d0c14e82a70c6a134c48080f5041e11ac2ef8f33060208bc13f8f6a82eb14ac0ba8a62834306e403881a101c2080a107cc0f0a0e16fc32d83ea81b7132406d8296840714ac64a41a187de14ac0dc830b00e23c1c610841b054e0b4c107815b03420bec101808d011219bc14e81bb0b9209fc10a87a90ada141c27c8ee707c61f2c78943ef861614ac0388f070372308420d82a705a6083c0ad81a105f6080c04680890cde0a740ec81bb0e920a04780821507de3b9c1fe8a250ada40ec0098f1287df19bc27c850685f706a417d420f80e20a9c18582d30372083c17485dd0f290ba620d82a71d1a0b4a117c2a721aa16a2107c30b02b601c40dc82a705a608bc295859705320ac4107802d192908be0d482fb14c506e6783807102b614ac1858755035e245c336866f068606e40d08203011208bc287810705d108be0f682fa840719bc5018749087a) (ReplayFast.packedGroup 6 0xd8c147c69101df246c15a80ee83a70b4408a82d6837b04fc1eb850d0296073c0e981bd07c10a2609f850709aa0f5c78a850d019a052c0a783e1050e074c0dec83911a1053e1d588d0827f143428384d51e2a04fc066814b07ae053c2868f150a0e135409f82790199053e1d5853d07c104fe05381bb0a0e13541eb8f150a1a04fc295894b1df6053c3ec89c91f3a02dc4eb414f9df60f5c78a813f0a56252c05381bb0a0e13540de814f0512155c3058f570a690a2614487610d760b1416180230542247a144ca5b0f7e27b42ec89ea829f1cf43a0868d0d76273a09fcefb07ae029c0dd85070992135478a813f029e0e44053850d04f3052c468426393c20e544e6414f8a0e13240a789a30cfa28620a7c3d7014e141c26a8f150a1a053c0decf5f1cd9053e0dd84c909aa19ac0c581bd0e8243443f089c9069a3a8c16289610e0e1a9c0a780590596052c42b83e10bf214f42ca8a7b04560f648368279040e0a3a0dec1bb0d760954162413f92961fd450489e9088e034423387410d760b141618023054224c2053c507099213541eb8f150a1a062c2e480a7129604fc3fa89d111b628244f4844701a2119c58d873d0e82226c35186b31d7e399c4b7822b144d04fe2868f1507ae141c053894b0992172409f881b11aa231c2c583bb016e238209fc50d1e2a0f5c28384d5014e252c1d584c90316172412a813f038235c46c08d83078a0f7408c8bc4827f213c42b87b110c2034449e844715f2155c41a86b10e7a08ac35185a310e903de09f80f6814f3c541eb90051fee415c28384d50cde19ac28682630bf2029c6018f111272097c11a82eb037a206c3da887d02820a2402d83c5079a2e5a0dec1bd10ae1ec43588ac6837b08d40a08289037a1f1c1e2860703fa32b2175c84f118e06f444840a79e2a141c335866f09aa098c2fc854711a2029c12f8e5884c7180c1318ff4859f12f487c42b587ba0f3470a42b38c0e21f2156c867055a1604820887c855b21ac2c0889a813b2bfc5238afb013a180214bc00f051a19742aa800f002e00642c88374851b19740148e73010a3b4c3f940bb81761b8a143c1cf017909665b38e72846b22145e383dd078a2f120f7d1090a0d074606281d1049216f42ff85af07fd07460e8853d010a014446840c5987a0fec2de8f64804f16f40f78259064e07440f7853d114e009c028876c804f009c16085bd052a08ba013c1d103de14f40628235010a0fec1ff8c3d052a0c9c14388a720721db4053822b0d22379468c8d991bd2379c6308dbb1a7a009c02082610ad10a1e453853d02961db212ccec51eca0fea11ac1ef03a2014429e8327114e1db2117c5af0bfd07be0e885950b7a01848498a531656021421d8779045e08ac19388a70d2207bc6f383c917c908be2de909314a63d9459540c5a07216542de8631018e08bc849851b14a62cac8848385011a022c11a8e5f018a1244328422f845e08d400b813d04562b4c1ed423588020fec1158a0c845f3b143f68fc307f507462de8def03a2100431d83fa83a308bc1da41c983a2072400d422f846a29a412c8235045e12dc10d84f50b7a37bc79e84db07b6146c4db4259846a08bc25b821b09ea3ebc12c8f3d0d262d64131c77b07c10966534823484ab008c45342358b7a3d1a117c2350b7a08bc61789b6848712743f842358b7a37bc314851b1ffa100a117c65b097a3764259838d0b7a2b8c2fd82571045088e26484bd0ace142a10dc5bd0bf616ac21d8b59165618c43d48812841b29a42fe41f7980a11f45d341f59b6211f466941f1909620d41a7887883df35d45f58d9d1bea380c100906a83db16f40f685470ef617fa0f6c4930bfd079e0d386f903fa079a0eac477221a22e40de888881e303c482d41b38c4e198c16b41a1857e3bea0ccc1a1065d05d631a81ab0b6a281c19e823514d23a120afcfc72101057612186eb0b4501a61a084cf07ea144456a81330c5201a20adc0291e41055e26985bf15ba17fc2b6837282a3070c39f41038112040a09fcaa303a9040e040829a81f3207c41b40ef97ea0f145fb40eb8992055c28681512185039e6b588b2819718d424640c98b863992022cb6b008a0f243b4405d89e2137c702402380ba008c06480cb0c4a19744898b4903e2433c48440cb8192008c02e82a70c6a0c2c76e80eb0ee214641468feb0b1a245c065803901ce006a075c02300ba0a9c31a80c91dba0c2c4898b4909c607bc7a885eb067a03bc16a40c98046017445485591e0d0286050864f054e18d42258b1901d606cc08140a1854e18d416a82d30396074c33181030f75008e02e830b0142298c01180711f6e1654064865d1f12320c84e83b48193028432680230a320174153863514c63fdc7db803b03961f3c185828d0d9a1c0c83380c9083603be000820c81cf0a9c0e581af03ed032e3aa866d16e1028602e829d014102fe43888750a2e07d2050c30b00ba008c03880e702b63dfc0ae80a102fe02fc33b868301dd02fe7bf853d0cee1a0c09f40a180ba0c2c011815b02ba039c05080711efe02fc73640a18046017407381cb0a7e14f418580710142074c0ad815d01ae1a4c5318f0715ea0b3c31a8813218e033c15380cb15de260c48885db0db226844bc40cb9ea60e44736838901f2032a0aec0a101ca01720adc30b00ba008c05080e70396)))) (q (q (ReplayFast.packedGroup 6 0x3fdc03580190022034c1d18b7d0b7e133405c82af0cb62b8c3188b251fee02a403584a907da0f6c5fd841311e63e5c29c83f90c5e2c5c19885bf05b60ca42f884051f7617fc7ec8009016200540488aa1132a13ec01f804d05ea05b400e81930dae1b743638675025e00f40108baf1596109c22040218042026c3978c2a807b34345d583c91a1d007601e82db007e01ec032801d19f233f402a805e80cb019469983c91a6901ee5de8bc117722e945d4826b085605aa032c2010e661ec2026c023019201945c2802305b601ec5d08bad009a2e3a03dc1e500f6026a069c01116fa16fc266865b15c63fdc05487e90a8e3c841f683db17f61874184908b06be023c5b490b2817300447fb8a7a814b133400c405f814a017c6278c45186e09a433940a58d521aac4de86750b66110466840659a5a342c6238ca3009b059460640198b7e10748458a64802313342df80110cd200641fa80a5009a23cc032806b07da3da405c40c18c96166205cc65b046e06dc75485bf099a17fc2ad809d8a1e3c1a008c65b04a613342df80a900320fd403580a50ce21864329822d009a358400883ed0676140c18383f10c32194c006801501da17c41d88f21150e02ac04e8683055a2c1c58683d5148d02760ea809c815318d45a3404d8cb6013426040a58cb60cd425e86710c6a0f6a032c5bf00320fd41f884cd00ca1ee478340658cb6100c026c3db0c2e2d1a00cc5bf1862133403585bf00320e0453285bf00320e04266865b0ce20cd43ed844d067a116c50d806b150e116454c84a9015602a4032801b0362143c05280b9092a34446548d2f009a2f2205cc141040e2ec41218143049d0296156868303a900662df8c310c2e411c03584cd0b7e299420b8083015601943018019129a166200cc633046e00641d8406b8b7e133432d833f0172029409986710522030412f806b0d1d030605285bf04a230c2052c0b9067e16fc266865b097a0fb40608671067e18641488d61165e140c03580a4818302e41f883ed067e16fc00a800b056e1a946b0850309fe01ac12f84cd0cb62b8c55d8d62817302e4266865b067e16fc7bb8104817308ac55d83da814b0cfc2df825f1e42089c361409f81ba413c1a2819f09aa21543ba408d80464112042c08b010a02345c484fd0535024e82182ce805716547fb8519032a010200fc3b90fcd00267e38fa70ac1000e0c282751b4a000c04f826703fe124c6bf4003830a09d41858009021a0b7c4178003033e0baa001c02b030a0024086830b04ea0b7c05680030f5600a45538b93001639ca004c02b030a32d413a8da500060aec1858bf91e3e007c09087891a3e015405c80a5012637140a9869d0d3e3bb42f980d500120d0c12882d880133eac10180351afe38440d381c50011024e0bc80b101260eda052ccb51a3e02e400f8c6b154e034a049c23f06860b647998c6b154e024a015c0dd030a09d41858003005603e40608bf9022604240528d4705be20843d5818f01ae20a40838137133e040c43d8fa6820f39c454f40c1830a000c01580f90096246a052c18504ea0c2c089810906de0b7c410402b830a09d4185816900560b8405280c1020e0b7c06e890d026a20ac13682871d59029613a81850056027c00180dd03160b84185828b014a2f5410b8d651e66048c62b8789028a344a052c1ff041629a45e4402b805639d40b4830b030a09d408482df0f3a243c3cd800311ce044c15d826706ae0d641028d951b72029438784271b6108163ce879b0576081469d8ddb01461c3c2138dd084cf36941028dc482d3061413a830b02d20b9408982bc82d3000c0c2827502d236940ff8a691afd05a618f8690818334dc1058bbe813f36941058bf88007061418581af083633540d580370182006c0018a610f9a092404080af1b7e0a6481c813920e617e41f040038616106c0c28275056a37146ca82dd04ce05a4410882f057a0d4c089810717c23364001809f1bb505a60c282b51b8a09d46ca826705ba0c2c20d832905760b94089836f1a76243c0b4835b0e361b1419142eb8cf620a215ac2b5040a0dec165c84d0cee212a15ac30b0836061413a8da506da0c54425890d05ca042416f427792860c4c4e34185830a09541858363035e1c7c46b856300a2048a0c2c27703090a2609a882a84c32f345f842079756341c1038d08849b03240fec54d0a9d07ae510828a837b13dc27841a5868e16ea0cac3b5092640a20b7ceef0a1904ae3b381af026d03266ce8d9f078a366a04cc4db0179018e24b8b54804b00942e286311cf6096c06440258c463a242e280250a82026401480628133018c739877b01060692031c19506ee0f1c2114041800e29cc76882ed00460dc2012c6610b8a009429e82510841009632e86591ef640e40c0879f0cc6196c31386230c36189420285c5047e06f41cf83a5220a0bbc1a580410256097c0f58063004a3ecc36f8423091205bc04c412b8cba19647bd834b0082196c202823f139601ac126800707ce108c1ae8425014a07f4130812b09120e4c1bb843307060fa40b78726825717242fa852d0bfe217c095883283a743b437f8713104d06f631885470cbe18ba0a7c13f0a0e19bc1eb8f150a1a06f40a7814b0226046416c41bd851204fc283866f0cd614340de81d3015a1de408c8b3683a7074c150c2a9054e) (q (ReplayFast.packedGroup 6 0x276450c897f08920a8a00bc5170ba21c641798f48802318fc3228a00801716f400880ff0016004475d8eac801718c400584d30496058a008d0b10015003e00883488017003c005803b005a2342005c01700162b8428d800f00c216f453d80670a8e00bc158801d0431003e0078e73015a005c24c800f0a36053c0f6401d877213ca007c00f001616f407f400f8a1e002c2de85ff09a2132426a800b002e146c84088d111d2053c03e83ad1d4213e40c181870726003c08e8f1111a1003e1328cd50a4d002e00f800f0a3616f41368659001600742a38385075a290412582f8803b092435c400b803e002c007822b1f8e009c264811e8017003432c8631003a42842f4800a803b146c2de854704924282005c01d00160034007801f04da005c31886c30daa00bc01c83a900c206d4850825500ce092c0f98027221204f404586bf00620ee47a58045110e08d408780f703e200cc60382011b6500ce0fa820103ed00c63f389f111a627744b2812903a5003e28d80310bf207b4019800d0016003c04c87170072291485082a1129100ce00b85bd0cb209b4019822b01b602a2019c5bd0cb2007c28d8a690a8e0e141d684d11746047a018c21b003f146c2de826d002e196431889110bb617e46a0854114d20924249803b003e023c3ee80b102ea0aa419e84c909a213e4749875d14723354508802305e20f3a00fc9110bf235041248fa6802f00c400f80170066244411585f90fb900ce00b826d0066132484c83f7044500ce00f803104560312013c51b0b7a0fec5958c3d0492151a00bc0170b7a08ba00bc911002e2d5c36c40179222005c3378470802f020431885bd003e42b428d822b071624441198033006219645208a07004e02cc01a8255064e1c7c00b812d191a0cec2bb8621035a01847a540178016005c3f68096806b187c22a804f0bed00ce31885bd003e42b4018851b0cb20abc327862f0456071c1c5815f1abe24443ee823314f617e43dd8c1b06620d7c5038027016600bc0168546804f141409f401f8b7a146c00f802712ea2c042a3803103a2146c2de854720f240240e440278a3616f400f8547003a29ec3659039006218c42518255064e0d8c0f9802720f229a47ca823f20121db40e4814b01f6010c47583be803f40e401886590b7a007c2518a40803f146c2de801f098a00cc75d8061072240e401890050332021c1d2803d09da13ac88484ff1222097c01a8097070e43241b58691064e095401f8be4807b00cc00f851b0b7a1314018801d14f600f42fc89111656022c35f8ee5004d00f600f85bd0062018405385fe806740e40188631094607ca00fc53d003e176c87b801d14d203c2018c0310066073c83c83e30b7a007428d8a7b0cb2163417b8f7f043614f4365803d02962d5c286895702761374025869111d603e41a8828b042219dc54188a311f6078c495404b86c60efa01ec659006200cc0e7851b0b1a41e41b1821b0a7a00f407c83c2807b16f432c82f7006200cc0e78f7f0a36163400e8a7b20f20d8c10d853d0396428484086cb0c6200f416682c903e60fec00b813d01fe0f0c47581ea807b0d8c17288eb078500ce2ac851b006216f42a380610cb218c401e81f3148200cc8028199074a0a8201ecebb0cde0d0c28787c5023e068c2dc403380620184348836305a20b5c08b80ee806316f432c851b055202a419e8031035e2a542a380cb0c9e03aa018c6590a361634018803d0066335201ec0310cb216f405484c905ee031c24840338e3e235c2b1850c80631964154851b0b1a16f417b80a904560e2c268833d09da1414508883d012600c474980330a8a19dc3418991094a38b2019c5bd0cb20bdc28d858d05520cf42768a11012624442fc80a90b2a29ec29e822b071613440338f49006619f445089ef0ffa21e41ca805b0506316a019c88d121a263c3e8884b072a1572018c6590b7a02a426482f70a3608ac26885411d2604e47d3860280433e6c4ec401f8b6a083200ecf4115c1006601880331529004603580110b7e007432d84cd0152075c13e80190b7e14f42ca8f210066279200ec4cd0cb63c1c098834100d219c430c86e4803306ac5664011802209f426685bf0022196c5928ff7015201ac00e801f07b6006200fcff7097a029200ec4cd0b7e0044318801d05822c947fb865b0152161412a832700ce007c02580210c52187401e87b7019207f429c876c8043012c7fb85bf0582019c1938255205224542a38391007e008402681fb01910136100817080430e44010403f809607e42fc80c91676008641687b11036215c3d6880c803f00447fb801d099a16fc160865b01521614033832704aa2b8c035801f04e6039c0108547127210641308c3107da3eea010c03d0a72056c130401f899a196c2df80a90b0a004400e82c1164a3fdc12a832700ce00fc010801f002213342df865b0152007419382551fee01341fc8546803f2edc5d68b8f17d2051400f404d9fee133431882c100ce196c314861d007a1edc06481fd0a723c8201fc01d099a16fc008865b015209541938021083e28f42298b1f1fee16fc7cb8f210a720fe41d38095090e048a010c0111fee13341608067164a01ac5438bad00422a64209876c807b1c245b4402180d600445928a87176e16fc7fb8be9003e050c5d0908b1dad00762668011164a) (ReplayFast.packedGroup 6 0x197419e81af0d4206a43cc404ba09a0c94153830504f618d40118ecb1dea014408d837101ca36340388e1c808f29bc158403b89a63c1a01aca6304aa00d40728f0700460c2c023403580d600ec18b83131366162c12a8635131e01d4025803521821114033865b1dfe07cc60789bf15ca2612033c03500d600ec18b831313660e642c58719113e310c036858f0e6e019c4df8eaf129a0f8c370404b84aa01ac01d8317062626cc4c780750732162c31a8023061601cc783887b0e32111c025841b0456033c80a89be8097263c22389b30732271c32183630d22254c1528bef137e196460789850756269470980670182253413a804a80e701ac01d8317062626cc4c7888d205e1d5c3898f0700760c4c18b8255138e01ac185809f0fa201cc4a9841b035e038464a407380e600ea03ac58b00760c5c18989c7068a0d0c19e87d1111a254c0df902f0ea61d5c4cd8f070e2601ce7ad81270252426438c406da22a1e44748406b80063c1a01dc08d00d600ec0118003125d00ee0468b51007501ae046831f0046242c01840698296044c16a4065839a12aa031c41b14cd018630a881a80bf4084619405180a2096200cc01900f100e603386831572019a00dc451089a113c114822b0072006a02bc17f0046195c304860515b1013e3658ac9120e013c1d0805701b208a400d405789a2013c0438c9d157e1b2c2458fd100aa1b4a027c04f0916171c56486cb00ae12d402f83eb02dd017e02782290641015e64e804f010e0f7c02ac65d0aa9013e027819b08da3ef47838a63193a021c31985a51439013e5648f06809b087c23c8a00809714842d7856a808b068c526404392b21c62020ca691fd21f3201fc02306c500f60e090f08077008c1444039868e01b201ac023104900ce0a78ef0802318e4008403180462d3a016c0231fb900ae2f18a96804f09fc206402588ca10c200fc5bf0d3100761b180178cb2196c14b90cc801f1594002400b85323752003c4d321f9000e00384c90006143a004cf131e920f9438c4007800e000c2864007803a007c00585950af216f42ff801d003e000c2ca800b0af2061c0c18089001e001c0049007002e019c3e280bf09e613440da83b91aae39146da8d2519de375c05181e103c605aa00fc00f003a165400385bd1d4233fc015801700ce13cc1dc8e451c92007c1e887791c55007600785bd004a007400585bd01160ed47cb82491fed0076005800f0b7a05cc0138595003900ae67f85fe804f003c0b983b4804b3a8427e401d8bfe15e467f400f803a002c0078003149a00243e690051fb1007600485bd0016401c007801d09d63eec2ff401d8c963edc28c8ff70b2a13b400485bd09fa180c055802b003a2b2486e807e803b00ec28c8631075a24d47f78ec51e5202ea007c4eb09da002c2de84ff001e417c2ca8602801f13ac27684ff0b7a3a1404740078b92002400585bd001e005c00385fb0ada16540338025005a00c40198027003a0232019c5950b7a039c13780a10369009e0078009005a13ac27684ff0b92005c81c80250b7a17ec2ca80670016401c00185f109f6009a018c5c9001e005c016903909d613b427f80250b7a17ec2ca80670012002c80380030be213ec12a8031004f172406485511bea34fc6f98dd7004e10b2018c595001216f4073826f193a06d2013c057014601dc631840913ae1e943ec85d3031a1a5a012c5c9001e005c2de85fb0b2a019c26e80090006002c0138031002213cc03383b90a1e009433784d11156018c24b86fd0e8a098c39c877c806316f42fd80030a1e19bc01880af00a2045c56181ec806313b41928a550006143c33780310216009415082d68063000c287866f064a047416380eb051d009e2e48003064e29340169039004d00b600185c9001e005c52685bd0bf6165403384dd0012002c455801109e60ee424b86fd072a3d22013c0030b7a115c08082b9025a07b408e402589262142003c0090016401c2de865d000e062413840178012002c8038061002e01d42498040802f002403085bd0c62005c12b86711d6e14f400480610926234200bc00900c2124c0058fc705823e9c846853b0a7a005c00582c100120184001903909f21b2c83281010239005e2c684f8801f17245444009a162000e00480030a7a09e2004c5bd04e616f40a785fa8007002405e800f00460c2c0d7869100060d8c0cf808d033a3fdc2de80170a0e0094139856d004e241427382b106264302013c067001616f400e843106390076158802304ee0c4c0f189bf085a12e200bc009001e0c2c0d7819f001616f433784d309a20b6480280730475003e004819d002e00743378311001e16f4013401d8b7a002400e8017033a009e13883bf127203ba012c00b10f611a45c08ba2802f002405e85bd002e00743488325122e044c443401d8cba02a200bc66f06221a44007c2a901d62a52004c19d0346002c2de800f002e17fc2838f150992424c004843f09fd00262de80090bfd005e09f800f833a068c42185bd0bfe005c030800f1f8e10e4012400f8016067c0ce80270b7a18c427c801d001e204a013c4eb09fe10c200bc5bd0bfe06740d1801709d6158200bcff700ce16f42ff8505033a068c00b84e90ac1007e1e58e48803b067427f401780221374005863109f23f1c21c8fc9004a3dc428b84f3002e))) (q (q (ReplayFast.packedGroup 6 0x89478b404b94c606ec01980af00963bec030c1c1008d012e2e08f07010e01dc38c804f1cda111c1cc8f13008e162c80a80cf03660b5c54a8073055602a40048f6100b23e1a024c7c10c21010681b8f5c806706fc0234027888e2aaa00dc1c10595001e783833f0cba28740038003014a006c576856d0b82000c4af822b1e263e0c297401b80360624110401b852a009c001803306d2023c02085c1067e01dc38c806d000e000c4af865d143a08ac024801b1df501262b680850a1900ce0bd808314aa02fc04180331e0e000c77d8041867e0c4419280408067020c05f8f031e0e0aec19f85c10006001c034806d00ee28744af85050e3200cc2b6822b00373c4c062801b0382012c024806109dd03167898f5d1cda3eb405440839e0e020c05fc17b0b8209c2041c5c100d214140a785fe807f197401f83708037006c041405180360142004c01b0011018600d8060809b006c02640bd803607c205dc01b032d02e600d90c08167006c20340b1803611d2057c01b207502b600d81b88157006c27940a980363d22053c01b183d029600d894a8147006c14240a180361a4204fc01b0941027600d902c8137006c4a94099803626b204bc01b1385025600d89848127006c456408b803621e2044c01b111901ee00d89c680eb006c50f40658036250a02ec01b11c9014e00d87d08097006c42740498036215a01dc44d0e3100de0388a628063134c03a401b9e0e012c56080890036008c045401b811200ec02980310c5a01740bf80490f0e1d64380801b019a06ec29b85330722183403d822900ca12ac01b82bf20ee236203dc05d02fe01243c387590076006c06681bb0b59006e049803100a6022403d85c1003628da049c05d00921e1c3ac817f00a63f34558407b811200c4312876b00a5017602e805280630224045803100a600ec04a80cd01be01ec04980530076025406680490f0e1d640bf8c1907222ac447081c10d06211a03dc0530076025406684d900f6022204ac0490f0e1d640bf8053011214ac0dd830f0a6e0e44049822908e5024e0bf80490f0e1d6429b839100a628fc56289a88123076c38c40538112014c045c2c11e1e00a409a40539cda05fc02487870eb2014c0dd84a70d0600ec5ae405380762d44066403d8666014a01dca5f007a022401d85c70122022c78740918cb2096c0398f0e8117134c07f850e807b00f429880490f0e1d640bf85ac807b022c0e08a6e8077297c01d808b0a6201243c3817f1e420e4401e8a6e811b041438c408996a20224258808b80623bf2044c031026a01243c387010eb205fc01185330c1a0682041c9db0f6902060038f0680ff070c162407d9192266a018c001006100a60148f4e80f700a40d240798052105203bc029102501d6014816280e700a460740718052281a036c029215901a60148fc880cf00a40db40318cee00c403589c480631a0c5608135006242ac0338ac11cda129403485870a6210d45ae40698c6e18f448740319582161c38c80691cda129407986af0f1a19dc018890f0c7a195a034cac100bb3c3c35a8134801f15b4007405780d6298a017c5c90ada288a003c029000d00562b685e4801b0054006822907e60d22014c02900ae19942ff802f0c62321c7d2856f16da0f145bf402f8c6200bc02e800517050176643802f80d200a652b80570cd2199402e802f0052097a02ec9e314ad00be52b802914ae00bc08b811100da017433386690c660584038807300ea2b7c5388b110292251c462407580ba18c431a82ac80e7015c5468a8f048223c2038c6130c6618d430b889305662a7424b848f112901b6017811914ad01760178a570232164c02e806d14ae015c3188b351706166401489e30a96157c5408b1103ce2c8a036c49f118901760178a57022200bc02e8a9d0c66199c30986170cee143c24784c280bb045c52b402f80ba2cfc5a2802f077a2cf2017ca570cce18c43198665005e0eac1d8838500521072034c0570cca17fa033c6770061015e033826d00ad019e1488a6280bb18d412a40578cce3ab404e4053949a02dc104405190f206fc516404b8006297a024c6770d061a044d7817f0046012434185251382195a024c6830cee012464e8e5280931a0c33b8a5f000626d40008efb1eb2015a000c3250046012c3b6805300960a9c034800100a201740848f930092018e2cc80030b35017615382e705a50146028805300022d2455080830096008c174810901ca41ec6f88df7077a37fa029c04b054e008c3b3891705a206bc336866f00e200a40288069021210840408ecb0816035c28780cd041e04ac4a0849b09c20172025c2a70c6a008c025832500c6019c5b390190622102c08486630e5219342cc805280cf012c031806d00cd01c6011888680db03f419280510212000404190cb08360d9c37a8215132d018e025832500e2019c02881090106018c80c406780460c944434053a172030c029404b854e008c192804b0c9a019c0368ecb00a201cc168883b079d01ce033806d1d960144011832500961934327829d0686427464283cf064a008c2cc859b107602f4001840b1132126c84f406d80961934192806c80cf012c326832500ce01b653d82fe80cf012c3268325035e20ec01c802305fa093403380510ef6117448e4067864a008c1e7404b864a0a9c31a83050096) (ReplayFast.packedGroup 6 0x9c4a780290cfa0022014c0c900720ee40554027803e006477d895f004e1964789804f008d009e12980028033001c00184d700020d8c23f80010c4e077c0e6828c8027007c2e380070006135c064807b01763e840098efb1e0e006455a40139f42298c15d895f0006022c042804f0025007e003895f019202840008efb0036007c03d80bb14c602f40278f130666013200fc01b000e028400080c9069e01f402983b90072298c004c003019201f477d895f059602140278f671e261bfc1998eaf00123e3404c401b800e020a009cf3f1e260ccc09480098056135c064803b00da06f4036803b00cd000e531801b0026002477d8f071cda19f4013800310821d044af86bb003e3a7c0039039015e023403f401f9e0e000c4af8797008d006e00980091cda307400f809b1e0e009c39b87410e261aec390801b0141009e78380d30156015c020401b8006257c00f809b00123074011801b1ecd007e7368007019201f42228089001230740098f070006257c81c81c3013e3d5c0308466802739b478380030732257a004c013000e00d47838e6d004e02a400f867d1d3e00a4789800900aa018c0b340099e0e009c05483430b82002455a90371e0e3d740c0812903d21b6c56740099e0e000c4af866109aa3d74094800880533c1c001895f01a60d0c003807100d200a40608f5d129a04a40538378803f00d40098e6d004e02a4783800312be034c0558343000e01ec04d801f1e2601c4034802901823d744a6812901720de200fc00312be170400f8ab500aa125c1e9401f80c6139400f40279e0e000c4af80d3015611141a18007120200c4037805503023c4c7ae8515003201ec04d864109ca04a458e8acf064a184200cc18100aa3a7c0949105159e046485840138032009c05780470cfa3c1c736828309a6000c07a895f00a23a7c0098f13086e0162009c013005e057202ccfa1000601444af809d007202d40008064804f02941658089003206fc02f8f1300ea016478385bf1cf239ec1c883e3004e296a02fc05f1cda00642df865901020bdc78340818136022416581bf00f6014c04e803915161d5c3898081015b0004308409d929a0f8c03681290fde1d3436883990b1614da03ac089059606fc73682450dda1b441cc8a5a80bf049400cc047207201d4035895f1cda027404a808900a60e6c02d81bf01a602ac7838641088a017c00c833d055202c478980ad0a2a30cc0678757152a106c2ea81d90dca0c1c77583b314a2184462982e3184902c6023903900d6257c736809d012a0224029839b01a602ac22281bf00b602c401c90210425017e22281bf00b60e6c02f8f130b6a02c401c80c104261d8435b8471019902c64a683e3164e031a04ec67d00eb40e40238ec71f42008402d8f1900f60a0c34380750006257c02880b10a52353c376860b01a602ac39d849708c50206195809a806b00d4023406980c601c202bc0d1017d012e05b90b0807f19741b8804b007e008c07c81de800f298c0038f0700c601a2026c68700e9001e003812704563c4c531805712be0cfc32e80810152002628a8ab71e0e00243b98a1d013a0cb2003ca63000e0cfc19d829f1662015c4af822b1e26145432e8f070012020450e804d013a02a41f285a681ab0cf415486e50356260488340d3801202960528f06819b3de411c40cb8b16011a064c0570012257a063ce6d01720e5423140c580720f8c4a68f128183414401c80830182031c06280470736111c289866f0aea084c4b387571eba002405580cf1d5e04a400884af1326139414f82a505a60c9403240c79e0e134c05440c59e0e134473640c180c63c1a05fc44508cd0296001895e811b01740688fa0810f14540578033015216847ae406780ce0232042c95f03823bea03cc4a909f101de25f871880db0fd438c406789961c62031c4c90e31015632d8718809f00d4584404b806a0dc2002c6470009012612e8078805b3c4c2e38039000608244af8f970b9217e42a981570ec9009e4ea87a6804b070c56b807f07221c141b2868d02aa016456282470ada087200fc4470a2a1a6c648856d0b923ada004ca6300963c1c2958049005a3c4c52d875f0d5a018c38c801f015200240128e6d0d96013c5648a4d015e044c7be82351eba03a40ee40258092012c52d875f0a2a3e2c35787571d5e3c1c37090d1004e13740a38a42803f00b478980630e3201240258a5b0eae3abc783852b0b7e134c28390b1003e13740338e6d0dc20f8c0bb88bd08aa43240128055010e01ca033c04f02b22b22031c4431e0d00b60248f07088600b2024cf0707220e644c6402d809600b473680771e0e2b2406786590b6a290402786cb08961c64025852b0eae1d8475786b70d76012478a90b113560e7426e84191cf60f8c256860f05863bec4b180c100cd0126783804f015e19642da8a4109a21b2c29580a903de0ebc293833d00da3bec7b98f5c805b1c642da804b1e0e012477d806301a23d74016806d00ee1d8435d8f6701073a7c04d4077949614dc01c856d1265018e7ab90d100c314d43a0860d1edd012622f85b51e0e14ac0008047001e018401c85991b2e26ac1d58dad03c60122030c5d90a4209d4793404b9e0e14ac025865914c600cc0578087009e01cc11480a5075608ac0308efb0002003c05083631c26030403185d90a42)) (q (ReplayFast.packedGroup 5 0x284011801900020034005895f017a00140428003069e3d9c28f80208013011c0038001001a257c77d80031d721e5a001ce9f0019000600083d7000500060058a6300061344003800106c6005c0b39039057600640068009001e12ec68e80e50e1a19f46598c69028e3e82007d0eb0005001e531800309a2002c0039039001e0cf45828071204e308406a80e50121003e77d895f001e40e40058f5d0152016c1cb80cb16c1003e00380ae801b298c001807b00160034003867b013213442e0800f0002007455a400f806a0b2c60e800b012a257c1cb800d000e004c04d400d9e0e40dc044895f00160254029805b001a0b2c0df8397001e3c4c8108a5a801f257c005809500f60b2c33c8097072e06fc004801f007211ec056400d92be002c04a808900a6016c60e81c314c60e5c7b986ed0de21b44356815114b60314207400b9e0e298c0058003008a293478a800d0022038c007803f00e5004600184d70f8a0114005803d0b8e002406482310322023c2f08039002200b2007c5c70526096c11e400d8006032478a84d70f8a2934005803d0b8e002408a8119182a41dc021837711e601e420e80490461002e0069039000643ac0058a6309ae0052005c00d0002003c00583030b3227da005c00901461674005400d806a003200ac5bf1e2a01144798a64801b3bec05780032072135c4af800d1e26298c2df80251e2a011453280cf11e63052006c003149e40e426b8015001a00da00ac04b14c5004e042858b1615002681c80350012298c009834300063c1c50e862521d500260098a630b82001c004895f1df6006c04a80150135006e0098efb14c61704004895f003602a400ac3971e0e257c0018047010a0054585401b8026001c74f401394c602bc7ae80090152004c0c58003149a3c1a009c05b004e00244af80031e0e00cc00d84d10076004c1f18077024e053436781550489009e0048fa11d8e008402d800300f6257c783803309a20e5c00d803b004e3c4c28a8a5b1f16353c3af83e306fe1a9c4378076804f257c1cb803300b601ec00f80390a26353c1418046803f016c00f401b92be3c1c1cb803300b6021c78985b5003600e400fc94d07c61cc47be401b92be000c06485131a9e29341eb828102fa08c403c4013872e3df439586d1016614da004c0130012000c26b80c914c616fc78380af01560ee401c830300360114532401b92be00cc7898ac50eae1a2c1f187a680330284000805d183a0d3c049401380120f0453180c30ada257c7838a2314b22a6c2e483e31e2640fc28a876f015e1b440198534801300244af858b011602cc4af40098036298c00f80130032) (ReplayFast.packedGroup 1 0x14c601ac78380011e26001c0048019001a257c05e858b009e3a7a000c0070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24932 : (runProg 6 (evenMask 217) (s24932,get4 s24932 0) p24932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h36 h64 h76 h84 h85 h96 h99 h104 h108 h124 h127
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u100 := (R u36 Z1818 36)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s24932 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5071 u84 84) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z973,(R (R Z5816 u124 124) u127 127),Z973,Z973⟩,⟨(R Z1922 u69 69),(R Z6859 u108 108),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7761 u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5220 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z6086 u108 108),Z1182,Z1182⟩,⟨Z2207,Z7054,Z2207,Z2207⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u76 Z529 76),(R Z5435 u96 96),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1389,Z6362,Z1389,Z1389⟩,⟨Z2463,(R Z7300 u99 99),Z2463,Z2463⟩,Z3564⟩,⟨⟨(R u71 Z745 71),(R Z5599 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z6688 u104 104),Z1659,Z1659⟩,⟨Z2677,(R Z7541 u104 104),Z2677,Z2677⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5089 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,Z5854,Z990,Z990⟩,⟨(R Z1976 u104 104),(R Z6896 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2957 121),(R Z7792 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5312 u124 124) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),Z6174,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2253 36),Z7084,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3353⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z5472 u127 127),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R Z1415 u12 12),(R Z6432 u104 104),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R u121 Z2544 121),(R (R Z7378 u99 99) u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3644⟩,⟨⟨Z799,(R Z5627 u96 96),Z799,Z799⟩,⟨Z1746,Z6738,Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z7595,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5120 u84 84) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5964,Z1088,Z1088⟩,⟨Z2054,(R Z6941 u104 104),Z2054,Z2054⟩,⟨(R u57 Z3030 57),(R (R Z7824 u99 99) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5350 u96 96) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z6220 u108 108),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2344,(R Z7157 u99 99),Z2344,Z2344⟩,Z3428⟩,⟨⟨Z652,(R Z5507 u127 127),Z652,Z652⟩,⟨(R u126 Z1536 126),(R Z6544 u99 99),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2607,(R Z7448 u104 104),Z2607,Z2607⟩,Z3715⟩,⟨⟨Z879,(R (R Z5649 u96 96) u127 127),Z879,Z879⟩,⟨(R u36 Z1821 36),Z6792,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u126 Z2813 126),(R Z7698 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4966 u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5170 u84 84) u124 124),Z270,Z270⟩,⟨(R u7 Z1135 7),(R Z6014 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2151,Z6992,Z2151,Z2151⟩,(R u126 Z3198 126)⟩,⟨⟨(R u76 Z480 76),(R Z5414 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1349,Z6296,Z1349,Z1349⟩,⟨Z2404,(R Z7261 u108 108),Z2404,Z2404⟩,Z3498⟩,⟨⟨Z704,(R Z5549 u124 124),Z704,Z704⟩,⟨Z1591,(R Z6632 u99 99),Z1591,Z1591⟩,⟨Z2652,Z7491,Z2652,Z2652⟩,Z3783⟩,⟨⟨Z924,(R Z5766 u124 124),Z924,Z924⟩,⟨(R u36 Z1838 36),(R Z6835 u108 108),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2858,(R Z7729 u108 108),Z2858,Z2858⟩,(R Z5019 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5077 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,(R Z5826 u124 124),Z977,Z977⟩,⟨Z1928,(R Z6867 u99 99),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7765 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5241 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1200,Z6110,Z1200,Z1200⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z7061 u99 99),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3317⟩,⟨⟨(R u76 Z574 76),(R Z5439 u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1393,(R Z6374 u99 99),Z1393,Z1393⟩,⟨(R (R Z2503 u108 108) u128 128),Z7309,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,Z3570⟩,⟨⟨(R u71 Z751 71),(R Z5608 u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2681,(R Z7551 u99 99),Z2681,Z2681⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5095 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1056 85),(R Z5860 u124 124),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u7 Z1986 7),Z6918,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7801 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5326 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1268 121),Z6184,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2295,(R Z7091 u108 108),Z2295,Z2295⟩,Z3375⟩,⟨⟨Z609,(R Z5486 u124 124),Z609,Z609⟩,⟨Z1447,Z6448,Z1447,Z1447⟩,⟨(R u121 Z2551 121),Z7398,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3672⟩,⟨⟨(R u65 Z840 65),(R Z5634 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,Z6764,Z1758,Z1758⟩,⟨(R (R Z2745 u21 21) u61 61),(R Z7607 u104 104),(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩,(R (R Z4730 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5124 u84 84) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1103 85),Z5976,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u57 Z2095 57),Z6950,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R (R Z7829 u99 99) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),Z5373,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1325,Z6240,Z1325,Z1325⟩,⟨(R u126 Z2377 126),Z7173,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3445⟩,⟨⟨Z663,(R Z5513 u96 96),Z663,Z663⟩,⟨(R Z1547 u96 96),(R Z6554 u108 108),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨Z2612,(R Z7461 u99 99),Z2612,Z2612⟩,Z3733⟩,⟨⟨Z897,(R Z5715 u124 124),Z897,Z897⟩,⟨(R u36 Z1825 36),(R Z6802 u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2825,(R Z7705 u99 99),Z2825,Z2825⟩,(R Z4983 u96 96)⟩⟩,⟨⟨⟨Z288,(R Z5180 u84 84),Z288,Z288⟩,⟨(R u7 Z1148 7),Z6032,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7002 u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3206 126)⟩,⟨⟨Z485,Z5420,Z485,Z485⟩,⟨Z1365,Z6312,Z1365,Z1365⟩,⟨Z2429,(R Z7268 u108 108),Z2429,Z2429⟩,Z3515⟩,⟨⟨(R u7 Z713 7),Z5559,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z6640 u99 99) u108 108),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2664 u99 99),Z7512,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z3789⟩,⟨⟨Z942,(R Z5777 u124 124),Z942,Z942⟩,⟨Z1893,(R Z6841 u99 99),Z1893,Z1893⟩,⟨(R Z2873 u127 127),(R Z7736 u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5081 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,Z5832,Z981,Z981⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6876 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7772 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z334,(R Z5266 u124 124),Z334,Z334⟩,⟨Z1207,Z6130,Z1207,Z1207⟩,⟨(R (R Z2240 u99 99) u108 108),Z7068,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3322⟩,⟨⟨(R u76 Z580 76),Z5455,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1398,(R Z6386 u108 108),Z1398,Z1398⟩,⟨Z2507,(R Z7316 u108 108),Z2507,Z2507⟩,Z3583⟩,⟨⟨(R Z779 u12 12),(R (R Z5616 u96 96) u127 127),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,Z6723,Z1712,Z1712⟩,⟨(R u36 Z2685 36),(R Z7581 u99 99),(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5102 u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1064 85),(R Z5866 u124 124),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u7 Z1993 7),(R Z6925 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7810 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5342 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z6200,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7133 u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z635,(R Z5497 u124 124),Z635,Z635⟩,⟨(R u85 Z1475 85),Z6512,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7412,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3679⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5640 u96 96),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1762 u100 100),Z6779,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u85 Z2764 85),(R (R Z7614 u99 99) u108 108),(R u85 Z2764 85),(R u85 Z2764 85)⟩,(R (R Z4919 u84 84) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5147 u84 84) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u85 Z1108 85),Z5992,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u121 Z2119 121),Z6962,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3069 u124 124) u127 127),(R (R Z7845 u104 104) u108 108),(R (R Z3069 u124 124) u127 127),(R (R Z3069 u124 124) u127 127)⟩⟩,⟨⟨Z459,Z5383,Z459,Z459⟩,⟨Z1336,Z6260,Z1336,Z1336⟩,⟨(R u126 Z2386 126),(R Z7210 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3456⟩,⟨⟨Z679,(R Z5518 u96 96),Z679,Z679⟩,⟨Z1560,(R Z6576 u99 99),Z1560,Z1560⟩,⟨Z2632,(R (R Z7469 u99 99) u104 104),Z2632,Z2632⟩,Z3739⟩,⟨⟨Z909,(R Z5741 u124 124),Z909,Z909⟩,⟨(R u36 Z1829 36),(R Z6811 u99 99),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2836,(R (R Z7714 u99 99) u108 108),Z2836,Z2836⟩,(R (R Z4989 u96 96) u124 124)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5185 u84 84) u124 124),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1163 71),Z6046,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2185 u108 108),Z7015,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R Z514 u12 12),Z5425,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,Z6328,Z1374,Z1374⟩,⟨(R Z2448 u127 127),(R (R Z7283 u104 104) u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3533⟩,⟨⟨(R u7 Z722 7),(R Z5576 u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u64 Z1613 64),(R Z6656 u104 104),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2668,Z7523,Z2668,Z2668⟩,Z3806⟩,⟨⟨Z961,(R Z5794 u124 124),Z961,Z961⟩,⟨Z1902,Z6847,Z1902,Z1902⟩,⟨Z2878,(R Z7744 u108 108),Z2878,Z2878⟩,(R Z5040 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5085 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,(R (R Z5837 u124 124) u127 127),Z985,Z985⟩,⟨(R Z1972 u104 104),Z6888,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2953 121),(R Z7779 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z5296 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6148,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2245,(R Z7075 u99 99),Z2245,Z2245⟩,Z3337⟩,⟨⟨(R u76 Z589 76),(R Z5462 u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1405,Z6412,Z1405,Z1405⟩,⟨(R u121 Z2535 121),Z7353,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3595⟩,⟨⟨(R u76 Z785 76),(R Z5620 u96 96),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1726 36),(R Z6727 u108 108),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u124 124),Z7588,(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R (R Z2716 u84 84) u100 100) u124 124)⟩,(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5116 u84 84) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R (R Z5871 u124 124) u127 127),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u71 Z2018 71),Z6933,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),(R Z7814 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z5346 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,Z6212,Z1282,Z1282⟩,⟨Z2332,(R Z7148 u108 108),Z2332,Z2332⟩,Z3413⟩,⟨⟨(R Z647 u69 69),(R Z5502 u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u85 Z1490 85),Z6532,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨Z2589,Z7435,Z2589,Z2589⟩,Z3708⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R Z5645 u96 96) u124 124),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u36 Z1773 36),Z6784,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u126 Z2806 126),(R (R Z7623 u104 104) u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4953 u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5156 u84 84) u127 127),Z247,Z247⟩,⟨Z1114,(R Z6004 u99 99),Z1114,Z1114⟩,⟨(R u121 Z2126 121),Z6983,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u76 Z470 76),(R Z5402 u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1340,(R Z6280 u108 108),Z1340,Z1340⟩,⟨(R u126 Z2393 126),(R Z7244 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩,⟨⟨Z689,Z5537,Z689,Z689⟩,⟨Z1569,Z6592,Z1569,Z1569⟩,⟨Z2640,(R (R Z7479 u104 104) u108 108),Z2640,Z2640⟩,Z3776⟩,⟨⟨(R Z913 u84 84),(R (R Z5752 u124 124) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u36 Z1833 36),Z6829,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2852,(R Z7719 u108 108),Z2852,Z2852⟩,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R (R Z5192 u84 84) u124 124) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z6074 u99 99),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨Z2189,(R Z7021 u99 99),Z2189,Z2189⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u76 Z522 76),(R Z5429 u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1381,Z6348,Z1381,Z1381⟩,⟨(R Z2453 u127 127),Z7293,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3547⟩,⟨⟨(R u71 Z736 71),(R Z5580 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1623,(R (R Z6674 u104 104) u108 108),Z1623,Z1623⟩,⟨Z2673,Z7529,Z2673,Z2673⟩,Z3830⟩,⟨⟨(R Z968 u84 84),(R Z5801 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1914,(R Z6852 u108 108),Z1914,Z1914⟩,⟨Z2911,(R Z7752 u99 99),Z2911,Z2911⟩,(R Z5052 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5072 u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z974,Z5820,Z974,Z974⟩,⟨(R Z1923 u69 69),(R (R Z6864 u99 99) u104 104),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7762 u104 104),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5233 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,Z6092,Z1193,Z1193⟩,⟨Z2210,Z7055,Z2210,Z2210⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨Z535,(R Z5436 u96 96),Z535,Z535⟩,⟨Z1390,Z6364,Z1390,Z1390⟩,⟨Z2472,(R Z7302 u104 104),Z2472,Z2472⟩,Z3566⟩,⟨⟨(R u71 Z746 71),(R Z5603 u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),(R Z6694 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u36 Z2678 36),(R Z7542 u108 108),(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5091 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z992,(R Z5855 u124 124),Z992,Z992⟩,⟨Z1977,(R Z6897 u108 108),Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z7793 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5314 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),Z6176,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z7085,Z2254,Z2254⟩,Z3357⟩,⟨⟨(R (R u76 Z597 76) u108 108),(R Z5479 u124 124),(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,⟨(R Z1417 u12 12),(R Z6434 u108 108),(R Z1417 u12 12),(R Z1417 u12 12)⟩,⟨(R u121 Z2547 121),(R Z7380 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3645⟩,⟨⟨(R u76 Z802 76),(R (R Z5630 u96 96) u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1755,(R Z6741 u99 99),Z1755,Z1755⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7596,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩,(R (R Z4466 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5121 u84 84) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1098 u21 21) u30 30) u54 54),Z5968,(R (R (R Z1098 u21 21) u30 30) u54 54),(R (R (R Z1098 u21 21) u30 30) u54 54)⟩,⟨Z2083,(R Z6942 u108 108),Z2083,Z2083⟩,⟨(R u57 Z3031 57),(R (R Z7825 u99 99) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5351 u96 96) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6224,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2345,(R (R Z7163 u104 104) u108 108),Z2345,Z2345⟩,Z3430⟩,⟨⟨Z653,(R (R Z5508 u124 124) u127 127),Z653,Z653⟩,⟨(R u126 Z1544 126),Z6548,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2608,(R Z7449 u108 108),Z2608,Z2608⟩,Z3716⟩,⟨⟨Z882,(R (R Z5650 u96 96) u124 124),Z882,Z882⟩,⟨(R u36 Z1822 36),Z6796,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2815 126),(R Z7700 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4977 u124 124)⟩⟩,⟨⟨⟨Z271,(R (R Z5176 u84 84) u124 124),Z271,Z271⟩,⟨(R u7 Z1137 7),Z6020,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6994 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u76 Z481 76),(R Z5415 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1355,Z6300,Z1355,Z1355⟩,⟨Z2407,Z7262,Z2407,Z2407⟩,Z3501⟩,⟨⟨Z705,(R Z5550 u127 127),Z705,Z705⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z6634 u99 99) u104 104),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R Z2660 u99 99),(R Z7494 u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3784⟩,⟨⟨Z926,Z5768,Z926,Z926⟩,⟨Z1871,Z6837,Z1871,Z1871⟩,⟨Z2863,Z7732,Z2863,Z2863⟩,(R Z5020 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5078 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z978,Z5829,Z978,Z978⟩,⟨Z1931,(R Z6868 u99 99),Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z7768,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5242 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,Z6112,Z1203,Z1203⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z7063 u104 104),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3318⟩,⟨⟨(R u76 Z575 76),(R Z5440 u96 96),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1394,Z6380,Z1394,Z1394⟩,⟨(R (R Z2504 u104 104) u128 128),Z7310,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3572⟩,⟨⟨Z758,(R Z5610 u96 96),Z758,Z758⟩,⟨(R u65 Z1703 65),Z6716,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u36 Z2682 36),(R (R Z7557 u104 104) u108 108),(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5096 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 Z1058 85),(R Z5861 u127 127),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨(R u7 Z1987 7),Z6919,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7802 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5327 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1270 121),Z6192,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z7119,Z2310,Z2310⟩,Z3380⟩,⟨⟨Z615,(R Z5487 u127 127),Z615,Z615⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),Z6496,(R (R (R Z1469 u21 21) u30 30) u61 61),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z2560,Z7400,Z2560,Z2560⟩,Z3674⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5635 u96 96),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R Z1759 u100 100),Z6765,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2757,(R Z7608 u108 108),Z2757,Z2757⟩,(R Z4906 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5125 u84 84) u96 96) u124 124),Z141,Z141⟩,⟨(R u85 Z1104 85),Z5980,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u121 Z2112 121),Z6951,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3058 121),(R Z7831 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z430 65),Z5375,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,Z6244,Z1326,Z1326⟩,⟨(R u126 Z2380 126),Z7179,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3451⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5515 u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1553,(R Z6556 u108 108),Z1553,Z1553⟩,⟨Z2613,(R Z7463 u104 104),Z2613,Z2613⟩,Z3735⟩,⟨⟨Z899,Z5717,Z899,Z899⟩,⟨(R u36 Z1826 36),Z6807,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2826,(R Z7707 u104 104),Z2826,Z2826⟩,(R Z4985 u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z5181 u84 84) u124 124),Z289,Z289⟩,⟨(R u7 Z1149 7),Z6036,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,(R Z7005 u108 108),Z2171,Z2171⟩,(R u126 Z3207 126)⟩,⟨⟨Z486,Z5421,Z486,Z486⟩,⟨Z1369,Z6316,Z1369,Z1369⟩,⟨Z2432,(R (R Z7273 u99 99) u104 104),Z2432,Z2432⟩,Z3527⟩,⟨⟨(R u7 Z716 7),(R Z5564 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R Z6644 u99 99),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2665 u99 99),(R Z7515 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3801⟩,⟨⟨Z943,(R Z5781 u124 124),Z943,Z943⟩,⟨Z1898,(R Z6843 u104 104),Z1898,Z1898⟩,⟨(R Z2875 u127 127),(R Z7737 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z5034 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5082 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R Z5833 u124 124),Z982,Z982⟩,⟨Z1957,(R Z6877 u104 104),Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z7774,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5275 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,Z6136,Z1212,Z1212⟩,⟨(R Z2241 u99 99),Z7069,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3324⟩,⟨⟨(R u76 Z583 76),Z5456,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1399,Z6392,Z1399,Z1399⟩,⟨(R u57 Z2509 57),(R Z7328 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3589⟩,⟨⟨(R Z780 u12 12),(R Z5617 u96 96),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1720,(R Z6724 u99 99),Z1720,Z1720⟩,⟨(R u36 Z2686 36),Z7582,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5112 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1067 85),(R (R Z5868 u124 124) u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u7 Z1995 7),(R Z6927 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7811 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R Z5343 u96 96),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u121 Z1277 121),Z6202,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,(R Z7138 u99 99),Z2323,Z2323⟩,Z3386⟩,⟨⟨Z641,(R Z5498 u127 127),Z641,Z641⟩,⟨(R u85 Z1478 85),(R Z6516 u104 104),(R u85 Z1478 85),(R u85 Z1478 85)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7416 u99 99),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u65 Z851 65),(R (R Z5641 u96 96) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1763,Z6780,Z1763,Z1763⟩,⟨Z2766,(R Z7615 u99 99),Z2766,Z2766⟩,(R Z4935 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5148 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1109 85),Z5996,(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u121 Z2121 121),Z6963,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z3088 64),(R Z7849 u108 108),(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5388 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1337,(R Z6268 u99 99),Z1337,Z1337⟩,⟨(R u126 Z2388 126),(R Z7220 u99 99),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3458⟩,⟨⟨Z680,(R (R Z5519 u96 96) u124 124),Z680,Z680⟩,⟨Z1563,Z6580,Z1563,Z1563⟩,⟨Z2634,(R (R Z7470 u99 99) u108 108),Z2634,Z2634⟩,Z3756⟩,⟨⟨Z910,(R Z5745 u124 124),Z910,Z910⟩,⟨(R u36 Z1830 36),(R Z6813 u104 104),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2838,(R Z7715 u99 99),Z2838,Z2838⟩,(R (R Z4990 u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5186 u84 84) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1165 71),Z6052,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2186 u108 108),(R (R Z7017 u99 99) u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u64 Z3220 64)⟩,⟨⟨(R Z515 u12 12),Z5426,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1375,(R Z6332 u104 104),Z1375,Z1375⟩,⟨(R Z2450 u127 127),(R Z7286 u104 104),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3534⟩,⟨⟨(R u7 Z723 7),Z5577,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1614,(R Z6660 u108 108),Z1614,Z1614⟩,⟨(R u36 Z2669 36),(R Z7524 u99 99),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z3808⟩,⟨⟨(R Z964 u84 84),(R Z5795 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1903,Z6848,Z1903,Z1903⟩,⟨(R u64 Z2887 64),(R Z7748 u99 99),(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z5041 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z5086 u84 84) u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z987,(R Z5841 u124 124),Z987,Z987⟩,⟨(R Z1973 u104 104),Z6891,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2954 121),(R (R Z7787 u104 104) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5301 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z6150 u104 104),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u36 Z2247 36),(R Z7077 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3341⟩,⟨⟨(R u76 Z593 76),(R Z5463 u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1407,Z6416,Z1407,Z1407⟩,⟨(R u121 Z2538 121),(R Z7358 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3609⟩,⟨⟨Z788,(R (R Z5623 u96 96) u124 124),Z788,Z788⟩,⟨Z1729,Z6732,Z1729,Z1729⟩,⟨(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z7590 u99 99),(R (R (R Z2717 u84 84) u100 100) u124 124),(R (R (R Z2717 u84 84) u100 100) u124 124)⟩,(R Z4317 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5117 u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5872 u124 124) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u71 Z2019 71),Z6936,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R (R Z7818 u99 99) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5347 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z6214 u104 104),Z1288,Z1288⟩,⟨Z2334,Z7151,Z2334,Z2334⟩,Z3422⟩,⟨⟨(R Z649 u69 69),(R Z5504 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1496,Z6536,Z1496,Z1496⟩,⟨Z2590,(R Z7440 u108 108),Z2590,Z2590⟩,Z3710⟩,⟨⟨Z864,(R (R Z5646 u96 96) u127 127),Z864,Z864⟩,⟨Z1791,(R Z6786 u99 99),Z1791,Z1791⟩,⟨(R u126 Z2807 126),Z7688,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4955⟩⟩,⟨⟨⟨Z267,(R Z5158 u84 84),Z267,Z267⟩,⟨Z1116,Z6008,Z1116,Z1116⟩,⟨(R u121 Z2128 121),Z6984,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z476,(R Z5406 u124 124),Z476,Z476⟩,⟨Z1341,Z6284,Z1341,Z1341⟩,⟨(R u126 Z2394 126),(R Z7253 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3472⟩,⟨⟨Z692,Z5538,Z692,Z692⟩,⟨Z1574,Z6600,Z1574,Z1574⟩,⟨Z2643,(R Z7484 u108 108),Z2643,Z2643⟩,Z3778⟩,⟨⟨(R Z914 u84 84),Z5754,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u36 Z1835 36),Z6831,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2854,(R (R Z7723 u104 104) u108 108),Z2854,Z2854⟩,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5195 u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z6076 u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,(R (R Z7027 u104 104) u108 108),Z2194,Z2194⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u76 Z523 76),(R Z5432 u96 96),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1384,Z6350,Z1384,Z1384⟩,⟨Z2454,Z7294,Z2454,Z2454⟩,Z3548⟩,⟨⟨(R u71 Z739 71),(R Z5582 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u64 Z1624 64),(R (R Z6676 u104 104) u108 108),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u36 Z2674 36),Z7530,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z3833⟩,⟨⟨Z969,(R Z5805 u124 124),Z969,Z969⟩,⟨(R Z1919 u69 69),(R Z6856 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7753 u99 99),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R Z5054 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5073 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z975,(R Z5821 u124 124),Z975,Z975⟩,⟨Z1924,(R (R Z6865 u99 99) u108 108),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z7763 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z5238 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,Z6100,Z1195,Z1195⟩,⟨Z2213,Z7058,Z2213,Z2213⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨Z545,(R Z5437 u96 96),Z545,Z545⟩,⟨Z1391,Z6368,Z1391,Z1391⟩,⟨Z2484,(R Z7303 u108 108),Z2484,Z2484⟩,Z3568⟩,⟨⟨(R u71 Z748 71),(R (R Z5606 u96 96) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6708,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2679,(R (R Z7547 u99 99) u104 104),Z2679,Z2679⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5093 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 Z1053 85),(R Z5856 u127 127),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u7 Z1981 7),Z6909,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R (R Z7798 u99 99) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),Z5320,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z6178,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2256 36),(R Z7088 u99 99),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3372⟩,⟨⟨(R (R u76 Z598 76) u108 108),(R Z5480 u127 127),(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,⟨(R u76 Z1423 76),(R Z6436 u108 108),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 Z2548 121),(R Z7382 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨Z811,(R (R Z5631 u96 96) u127 127),Z811,Z811⟩,⟨Z1756,Z6749,Z1756,Z1756⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z7601 u108 108),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩,(R Z4545 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5122 u84 84) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1101 u21 21) u30 30) u54 54),Z5972,(R (R (R Z1101 u21 21) u30 30) u54 54),(R (R (R Z1101 u21 21) u30 30) u54 54)⟩,⟨(R u57 Z2086 57),Z6946,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),(R (R Z7826 u99 99) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),Z5363,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z6232,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2346,(R Z7168 u108 108),Z2346,Z2346⟩,Z3441⟩,⟨⟨Z654,(R Z5511 u96 96),Z654,Z654⟩,⟨(R u126 Z1545 126),(R Z6550 u104 104),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2610,(R Z7454 u99 99),Z2610,Z2610⟩,Z3718⟩,⟨⟨Z888,(R (R Z5651 u96 96) u127 127),Z888,Z888⟩,⟨(R u36 Z1823 36),(R Z6799 u99 99),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2816 126),(R Z7701 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨Z286,(R (R Z5177 u84 84) u127 127),Z286,Z286⟩,⟨(R u7 Z1139 7),Z6024,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6995,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z482 76),(R (R Z5417 u124 124) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1358,Z6308,Z1358,Z1358⟩,⟨Z2413,(R Z7265 u99 99),Z2413,Z2413⟩,Z3505⟩,⟨⟨(R u7 Z707 7),(R Z5557 u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z6636 u99 99) u104 104),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R Z2662 u99 99),(R Z7497 u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3786⟩,⟨⟨Z938,(R Z5772 u124 124),Z938,Z938⟩,⟨Z1879,Z6839,Z1879,Z1879⟩,⟨Z2864,Z7733,Z2864,Z2864⟩,Z5022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5079 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z979,(R Z5830 u124 124),Z979,Z979⟩,⟨Z1937,(R Z6869 u104 104),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R Z7769 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5245 u96 96) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1205,Z6114,Z1205,Z1205⟩,⟨(R Z2238 u108 108),(R Z7064 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3319⟩,⟨⟨(R u76 Z577 76),(R (R Z5441 u96 96) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1395,(R Z6382 u104 104),Z1395,Z1395⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z7313 u99 99),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,Z3574⟩,⟨⟨Z761,(R Z5611 u96 96),Z761,Z761⟩,⟨(R u65 Z1704 65),Z6717,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u36 Z2683 36),(R Z7560 u104 104),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5100 u84 84) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1060 85),(R (R Z5862 u124 124) u127 127),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u7 Z1990 7),Z6922,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),(R Z7804 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5338 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1271 121),Z6194,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7123 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3382⟩,⟨⟨Z621,(R Z5492 u124 124),Z621,Z621⟩,⟨(R (R Z1470 u30 30) u61 61),Z6500,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2563,Z7401,Z2563,Z2563⟩,Z3675⟩,⟨⟨(R u65 Z845 65),(R (R Z5636 u96 96) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),Z6769,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u85 Z2758 85),Z7610,(R u85 Z2758 85),(R u85 Z2758 85)⟩,(R (R Z4908 u84 84) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u85 Z1105 85),Z5988,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u121 Z2115 121),(R Z6955 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R (R Z7843 u104 104) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z5376,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z6252,Z1328,Z1328⟩,⟨(R u126 Z2382 126),Z7193,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3454⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5516 u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1554,Z6560,Z1554,Z1554⟩,⟨Z2620,(R Z7464 u108 108),Z2620,Z2620⟩,Z3737⟩,⟨⟨Z907,(R Z5730 u124 124),Z907,Z907⟩,⟨(R u36 Z1827 36),Z6808,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2827,(R Z7708 u108 108),Z2827,Z2827⟩,(R Z4986 u96 96)⟩⟩,⟨⟨⟨Z290,(R (R Z5182 u84 84) u127 127),Z290,Z290⟩,⟨(R u85 (R u71 Z1158 71) 85),Z6040,(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨Z2180,(R Z7009 u99 99),Z2180,Z2180⟩,(R u126 Z3208 126)⟩,⟨⟨Z491,Z5422,Z491,Z491⟩,⟨Z1372,(R Z6322 u99 99),Z1372,Z1372⟩,⟨Z2434,(R (R Z7274 u99 99) u108 108),Z2434,Z2434⟩,Z3530⟩,⟨⟨(R u7 Z719 7),(R Z5565 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1611,(R Z6646 u99 99),Z1611,Z1611⟩,⟨Z2666,(R Z7518 u108 108),Z2666,Z2666⟩,Z3803⟩,⟨⟨Z954,(R Z5784 u124 124),Z954,Z954⟩,⟨Z1899,(R Z6844 u108 108),Z1899,Z1899⟩,⟨(R Z2876 u127 127),(R Z7741 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z5035 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5083 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z983,(R Z5835 u124 124),Z983,Z983⟩,⟨Z1968,(R Z6879 u108 108),Z1968,Z1968⟩,⟨(R u121 Z2951 121),(R (R Z7777 u99 99) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5283 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,Z6138,Z1224,Z1224⟩,⟨Z2243,Z7072,Z2243,Z2243⟩,Z3326⟩,⟨⟨(R u76 Z584 76),Z5459,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1401,Z6400,Z1401,Z1401⟩,⟨(R u57 Z2512 57),(R Z7349 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3591⟩,⟨⟨Z782,(R Z5618 u96 96),Z782,Z782⟩,⟨(R u36 Z1723 36),Z6725,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2693,(R Z7584 u108 108),Z2693,Z2693⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5113 u84 84) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R Z5869 u124 124),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R u7 Z1996 7),(R Z6928 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7812 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z387,(R Z5344 u96 96),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z6206 u99 99),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2325,(R Z7141 u108 108),Z2325,Z2325⟩,Z3388⟩,⟨⟨Z644,Z5499,Z644,Z644⟩,⟨(R u85 Z1481 85),(R Z6518 u108 108),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7418 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3696⟩,⟨⟨(R u65 Z853 65),(R (R Z5642 u96 96) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1764 u100 100),Z6782,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2800 126),(R Z7617 u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4950 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5150 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1110 85),Z6000,(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨(R u121 Z2123 121),Z6965,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3090 64),(R Z7850 u108 108),(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z464 u12 12),(R Z5395 u124 124),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1338,Z6272,Z1338,Z1338⟩,⟨(R u126 Z2390 126),(R Z7223 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3469⟩,⟨⟨Z683,(R (R Z5520 u96 96) u127 127),Z683,Z683⟩,⟨Z1566,(R Z6584 u104 104),Z1566,Z1566⟩,⟨Z2635,(R Z7471 u99 99),Z2635,Z2635⟩,Z3763⟩,⟨⟨(R Z911 u84 84),(R Z5746 u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u36 Z1831 36),(R Z6814 u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2839,(R Z7716 u99 99),Z2839,Z2839⟩,Z5005⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5188 u84 84) u124 124),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z6060,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2187,(R (R Z7018 u99 99) u108 108),Z2187,Z2187⟩,Z3231⟩,⟨⟨(R Z518 u12 12),Z5427,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1377,(R Z6334 u108 108),Z1377,Z1377⟩,⟨(R Z2451 u127 127),(R Z7288 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3545⟩,⟨⟨(R u7 Z725 7),Z5578,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u64 Z1615 64),Z6664,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2670,(R Z7526 u104 104),Z2670,Z2670⟩,Z3823⟩,⟨⟨(R Z966 u84 84),Z5796,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1905,(R Z6849 u99 99),Z1905,Z1905⟩,⟨Z2888,(R (R Z7749 u99 99) u104 104),Z2888,Z2888⟩,(R Z5045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5087 u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z988,(R Z5846 u127 127),Z988,Z988⟩,⟨(R Z1974 u104 104),Z6892,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2955 121),(R Z7790 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5305 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z6154 u108 108),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2248,(R Z7078 u108 108),Z2248,Z2248⟩,Z3351⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z5466,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,⟨Z1409,(R Z6424 u99 99),Z1409,Z1409⟩,⟨(R u121 Z2541 121),(R Z7363 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨(R u76 Z791 76),(R (R Z5624 u96 96) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1743,Z6733,Z1743,Z1743⟩,⟨(R (R (R Z2718 u84 84) u100 100) u124 124),(R Z7592 u104 104),(R (R (R Z2718 u84 84) u100 100) u124 124),(R (R (R Z2718 u84 84) u100 100) u124 124)⟩,(R Z4319 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5118 u84 84) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5956,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u71 Z2023 71),Z6937,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),(R Z7822 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z5348 u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1302,(R Z6216 u104 104),Z1302,Z1302⟩,⟨Z2336,(R (R Z7153 u99 99) u104 104),Z2336,Z2336⟩,Z3425⟩,⟨⟨(R Z650 u69 69),(R Z5505 u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u126 Z1533 126),Z6538,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2602,Z7444,Z2602,Z2602⟩,Z3712⟩,⟨⟨Z875,(R Z5647 u96 96),Z875,Z875⟩,⟨(R u36 Z1819 36),(R Z6788 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 Z2809 126),(R Z7693 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4964 u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z5163 u84 84) u124 124),Z268,Z268⟩,⟨Z1118,(R Z6010 u104 104),Z1118,Z1118⟩,⟨Z2131,(R Z6985 u99 99),Z2131,Z2131⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u76 Z478 76),(R Z5410 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1346,Z6292,Z1346,Z1346⟩,⟨Z2401,(R Z7258 u99 99),Z2401,Z2401⟩,Z3475⟩,⟨⟨Z702,(R Z5540 u124 124),Z702,Z702⟩,⟨Z1578,(R Z6602 u99 99),Z1578,Z1578⟩,⟨Z2644,(R Z7485 u108 108),Z2644,Z2644⟩,Z3780⟩,⟨⟨Z915,(R Z5759 u124 124),Z915,Z915⟩,⟨(R u36 Z1836 36),(R Z6832 u99 99),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2855,(R Z7726 u104 104),Z2855,Z2855⟩,Z5012⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z5206 u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z6080,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,(R Z7032 u108 108),Z2196,Z2196⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u76 Z525 76),(R Z5433 u96 96),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1385,Z6352,Z1385,Z1385⟩,⟨Z2459,Z7297,Z2459,Z2459⟩,Z3550⟩,⟨⟨(R u71 Z740 71),(R Z5584 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u64 Z1625 64),(R Z6680 u104 104),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2675,Z7531,Z2675,Z2675⟩,Z3835⟩,⟨⟨Z971,(R Z5809 u124 124),Z971,Z971⟩,⟨(R Z1920 u69 69),Z6857,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2926 u128 128),(R Z7755 u108 108),(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z5056 u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5075 u84 84) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z976,(R Z5822 u127 127),Z976,Z976⟩,⟨Z1925,(R Z6866 u99 99),Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R Z7764 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5240 u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1197,Z6108,Z1197,Z1197⟩,⟨Z2234,Z7059,Z2234,Z2234⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u76 Z573 76),(R Z5438 u96 96),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1392,Z6370,Z1392,Z1392⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),Z7307,(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,Z3569⟩,⟨⟨(R u71 Z749 71),(R (R Z5607 u96 96) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6713,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u36 Z2680 36),(R (R Z7548 u99 99) u108 108),(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5094 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1054 85),(R Z5858 u124 124),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u7 Z1984 7),(R Z6913 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),(R (R Z7799 u99 99) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5325 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1265 121),Z6180,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2259 36),(R Z7090 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3373⟩,⟨⟨Z599,Z5483,Z599,Z599⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),Z6440,(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u121 Z2550 121),(R (R Z7388 u104 104) u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3663⟩,⟨⟨(R u1 Z814 1),(R Z5632 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z6757 u99 99),Z1757,Z1757⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z7605 u99 99),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5123 u84 84) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5974,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),Z6949,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3033 57),(R (R Z7828 u99 99) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z5371 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,Z6236,Z1317,Z1317⟩,⟨Z2347,(R Z7169 u108 108),Z2347,Z2347⟩,Z3443⟩,⟨⟨Z657,(R Z5512 u96 96),Z657,Z657⟩,⟨(R u126 Z1546 126),(R Z6552 u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2611,(R Z7457 u108 108),Z2611,Z2611⟩,Z3721⟩,⟨⟨Z895,(R (R (R Z5652 u96 96) u124 124) u127 127),Z895,Z895⟩,⟨(R u36 Z1824 36),(R Z6801 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u126 Z2818 126),Z7704,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4982 u96 96)⟩⟩,⟨⟨⟨Z287,(R Z5178 u84 84),Z287,Z287⟩,⟨(R u7 Z1146 7),Z6028,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6997 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u126 Z3205 126)⟩,⟨⟨Z484,(R Z5418 u96 96),Z484,Z484⟩,⟨Z1363,Z6310,Z1363,Z1363⟩,⟨Z2428,(R Z7267 u104 104),Z2428,Z2428⟩,Z3509⟩,⟨⟨(R u7 Z710 7),(R Z5558 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z6638 u99 99) u108 108),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2663 u99 99),Z7499,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3787⟩,⟨⟨Z940,(R Z5773 u127 127),Z940,Z940⟩,⟨Z1885,Z6840,Z1885,Z1885⟩,⟨(R Z2872 u127 127),(R Z7734 u99 99),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z5027 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5080 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z980,(R Z5831 u127 127),Z980,Z980⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z6874 u104 104) u108 108),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7771 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5246 u96 96) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1206,Z6126,Z1206,Z1206⟩,⟨(R (R Z2239 u99 99) u108 108),Z7066,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3321⟩,⟨⟨(R u76 Z578 76),(R (R Z5442 u96 96) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1396,(R Z6384 u104 104),Z1396,Z1396⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z7315 u104 104),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,Z3581⟩,⟨⟨Z774,(R (R Z5615 u96 96) u124 124),Z774,Z774⟩,⟨(R Z1706 u99 99),Z6721,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2684,Z7578,Z2684,Z2684⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5101 u84 84) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1062 85),(R Z5864 u124 124),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u7 Z1992 7),Z6923,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),(R (R Z7808 u104 104) u108 108),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5341 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),Z6196,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7124 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3384⟩,⟨⟨Z623,(R Z5493 u127 127),Z623,Z623⟩,⟨(R (R (R Z1472 u21 21) u30 30) u61 61),(R Z6508 u99 99),(R (R (R Z1472 u21 21) u30 30) u61 61),(R (R (R Z1472 u21 21) u30 30) u61 61)⟩,⟨Z2576,(R Z7407 u108 108),Z2576,Z2576⟩,Z3677⟩,⟨⟨(R u65 Z847 65),(R (R Z5637 u96 96) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1761 u100 100),(R Z6774 u104 104),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u85 Z2761 85),(R (R Z7613 u99 99) u104 104),(R u85 Z2761 85),(R u85 Z2761 85)⟩,(R Z4918 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5146 u84 84) u124 124),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u85 Z1107 85),Z5990,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R u121 Z2117 121),Z6958,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R (R Z7844 u104 104) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z440,(R Z5380 u124 124),Z440,Z440⟩,⟨Z1331,Z6256,Z1331,Z1331⟩,⟨(R u126 Z2384 126),(R Z7198 u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3455⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5517 u96 96),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1557,Z6568,Z1557,Z1557⟩,⟨Z2623,Z7465,Z2623,Z2623⟩,Z3738⟩,⟨⟨Z908,(R Z5731 u127 127),Z908,Z908⟩,⟨(R u36 Z1828 36),Z6810,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2830,(R (R Z7713 u99 99) u104 104),Z2830,Z2830⟩,(R Z4987 u96 96)⟩⟩,⟨⟨⟨Z293,(R Z5184 u84 84),Z293,Z293⟩,⟨(R u71 Z1161 71),Z6044,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2183 u108 108),(R Z7012 u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 Z3209 126)⟩,⟨⟨Z493,Z5423,Z493,Z493⟩,⟨Z1373,(R Z6324 u99 99),Z1373,Z1373⟩,⟨Z2438,(R Z7277 u99 99),Z2438,Z2438⟩,Z3531⟩,⟨⟨(R u7 Z720 7),(R Z5575 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1612,(R Z6652 u99 99),Z1612,Z1612⟩,⟨Z2667,Z7520,Z2667,Z2667⟩,Z3805⟩,⟨⟨Z958,(R (R Z5788 u124 124) u127 127),Z958,Z958⟩,⟨Z1900,Z6846,Z1900,Z1900⟩,⟨(R Z2877 u127 127),(R Z7743 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z5037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5084 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z984,(R Z5836 u127 127),Z984,Z984⟩,⟨(R Z1971 u104 104),Z6887,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2952 121),(R (R Z7778 u99 99) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5290 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z6142 u99 99),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u36 Z2244 36),Z7073,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3328⟩,⟨⟨(R u76 Z586 76),Z5460,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1403,Z6408,Z1403,Z1403⟩,⟨(R u57 Z2518 57),Z7351,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨(R Z783 u12 12),(R Z5619 u96 96),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1724 36),(R Z6726 u104 104),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2714 u84 84) u124 124),Z7586,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5114 u84 84) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5870 u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u7 Z1997 7),Z6932,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z7813 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5345 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z6208 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2330,(R Z7145 u99 99),Z2330,Z2330⟩,Z3390⟩,⟨⟨(R Z646 u69 69),(R Z5501 u124 124),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u85 Z1487 85),Z6524,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7419 u108 108),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3707⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5644 u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨(R u36 Z1771 36),Z6783,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u126 Z2803 126),(R Z7619 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4952⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5155 u84 84) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,(R Z6002 u99 99),Z1113,Z1113⟩,⟨(R u121 Z2125 121),(R Z6967 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3095 u58 58)⟩,⟨⟨(R u76 Z469 76),(R Z5401 u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1339,(R Z6276 u104 104),Z1339,Z1339⟩,⟨(R u126 Z2391 126),(R Z7243 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3470⟩,⟨⟨Z685,Z5534,Z685,Z685⟩,⟨Z1568,(R Z6588 u108 108),Z1568,Z1568⟩,⟨Z2637,(R Z7473 u99 99),Z2637,Z2637⟩,Z3775⟩,⟨⟨(R Z912 u84 84),(R Z5748 u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u36 Z1832 36),Z6816,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2849,(R Z7717 u99 99),Z2849,Z2849⟩,Z5007⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5190 u84 84) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z6068,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R Z2188 u108 108),(R Z7020 u99 99),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z519,Z5428,Z519,Z519⟩,⟨Z1378,Z6340,Z1378,Z1378⟩,⟨(R Z2452 u127 127),(R Z7289 u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3546⟩,⟨⟨(R u71 Z733 71),(R Z5579 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u64 Z1616 64),Z6672,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2671,(R Z7527 u108 108),Z2671,Z2671⟩,Z3824⟩,⟨⟨(R Z967 u84 84),(R Z5800 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R Z6851 u104 104),Z1911,Z1911⟩,⟨Z2897,(R (R Z7750 u99 99) u108 108),Z2897,Z2897⟩,(R Z5049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5088 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,(R (R Z5852 u124 124) u127 127),Z989,Z989⟩,⟨Z1975,(R Z6894 u99 99),Z1975,Z1975⟩,⟨(R u121 Z2956 121),(R Z7791 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5310 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,Z6172,Z1235,Z1235⟩,⟨(R u36 Z2250 36),Z7082,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3352⟩,⟨⟨(R (R u76 Z595 76) u108 108),(R Z5471 u124 124),(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,⟨Z1412,Z6428,Z1412,Z1412⟩,⟨(R u121 Z2542 121),(R Z7366 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u76 Z797 76),(R Z5625 u96 96),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1744,Z6734,Z1744,Z1744⟩,⟨Z2719,(R Z7593 u108 108),Z2719,Z2719⟩,(R Z4451 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5119 u84 84) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5960,Z1076,Z1076⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6939 u99 99),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u57 Z3029 57),(R (R (R Z7823 u99 99) u104 104) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5349 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6218 u108 108),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2342,(R (R Z7154 u99 99) u108 108),Z2342,Z2342⟩,Z3427⟩,⟨⟨(R Z651 u69 69),(R Z5506 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u126 Z1535 126),(R Z6542 u99 99),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2605,(R Z7446 u99 99),Z2605,Z2605⟩,Z3713⟩,⟨⟨Z877,(R (R Z5648 u96 96) u124 124),Z877,Z877⟩,⟨(R u36 Z1820 36),(R Z6789 u108 108),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 Z2812 126),Z7695,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨Z269,(R Z5169 u84 84),Z269,Z269⟩,⟨Z1128,(R Z6012 u104 104),Z1128,Z1128⟩,⟨Z2136,(R Z6988 u108 108),Z2136,Z2136⟩,(R u126 Z3197 126)⟩,⟨⟨(R u76 Z479 76),(R Z5413 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1347,Z6294,Z1347,Z1347⟩,⟨Z2402,(R Z7260 u104 104),Z2402,Z2402⟩,Z3489⟩,⟨⟨Z703,(R Z5541 u127 127),Z703,Z703⟩,⟨Z1590,(R Z6614 u108 108),Z1590,Z1590⟩,⟨Z2646,Z7490,Z2646,Z2646⟩,Z3782⟩,⟨⟨(R Z916 u84 84),(R Z5760 u127 127),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u36 Z1837 36),(R Z6834 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2857,(R Z7727 u108 108),Z2857,Z2857⟩,Z5014⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5207 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z6082 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,(R Z7033 u108 108),Z2198,Z2198⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u76 Z526 76),(R Z5434 u96 96),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1388,Z6358,Z1388,Z1388⟩,⟨Z2461,Z7298,Z2461,Z2461⟩,Z3563⟩,⟨⟨(R u71 Z742 71),(R (R Z5586 u124 124) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u64 Z1626 64),(R Z6682 u104 104),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u36 Z2676 36),(R Z7535 u108 108),(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z3837⟩,⟨⟨Z972,(R Z5810 u127 127),Z972,Z972⟩,⟨(R Z1921 u69 69),(R Z6858 u104 104),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7759 u104 104) u108 108),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z5060 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24932 ok24932)
