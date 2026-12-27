import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s24167 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 927848736091652124) (lf 90117) (lf 90117)) (node (lf 30239724216359) (lf 9150422815860589019164) (lf 30239724216359) (lf 30239724216359)) (node (lf 5839151127) (lf 12818202660) (lf 5839151127) (lf 5839151127)) (node (lf 14020102025499227553852) (lf 120959433146436) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10268844169) (lf 864793393975787578) (lf 10268844169) (lf 10268844169)) (node (lf 131403384938639) (lf 8855419032465845207080) (lf 131403384938639) (lf 131403384938639)) (node (lf 876647) (lf 7231754255613330292744) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 10805715085) (lf 9297915697060171284496) (lf 10805715085) (lf 10805715085)) (node (lf 516155) (lf 864793388137316410) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 7748398199865981878284) (lf 1925227) (lf 1925227)) (lf 3178821)) (node (node (lf 85837127537679366701088780) (lf 7822239225953552613400) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 51132458688581) (lf 9150666042126304673878) (lf 51132458688581) (lf 51132458688581)) (node (lf 7718199347) (lf 765703198936973348) (lf 7718199347) (lf 7718199347)) (lf 3416479))) (node (node (node (lf 1597579) (lf 837761900606865448) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 1134992876326453276) (lf 1384489) (lf 1384489)) (node (lf 991317) (lf 891817740988891178) (lf 991317) (lf 991317)) (node (lf 14093889000144529899582) (lf 115454224334898) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 13624369291) (lf 981891934036115520) (lf 13624369291) (lf 13624369291)) (node (lf 11437512784544503578646) (lf 1116994970222805036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990851) (lf 1062924286098178056) (lf 1990851) (lf 1990851)) (lf 3391773)) (node (node (lf 10182981046450943836164) (lf 9298023783451228373008) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 581699) (lf 1135012667535753280) (lf 581699) (lf 581699)) (node (lf 68727060930637) (lf 7305793435686459179020) (lf 68727060930637) (lf 68727060930637)) (lf 3408207)) (node (node (lf 188431) (lf 927825091357147160) (lf 188431) (lf 188431)) (node (lf 1504245711217672206) (lf 891817738707189768) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16711983317) (lf 127550328635428) (lf 16711983317) (lf 16711983317)) (lf 819744752043212816))) (node (node (node (lf 13221601413) (lf 113262784528428) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532266470469812234) (lf 954855485616783400) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191345281055680184474) (lf 15839256684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658067577) (lf 7453376426261984362564) (lf 8658067577) (lf 8658067577))) (node (node (lf 702640716170477700) (lf 1135020368882270286) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1384601) (lf 963883575726948396) (lf 1384601) (lf 1384601)) (node (lf 7449944167) (lf 882780298319118344) (lf 7449944167) (lf 7449944167)) (lf 3162411)) (node (node (lf 7896026202252887867526) (lf 7895909108658213191704) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1026937276495052932) (lf 9298239982621621616704) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 294932) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 8191210140627507527822) (lf 8855401009271242670104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 63227623530515) (lf 105012756185100) (lf 63227623530515) (lf 63227623530515)) (node (lf 16577880247) (lf 127554489745446) (lf 16577880247) (lf 16577880247)) (lf 107212584615960))) (node (node (node (lf 13745036271623) (lf 927837191689322542) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124849165) (lf 954855485617045544) (lf 33538124849165) (lf 33538124849165)) (node (lf 8389369885) (lf 909835989198389318) (lf 8389369885) (lf 8389369885)) (lf 1157563659344281792)) (node (node (lf 9731956871) (lf 684626311150501904) (lf 9731956871) (lf 9731956871)) (node (lf 1126004372998013082) (lf 864786791067549742) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1908841) (lf 1062926485121302540) (lf 1908841) (lf 1908841)) (lf 3424567)) (node (node (lf 10537361547) (lf 837753097467297816) (lf 10537361547) (lf 10537361547)) (node (lf 15637979273) (lf 1135043453861691468) (lf 15637979273) (lf 15637979273)) (node (lf 1974385) (lf 15570108436) (lf 1974385) (lf 1974385)) (lf 3342701)) (node (node (lf 12953329809) (lf 864776894657429532) (lf 12953329809) (lf 12953329809)) (node (lf 6241820755) (lf 1564692) (lf 6241820755) (lf 6241820755)) (node (lf 8255135803) (lf 8707908131370195288106) (lf 8255135803) (lf 8255135803)) (lf 1080971123154092056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971123422527516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 7822284264148849655836) (lf 56628540203047) (lf 56628540203047)) (node (lf 135804116066455) (lf 108864469516324) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025498287898684) (lf 115462009143366) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1138699) (lf 963877535123947578) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 9298275998224501112872) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1892581) (lf 74769206771720) (lf 1892581) (lf 1892581)) (lf 3293453)) (node (node (lf 3422724115) (lf 79169937834000) (lf 3422724115) (lf 3422724115)) (node (lf 1564859) (lf 1116994970222952506) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 108861046964236) (lf 7181262891) (lf 7181262891)) (lf 3342661)) (node (node (lf 85837127663781805736230924) (lf 7896044216647034552344) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 51132458688525) (lf 9298276037806919712880) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990867) (lf 409636) (lf 1990867) (lf 1990867)) (lf 3359103))) (node (node (node (lf 872488965) (lf 1080971124227833896) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 9150539909450900865052) (lf 57727112224777) (lf 57727112224777)) (node (lf 1549304248285167640) (lf 1564722) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 2105567) (lf 909834881834975292) (lf 2105567) (lf 2105567))) (node (node (lf 15944059559947) (lf 1116999922857476160) (lf 15944059559947) (lf 15944059559947)) (node (lf 1107989974220062870) (lf 954868679756480556) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7315726437) (lf 765686707470549000) (lf 7315726437) (lf 7315726437)) (lf 3473695)) (node (node (lf 5838675991) (lf 7896134284241535614992) (lf 5838675991) (lf 5838675991)) (node (lf 1630403) (lf 9298086860234290741312) (lf 1630403) (lf 1630403)) (node (lf 110016824881924623630630988) (lf 8560172032700990390284) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162451)) (node (node (lf 1319063) (lf 1080947480969445400) (lf 1319063) (lf 1319063)) (node (lf 16040714443) (lf 945860934235734024) (lf 16040714443) (lf 16040714443)) (node (lf 2072805) (lf 1062957271447273508) (lf 2072805) (lf 2072805)) (lf 954870333050617872))) (node (node (node (lf 2617319431) (lf 119857706909740) (lf 2617319431) (lf 2617319431)) (node (lf 129205167022219) (lf 1116985074618040360) (lf 129205167022219) (lf 129205167022219)) (node (lf 1810525) (lf 111063492804658) (lf 1810525) (lf 1810525)) (node (lf 8658034801) (lf 8707854102468317904964) (lf 8658034801) (lf 8658034801))) (node (node (lf 85771370446980) (lf 1080980471888609364) (lf 85771370446980) (lf 85771370446980)) (node (lf 16711688345) (lf 1080980466318344236) (lf 16711688345) (lf 16711688345)) (node (lf 7986798631) (lf 1062924286098374664) (lf 7986798631) (lf 7986798631)) (lf 3326251)) (node (node (lf 1677893641) (lf 9297861658262689251352) (lf 1677893641) (lf 1677893641)) (node (lf 12027736550504384708614) (lf 963886874261880908) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584210991) (lf 115454224138260) (lf 7584210991) (lf 7584210991)) (lf 3473761)) (node (node (lf 270365) (lf 9150566928849641881624) (lf 270365) (lf 270365)) (node (lf 102158438020455122562727954) (lf 909832137485139980) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9150697582724241866934) (lf 7453367402570055188518) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 837759151089598488))) (node (node (node (lf 9739988966106397196292) (lf 1080959579020197934) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532857727317475340) (lf 1116985074618302504) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 139103053766813) (lf 1062972120894373958) (lf 139103053766813) (lf 139103053766813)) (lf 3219847)) (node (node (lf 11745222791) (lf 7895891089861657165840) (lf 11745222791) (lf 11745222791)) (node (lf 33539064438813) (lf 954858784151928878) (lf 33539064438813) (lf 33539064438813)) (node (lf 13282196222757368004648) (lf 891789696731217932) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3359035)) (node (node (lf 14698111123) (lf 954846689523761176) (lf 14698111123) (lf 14698111123)) (node (lf 50033081294923) (lf 9298113889528636407886) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723052) (lf 891820483057057812) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3482023)) (node (node (lf 352291) (lf 963856087935975452) (lf 352291) (lf 352291)) (node (lf 46734814781461) (lf 122608700391444) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 14764703794) (lf 16980598971) (lf 16980598971)) (lf 1135014318682636312)))) (node (node (node (node (lf 1335429) (lf 1135014318951071772) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 9150449837458353291292) (lf 96218610196615) (lf 96218610196615)) (node (lf 1108007568553853078) (lf 122609640030244) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050845) (lf 127556905664586) (lf 17249050845) (lf 17249050845))) (node (node (lf 5033517067) (lf 105558217064483) (lf 5033517067) (lf 5033517067)) (node (lf 63225878437907) (lf 927837185984806956) (lf 63225878437907) (lf 63225878437907)) (node (lf 1876131) (lf 945830694041583624) (lf 1876131) (lf 1876131)) (lf 3490065)) (node (node (lf 14161207443) (lf 1116971880478507024) (lf 14161207443) (lf 14161207443)) (node (lf 1441187619047702560) (lf 9150548933142830039098) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906726059) (lf 127552744914956) (lf 15906726059) (lf 15906726059)) (lf 3342663)) (node (node (lf 990879889489084556) (lf 864774696439644184) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 59928551661581) (lf 105012487553032) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712098005) (lf 13556596772) (lf 16712098005) (lf 16712098005)) (lf 10939293740))) (node (node (node (lf 1409392645) (lf 95668450738220) (lf 1409392645) (lf 1409392645)) (node (lf 15637749897) (lf 9298140883638609985564) (lf 15637749897) (lf 15637749897)) (node (lf 12765696388745191374874) (lf 14966882372) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056415) (lf 909835981346619452) (lf 2056415) (lf 2056415))) (node (node (lf 42333143965709) (lf 116561319460940) (lf 42333143965709) (lf 42333143965709)) (node (lf 2039991) (lf 1135012667535654956) (lf 2039991) (lf 2039991)) (node (lf 7315693605) (lf 9127297032) (lf 7315693605) (lf 7315693605)) (lf 3195173)) (node (node (lf 10268893319) (lf 9150548910053085855760) (lf 10268893319) (lf 10268893319)) (node (lf 55531042086981) (lf 9298113881832055013440) (lf 55531042086981) (lf 55531042086981)) (node (lf 139104396091627) (lf 8707754992490189996044) (lf 139104396091627) (lf 139104396091627)) (lf 3342675)) (node (node (lf 1269911) (lf 7896134288639582126104) (lf 1269911) (lf 1269911)) (node (lf 1974479) (lf 1044940126038065160) (lf 1974479) (lf 1974479)) (node (lf 2023543) (lf 1062970465587003428) (lf 2023543) (lf 2023543)) (lf 1134996725959720976))) (node (node (node (lf 11208302727) (lf 136352529055788) (lf 11208302727) (lf 11208302727)) (node (lf 1053944578863022218) (lf 9150422822457658785832) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6241869853) (lf 122608700391484) (lf 6241869853) (lf 6241869853)) (node (lf 8657969217) (lf 8707809069770579001418) (lf 8657969217) (lf 8657969217))) (node (node (lf 1140973575) (lf 1080981571400237142) (lf 1140973575) (lf 1140973575)) (node (lf 67624059232307) (lf 1117010363385823276) (lf 67624059232307) (lf 67624059232307)) (node (lf 15638257863) (lf 8707745983091911983112) (lf 15638257863) (lf 15638257863)) (lf 3359023)) (node (node (lf 87971199107208) (lf 756688305382555672) (lf 87971199107208) (lf 87971199107208)) (node (lf 8486466157489704943750) (lf 1135023662652096588) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 1062942977795899412) (lf 16175194319) (lf 16175194319)) (lf 3162467)) (node (node (lf 4362346513) (lf 9298275989428408090648) (lf 4362346513) (lf 4362346513)) (node (lf 120410819158163) (lf 1004423672578670604) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130793) (lf 108863060230186) (lf 16712130793) (lf 16712130793)) (lf 89620398833688))) (node (node (node (lf 9731907719) (lf 837769597188259894) (lf 9731907719) (lf 9731907719)) (node (lf 25841409253391) (lf 7896161319033439420456) (lf 25841409253391) (lf 25841409253391)) (node (lf 138553297944732) (lf 1004423677276291154) (lf 138553297944732) (lf 138553297944732)) (lf 3293443)) (node (node (lf 10035172900632860393480) (lf 7084252365015470014480) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311917) (lf 8043735274921919152174) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257833) (lf 1044912086343516172) (lf 15638257833) (lf 15638257833)) (lf 3350935)) (node (node (lf 8043618171440365453450) (lf 1116976278525018136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 129207314800843) (lf 8855401042256591503444) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 1044942872669356052) (lf 16175194345) (lf 16175194345)) (lf 3252619)) (node (node (lf 24741763391493) (lf 1134992876326191132) (lf 24741763391493) (lf 24741763391493)) (node (lf 51132995510293) (lf 115461539381268) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 13288128572) (lf 16846250171) (lf 16846250171)) (lf 783715955829489692)))) (node (node (node (node (lf 1335431) (lf 107213658357800) (lf 1335431) (lf 1335431)) (node (lf 8486322024707362447522) (lf 963856087936237596) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 5839167513) (lf 1004410480183771174) (lf 5839167513) (lf 5839167513)) (node (lf 1056879) (lf 129756465823826) (lf 1056879) (lf 1056879))) (node (node (lf 13624254603) (lf 927848738507571264) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1116992771199516716) (lf 1499191) (lf 1499191)) (node (lf 1892515) (lf 9127100424) (lf 1892515) (lf 1892515)) (lf 3293461)) (node (node (lf 10182728842672787832836) (lf 9297996761853464100880) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1441222253865320480) (lf 963875879145537600) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15772246187) (lf 909804095509331980) (lf 15772246187) (lf 15772246187)) (lf 3375437)) (node (node (lf 120957017759884) (lf 8043645190834743672856) (lf 120957017759884) (lf 120957017759884)) (node (lf 12249124504285601103884) (lf 12818907144) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1990869) (lf 15838576676) (lf 1990869) (lf 1990869)) (lf 734172510832263184))) (node (node (node (lf 4630683653) (lf 107215269134380) (lf 4630683653) (lf 4630683653)) (node (lf 32438613270539) (lf 837761893560320040) (lf 32438613270539) (lf 32438613270539)) (node (lf 121510733373595) (lf 14765514844) (lf 121510733373595) (lf 121510733373595)) (node (lf 1958111) (lf 990907372917112892) (lf 1958111) (lf 1958111))) (node (node (lf 81000834017446539126980612) (lf 138551552344140) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16711606425) (lf 119852807847980) (lf 16711606425) (lf 16711606425)) (node (lf 1941733) (lf 115457848393736) (lf 1941733) (lf 1941733)) (lf 3326245)) (node (node (lf 14429642899) (lf 6862891440528599253016) (lf 14429642899) (lf 14429642899)) (node (lf 97926681115943859833552900) (lf 9298122889031309770816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957302051044) (lf 8707809035685718540300) (lf 131957302051044) (lf 131957302051044)) (lf 3391835)) (node (node (lf 1237135) (lf 8855392002071987912728) (lf 1237135) (lf 1237135)) (node (lf 16107815056) (lf 860280996711710732) (lf 16107815056) (lf 16107815056)) (node (lf 16712130803) (lf 11140562982) (lf 16712130803) (lf 16712130803)) (lf 878287699444989976))) (node (node (node (lf 13355901063) (lf 837765199141748782) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 8855301938875533361192) (lf 59926403964965) (lf 59926403964965)) (node (lf 8389369941) (lf 1004411581708681284) (lf 8389369941) (lf 8389369941)) (lf 17249050817)) (node (node (lf 5301723147) (lf 1117012567442522202) (lf 5301723147) (lf 5301723147)) (node (lf 94905178124558541550600218) (lf 1135026961187029036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 9395404812) (lf 16577781959) (lf 16577781959)) (lf 3162419)) (node (node (lf 3959644179) (lf 9150341748868272947224) (lf 3959644179) (lf 3959644179)) (node (lf 1908935) (lf 1117012562409111628) (lf 1908935) (lf 1908935)) (node (lf 16040911055) (lf 13288128532) (lf 16040911055) (lf 16040911055)) (lf 3211625)) (node (node (lf 10805813393) (lf 7822176177757792567324) (lf 10805813393) (lf 10805813393)) (node (lf 8929188018558074372242) (lf 12818087956) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2056315) (lf 129753781469226) (lf 2056315) (lf 2056315)) (lf 963859940656201752))) (node (node (node (lf 9731907717) (lf 1080971125167358006) (lf 9731907717) (lf 9731907717)) (node (lf 11142328850567594852366) (lf 8043744278822639026216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1827023) (lf 630578717038575624) (lf 1827023) (lf 1827023)) (lf 3482023)) (node (node (lf 1224996691971784712) (lf 756683905188560912) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11658900736126696767532) (lf 9150548926545760272430) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16712081641) (lf 7231871351402665394188) (lf 16712081641) (lf 16712081641)) (lf 3473729)) (node (node (lf 33537050976269) (lf 7822203197156533583896) (lf 33537050976269) (lf 33537050976269)) (node (lf 981897982089117834) (lf 9298239993616737894484) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011731837160) (lf 990907372917112852) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 819740899189112860) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832804037) (lf 122606686879780) (lf 14832804037) (lf 14832804037)) (node (lf 68727732019261) (lf 15570108476) (lf 68727732019261) (lf 68727732019261)) (lf 864780749122306076))))) (node (node (node (node (node (lf 155653) (lf 954870333855924252) (lf 155653) (lf 155653)) (node (lf 30239321546759) (lf 9297996768450533867548) (lf 30239321546759) (lf 30239321546759)) (node (lf 7986667591) (lf 14965686308) (lf 7986667591) (lf 7986667591)) (node (lf 14020102025499227422780) (lf 127556503011396) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 11342585993) (lf 878307492936286266) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 9298140890235679752232) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 942183) (lf 7453115184498247565320) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 10805715081) (lf 783705503087034384) (lf 10805715081) (lf 10805715081)) (node (lf 516151) (lf 7822284280641524072506) (lf 516151) (lf 516151)) (node (lf 7315742795) (lf 8117333081340843999244) (lf 7315742795) (lf 7315742795)) (lf 3195205)) (node (node (lf 85837127663781805736280084) (lf 7084387477402337886232) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 59928551710789) (lf 9298239994716249522262) (lf 59928551710789) (lf 59928551710789)) (node (lf 13651140118578511626290) (lf 11140382756) (lf 13651140118578511626290) (lf 13651140118578511626290)) (lf 3473789))) (node (node (node (lf 1597587) (lf 864783498371137576) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 7896161312436369653788) (lf 22542605918217) (lf 22542605918217)) (node (lf 696345) (lf 909832139498405930) (lf 696345) (lf 696345)) (node (lf 2105595) (lf 120952453562418) (lf 2105595) (lf 2105595))) (node (node (lf 13624500363) (lf 1080969474624847936) (lf 13624500363) (lf 13624500363)) (node (lf 11437512784544503480342) (lf 1135009369000722476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1990819) (lf 6272640657369000624136) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 10182981046451145187332) (lf 954842291477512208) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 614467) (lf 7822347334334842257472) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 7453367388276404027404) (lf 68727060930605) (lf 68727060930605)) (lf 3457359)) (node (node (lf 516111) (lf 954846689524023320) (lf 516111) (lf 516111)) (node (lf 1504262753983479822) (lf 1004411577682149384) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 2040037) (lf 909834881834975268) (lf 2040037) (lf 2040037)) (lf 837759150552727568))) (node (node (node (lf 107761535877253) (lf 116561319460908) (lf 107761535877253) (lf 107761535877253)) (node (lf 90068884532267569981440010) (lf 963862685005742120) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9224371956933029675162) (lf 15839518828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658067569) (lf 8707755023276515573828) (lf 8658067569) (lf 8658067569))) (node (node (lf 702640716170477700) (lf 963886881576763476) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2039977) (lf 1080977167783411756) (lf 2039977) (lf 2039977)) (node (lf 7986815079) (lf 990866690986622984) (lf 7986815079) (lf 7986815079)) (lf 3244331)) (node (node (lf 1253401) (lf 8043483061248158040088) (lf 1253401) (lf 1253401)) (node (lf 1630279) (lf 9298276011418640646208) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 107756703219732) (lf 7584211051) (lf 7584211051)) (lf 3375457)) (node (node (lf 2214830105) (lf 9150548914451132366872) (lf 2214830105) (lf 2214830105)) (node (lf 63228026183699) (lf 882810539720867852) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577781975) (lf 129753513033766) (lf 16577781975) (lf 16577781975)) (lf 783715955561054232))) (node (node (node (lf 22541129293831) (lf 954870335063883822) (lf 22541129293831) (lf 22541129293831)) (node (lf 59927477723173) (lf 963862685006004264) (lf 59927477723173) (lf 59927477723173)) (node (lf 68725718491165) (lf 945864786217418822) (lf 68725718491165) (lf 68725718491165)) (lf 3162371)) (node (node (lf 11745239183) (lf 7084234350616960499728) (lf 11745239183) (lf 11745239183)) (node (lf 35738222026797) (lf 7822284274044454305838) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642281) (lf 747674506507878412) (lf 66528037642281) (lf 66528037642281)) (lf 3473719)) (node (node (lf 12550643867) (lf 864774695634173976) (lf 12550643867) (lf 12550643867)) (node (lf 1908873) (lf 7896161339924160348238) (lf 1908873) (lf 1908873)) (node (lf 13577380161132323242088) (lf 15838576660) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3285391)) (node (node (lf 1335331) (lf 85767007600668) (lf 1335331) (lf 1335331)) (node (lf 5704933445) (lf 1826836) (lf 5704933445) (lf 5704933445)) (node (lf 16980599027) (lf 491570) (lf 16980599027) (lf 16980599027)) (lf 1116982327987077144)))) (node (node (node (node (lf 1106053) (lf 1116982328255512604) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 7896071240443822080028) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1108007568553951430) (lf 122608834625572) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599021) (lf 127556637229126) (lf 16980599021) (lf 16980599021))) (node (node (lf 2885787659) (lf 981886984287633466) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 837765192095219756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1925349) (lf 9126969352) (lf 1925349) (lf 1925349)) (lf 3326221)) (node (node (lf 5570207763) (lf 927820693310373904) (lf 5570207763) (lf 5570207763)) (node (lf 1564855) (lf 1135009369000869946) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 111060070252556) (lf 16040960235) (lf 16040960235)) (lf 3162439)) (node (node (lf 121506572230797) (lf 8855274908481676066840) (lf 121506572230797) (lf 121506572230797)) (node (lf 59928551710733) (lf 860264503768612872) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577880275) (lf 491556) (lf 16577880275) (lf 16577880275)) (lf 3383707))) (node (node (node (lf 1409359877) (lf 1116985077504344104) (lf 1409359877) (lf 1409359877)) (node (lf 1333122667058085896) (lf 9298113862040845713436) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1794139) (lf 1564732) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 945863679390810172) (lf 2105535) (lf 2105535))) (node (node (lf 42332338626571) (lf 1135012670153392192) (lf 42332338626571) (lf 42332338626571)) (node (lf 1581239) (lf 963875879145439276) (lf 1581239) (lf 1581239)) (node (lf 7047258181) (lf 7231889363602151653384) (lf 7047258181) (lf 7047258181)) (lf 3490079)) (node (node (lf 3691175955) (lf 7896161305839299887120) (lf 3691175955) (lf 3691175955)) (node (lf 1663171) (lf 7896161332227578953792) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630956) (lf 8707745985290935238668) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3195219)) (node (node (lf 1319055) (lf 1116976278525280280) (lf 1319055) (lf 1319055)) (node (lf 13893197967) (lf 1004418174752014344) (lf 13893197967) (lf 13893197967)) (node (lf 2072789) (lf 990902974870536228) (lf 2072789) (lf 2072789)) (lf 963877532305375248))) (node (node (node (lf 4764803079) (lf 131952334995500) (lf 4764803079) (lf 4764803079)) (node (lf 837765199679471754) (lf 1134999473395957800) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6241869909) (lf 115461539381298) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 8707908145663846449220) (lf 1056889) (lf 1056889))) (node (node (lf 85771571798148) (lf 1117009268907638868) (lf 85771571798148) (lf 85771571798148)) (node (lf 16711491737) (lf 1117009263874179116) (lf 16711491737) (lf 16711491737)) (node (lf 6912794663) (lf 7453367386077380771848) (lf 6912794663) (lf 6912794663)) (lf 3375405)) (node (node (lf 10330320810210796666888) (lf 756688303235072024) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 14430101703) (lf 981901273039798348) (lf 14430101703) (lf 14430101703)) (node (lf 7449731119) (lf 129749620129812) (lf 7449731119) (lf 7449731119)) (lf 3490145)) (node (node (lf 2214797329) (lf 9298140881439586730008) (lf 2214797329) (lf 2214797329)) (node (lf 120410953392339) (lf 945860934504169484) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 8707745999584586399782) (lf 2039929) (lf 2039929)) (lf 864780748853870616))) (node (node (node (lf 9740061023700435124228) (lf 1116988376039227438) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865973856059404) (lf 1134999473396219944) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 139103053717661) (lf 1004423676739420234) (lf 139103053717661) (lf 139103053717661)) (lf 3227907)) (node (node (lf 13892706439) (lf 9150269686876188377104) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860077) (lf 7822347324439237607470) (lf 68723570860077) (lf 68723570860077)) (node (lf 136905372803303) (lf 909804095509135372) (lf 136905372803303) (lf 136905372803303)) (lf 3522875)) (node (node (lf 12550627467) (lf 963853888912719896) (lf 12550627467) (lf 12550627467)) (node (lf 43435877294091) (lf 9150548944137946316878) (lf 43435877294091) (lf 43435877294091)) (node (lf 1657395039200723048) (lf 909834881834975252) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3506545)) (node (node (lf 417827) (lf 981870486713892892) (lf 417827) (lf 417827)) (node (lf 6241820741) (lf 108864469516308) (lf 6241820741) (lf 6241820741)) (node (lf 16846315739) (lf 15570108466) (lf 16846315739) (lf 16846315739)) (lf 756694358065217564)))) (node (node (node (node (lf 1597573) (lf 92361929850915) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 9298023790048298139676) (lf 127005338443943) (lf 127005338443943)) (node (lf 9076798001593970114710) (lf 127556167467044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980484317) (lf 129755928952906) (lf 16980484317) (lf 16980484317))) (node (node (lf 9597722763) (lf 105564055633984) (lf 9597722763) (lf 9597722763)) (node (lf 11289668611578869858322) (lf 954858784151683116) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1925351) (lf 990866690986377224) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 14161240211) (lf 1134986279256424464) (lf 14161240211) (lf 14161240211)) (node (lf 1441222253865320508) (lf 9298276008120105762874) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819)) (lf 3162443)) (node (node (lf 120957017759898) (lf 7600923333064909127704) (lf 120957017759898) (lf 120957017759898)) (node (lf 59929625468941) (lf 122604673597448) (lf 59929625468941) (lf 59929625468941)) (node (lf 2040051) (lf 14093533220) (lf 2040051) (lf 2040051)) (lf 95668450910254))) (node (node (node (lf 2483134469) (lf 100066497314860) (lf 2483134469) (lf 2483134469)) (node (lf 127554691580040) (lf 9298239962830412316700) (lf 127554691580040) (lf 127554691580040)) (node (lf 12765696388745191309338) (lf 14966898758) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056383) (lf 945866977925742652) (lf 2056383) (lf 2056383))) (node (node (lf 42334217707533) (lf 117660831105100) (lf 42334217707533) (lf 42334217707533)) (node (lf 12953510057) (lf 113254932774956) (lf 12953510057) (lf 12953510057)) (node (lf 6778560549) (lf 107761266884616) (lf 6778560549) (lf 6778560549)) (lf 3227941)) (node (node (lf 12282175639) (lf 6198808653873847435288) (lf 12282175639) (lf 12282175639)) (node (lf 11953868503918561476612) (lf 8043744292016778559552) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 139104396091621) (lf 7748542315054057996300) (lf 139104396091621) (lf 139104396091621)) (lf 3424599)) (node (node (lf 1269903) (lf 9150512885654113337368) (lf 1269903) (lf 1269903)) (node (lf 1695889) (lf 105012755857420) (lf 1695889) (lf 1695889)) (node (lf 8121147479) (lf 1062977062656868388) (lf 8121147479) (lf 8121147479)) (lf 702645107102547992))) (node (node (node (lf 11208351879) (lf 138549404860460) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 864783492532666408) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133398229021) (lf 122608834625596) (lf 51133398229021) (lf 51133398229021)) (node (lf 1056833) (lf 8707854105766852788298) (lf 1056833) (lf 1056833))) (node (node (lf 3154255887) (lf 1117010366271782998) (lf 3154255887) (lf 3154255887)) (node (lf 32439015923739) (lf 1135024762163740716) (lf 32439015923739) (lf 32439015923739)) (node (lf 15638257831) (lf 8560199052099731406856) (lf 15638257831) (lf 15638257831)) (lf 3457327)) (node (node (lf 1269787) (lf 7822176175558769311768) (lf 1269787) (lf 1269787)) (node (lf 1630405) (lf 981902372551442508) (lf 1630405) (lf 1630405)) (node (lf 16175194287) (lf 409620) (lf 16175194287) (lf 16175194287)) (lf 3309923)) (node (node (lf 270353) (lf 756690502258327580) (lf 270353) (lf 270353)) (node (lf 133605361377491) (lf 1044940126306500620) (lf 133605361377491) (lf 133605361377491)) (node (lf 2105593) (lf 115460130095146) (lf 2105593) (lf 2105593)) (lf 107212584878104))) (node (node (node (lf 92919001325703) (lf 864791194952532022) (lf 92919001325703) (lf 92919001325703)) (node (lf 61026049810471) (lf 8855392010868080934952) (lf 61026049810471) (lf 61026049810471)) (node (lf 138553297895580) (lf 1044950575089516626) (lf 138553297895580) (lf 138553297895580)) (lf 3318163)) (node (node (lf 10035172900632860393480) (lf 702640711807500304) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311901) (lf 8855392014166615818286) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175145189) (lf 1062926485121433612) (lf 16175145189) (lf 16175145189)) (lf 3375425)) (node (node (lf 1286173) (lf 1134990677302935576) (lf 1286173) (lf 1286173)) (node (lf 120410416439435) (lf 9150548947436481200212) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177961) (lf 1062957271447273492) (lf 16175177961) (lf 16175177961)) (lf 3424633)) (node (node (lf 55528357437477) (lf 783712102170083356) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510330785989) (lf 122609640030228) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846119099) (lf 13556596796) (lf 16846119099) (lf 16846119099)) (lf 819744752848519196)))) (node (node (node (node (lf 1597575) (lf 783718705078321192) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 981870486714155036) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 991319) (lf 1004411579695415334) (lf 991319) (lf 991319)) (node (lf 1007735) (lf 127558113624156) (lf 1007735) (lf 1007735))) (node (node (lf 11476787339) (lf 954870336271843392) (lf 11476787339) (lf 11476787339)) (node (lf 30239992635415) (lf 864793387331960876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1990891) (lf 74770817515528) (lf 1990891) (lf 1990891)) (lf 3326229)) (node (node (lf 83418980732527781374738436) (lf 864770298393133072) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 140750441922720) (lf 981890277923455040) (lf 140750441922720) (lf 140750441922720)) (node (lf 1941613) (lf 945832893065166860) (lf 1941613) (lf 1941613)) (lf 3391821)) (node (node (lf 270363) (lf 8855301930079440338968) (lf 270363) (lf 270363)) (node (lf 1695823) (lf 14966390792) (lf 1695823) (lf 1695823)) (node (lf 16980582629) (lf 107756703416356) (lf 16980582629) (lf 16980582629)) (lf 756694357259911184))) (node (node (node (lf 4630814725) (lf 10939367468) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 864783491727196200) (lf 58827831877675) (lf 58827831877675)) (node (lf 138003407855819) (lf 14967079004) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 1062964968028782652) (lf 1958079) (lf 1958079))) (node (node (lf 81000834017453136196747268) (lf 954876383787122766) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1581225) (lf 131948912148524) (lf 1581225) (lf 1581225)) (node (lf 15906676933) (lf 120955406614536) (lf 15906676933) (lf 15906676933)) (lf 3162407)) (node (node (lf 12282159239) (lf 7084252369413516525592) (lf 12282159239) (lf 12282159239)) (node (lf 15369674949) (lf 9150566950839874437184) (lf 15369674949) (lf 15369674949)) (node (lf 138554573168874) (lf 8707854071681992327180) (lf 138554573168874) (lf 138554573168874)) (lf 3473755)) (node (node (lf 1564823) (lf 9150539907251877609496) (lf 1564823) (lf 1564823)) (node (lf 1728595) (lf 12818939916) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 107763280150566) (lf 16712130791) (lf 16712130791)) (lf 756694357796782104))) (node (node (node (lf 13356032135) (lf 864786796906020910) (lf 13356032135) (lf 13356032135)) (node (lf 33538124898317) (lf 9150449844055423057960) (lf 33538124898317) (lf 33538124898317)) (node (lf 6241820701) (lf 1004413780731969604) (lf 6241820701) (lf 6241820701)) (lf 17249018097)) (node (node (lf 5301723143) (lf 1135026963804553306) (lf 5301723143) (lf 5301723143)) (node (lf 104466155389082) (lf 1117024657037197356) (lf 104466155389082) (lf 104466155389082)) (node (lf 16577781927) (lf 882782497342128140) (lf 16577781927) (lf 16577781927)) (lf 3227955)) (node (node (lf 6107389979) (lf 9297915701458217795608) (lf 6107389979) (lf 6107389979)) (node (lf 1630345) (lf 1135026961187029068) (lf 1630345) (lf 1630345)) (node (lf 16040911023) (lf 13556596756) (lf 16040911023) (lf 16040911023)) (lf 3309929)) (node (node (lf 12953329821) (lf 7895963154052764991516) (lf 12953329821) (lf 12953329821)) (node (lf 8929206032956583854226) (lf 14965571604) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389615707) (lf 990885382684377130) (lf 8389615707) (lf 8389615707)) (lf 963877532842246168))) (node (node (node (lf 92919001325701) (lf 1116999922186387510) (lf 92919001325701) (lf 92919001325701)) (node (lf 11142328850567594819598) (lf 8855401018067335692328) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 193522637176864) (lf 6272523563778688778248) (lf 193522637176864) (lf 193522637176864)) (lf 3383707)) (node (node (lf 1224996691971768328) (lf 756683907336044560) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 11658900734477227884572) (lf 9298276001523035996206) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16175145129) (lf 8707610877302113878028) (lf 16175145129) (lf 16175145129)) (lf 3506497)) (node (node (lf 51129237020685) (lf 9150368770466037219352) (lf 51129237020685) (lf 51129237020685)) (node (lf 1053955576127045770) (lf 9298276022413756923988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990771) (lf 1062964968028782612) (lf 1990771) (lf 1990771)) (lf 3219847)) (node (node (lf 10773348921001831055364) (lf 7084387479601361141788) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 120960574963908) (lf 105014769303588) (lf 120960574963908) (lf 120960574963908)) (node (lf 70926889492541) (lf 15838576700) (lf 70926889492541) (lf 70926889492541)) (lf 878307490923020316))))) (node (node (node (node (node (lf 155655) (lf 963877533110681628) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 864776895462899740) (lf 56628540153895) (lf 56628540153895)) (node (lf 12618104419007622332438) (lf 12818284580) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 114852675792889672121417788) (lf 129755526299716) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 11342651529) (lf 102265520750650) (lf 11342651529) (lf 11342651529)) (node (lf 1071961176664260774) (lf 9150666016837537234984) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 942115) (lf 8559919828922833928200) (lf 942115) (lf 942115)) (lf 3326217)) (node (node (lf 720655664502898824) (lf 837748699420786704) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516143) (lf 9150449853951027707962) (lf 516143) (lf 516143)) (node (lf 7315742763) (lf 9395732492) (lf 7315742763) (lf 7315742763)) (lf 3227973)) (node (node (lf 85837127663781805736280076) (lf 837753098675372056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 42336231399437) (lf 9298276023513268551766) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023667) (lf 11408850980) (lf 2023667) (lf 2023667)) (lf 3506557))) (node (node (node (lf 7158066364012550996100) (lf 963877533915988008) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 8043735265026314502172) (lf 57727112241189) (lf 57727112241189)) (node (lf 8120868889) (lf 945860936517435434) (lf 8120868889) (lf 8120868889)) (node (lf 2105591) (lf 945863679390810162) (lf 2105591) (lf 2105591))) (node (node (lf 7453250302387237781643) (lf 1080971125838446656) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282290327) (lf 105558217064492) (lf 12282290327) (lf 12282290327)) (node (lf 1597603) (lf 91268592222216) (lf 1597603) (lf 1597603)) (lf 3522845)) (node (node (lf 1237015) (lf 963849490866470928) (lf 1237015) (lf 1237015)) (node (lf 680003) (lf 7896134310629814681664) (lf 680003) (lf 680003)) (node (lf 62129722466349) (lf 7748515293456293724172) (lf 62129722466349) (lf 62129722466349)) (lf 3490127)) (node (node (lf 10551816850932691550222) (lf 963853888912982040) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1504262753983447054) (lf 909832137216704520) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 2040021) (lf 990899676335603748) (lf 2040021) (lf 2040021)) (lf 864780748316999696))) (node (node (node (lf 1006706695) (lf 117658683621420) (lf 1006706695) (lf 1006706695)) (node (lf 102816082649227) (lf 981877083783659560) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029609626) (lf 108864469516338) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056893) (lf 7748542345840383574084) (lf 1056893) (lf 1056893))) (node (node (lf 79174300680324) (lf 981901280086278228) (lf 79174300680324) (lf 79174300680324)) (node (lf 2039961) (lf 1117005965339246636) (lf 2039961) (lf 2039961)) (node (lf 7047274567) (lf 1062924286098292744) (lf 7047274567) (lf 7047274567)) (lf 3260715)) (node (node (lf 1677910025) (lf 8855139800492854706200) (lf 1677910025) (lf 1677910025)) (node (lf 12027736550504854511682) (lf 954876376337989708) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7584211047) (lf 108856349065236) (lf 7584211047) (lf 7584211047)) (lf 3408225)) (node (node (lf 2214830097) (lf 9298122867041077215256) (lf 2214830097) (lf 2214830097)) (node (lf 102157552558725185994768402) (lf 891817738975625228) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 990883183661121574) (lf 16577781943) (lf 16577781943)) (lf 878297595049787416))) (node (node (node (lf 22541666230281) (lf 963877534318641198) (lf 22541666230281) (lf 22541666230281)) (node (lf 59926403915789) (lf 981877083783921704) (lf 59926403915789) (lf 59926403915789)) (node (lf 139103053766869) (lf 1004418178912763974) (lf 139103053766869) (lf 139103053766869)) (lf 3187075)) (node (node (lf 11745222795) (lf 684626313297985552) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026781) (lf 9150449847353957941294) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860044900) (lf 9395535884) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3506487)) (node (node (lf 14698127515) (lf 83567984345112) (lf 14698127515) (lf 14698127515)) (node (lf 127556637982856) (lf 8855392031758801862734) (lf 127556637982856) (lf 127556637982856)) (node (lf 13577380161132323242088) (lf 107756703334420) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375473)) (node (node (lf 303139) (lf 927827290380140572) (lf 303139) (lf 303139)) (node (lf 5704933397) (lf 12818202644) (lf 5704933397) (lf 5704933397)) (node (lf 16980599019) (lf 13153894450) (lf 16980599019) (lf 16980599019)) (lf 1116999920173121560)))) (node (node (node (node (lf 1138821) (lf 1116999920441557020) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 8043645193033766928412) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 999917328870719638) (lf 111063492804644) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599005) (lf 129755660517446) (lf 16980599005) (lf 16980599005))) (node (node (lf 5033271307) (lf 1080966176089964602) (lf 5033271307) (lf 5033271307)) (node (lf 32439284424723) (lf 864786790262095916) (lf 32439284424723) (lf 32439284424723)) (node (lf 1990885) (lf 882780298318872584) (lf 1990885) (lf 1990885)) (lf 3375377)) (node (node (lf 3422773267) (lf 954842291477250064) (lf 3422773267) (lf 3422773267)) (node (lf 1564847) (lf 8855392020763685584954) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 115458116829196) (lf 16846266603) (lf 16846266603)) (lf 3211591)) (node (node (lf 121506840682637) (lf 9150422813661565763608) (lf 121506840682637) (lf 121506840682637)) (node (lf 59929625468997) (lf 105012487421960) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846315731) (lf 13153894436) (lf 16846315731) (lf 16846315731)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 1116999921246863400) (lf 2483101701) (lf 2483101701)) (node (lf 11342766217) (lf 8043744272225569259548) (lf 11342766217) (lf 11342766217)) (node (lf 51133398278219) (lf 13153894463) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 990899676335603772) (lf 2056439) (lf 2056439))) (node (node (lf 15944059559941) (lf 1135014321366990912) (lf 15944059559941) (lf 15944059559941)) (node (lf 1499305) (lf 1080969471201902636) (lf 1499305) (lf 1499305)) (node (lf 7047258149) (lf 8707628889501600137224) (lf 7047258149) (lf 7047258149)) (lf 3522847)) (node (node (lf 5838921751) (lf 8855391997673941401616) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 8855392024062220468288) (lf 1728707) (lf 1728707)) (node (lf 110016382146554406048989228) (lf 7453376395475658784780) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3277139)) (node (node (lf 1564833) (lf 1134990677303197720) (lf 1564833) (lf 1564833)) (node (lf 16040714439) (lf 990896930509520904) (lf 16040714439) (lf 16040714439)) (node (lf 1876181) (lf 1062960569982205988) (lf 1876181) (lf 1876181)) (lf 1116982327450206224))) (node (node (node (lf 4764852231) (lf 131954482479148) (lf 4764852231) (lf 4764852231)) (node (lf 1053944579064422562) (lf 7084387486198430908456) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6241869901) (lf 122609640030258) (lf 6241869901) (lf 6241869901)) (node (lf 8658034753) (lf 8707773038774536716358) (lf 8658034753) (lf 8658034753))) (node (node (lf 1171471) (lf 1135023667417153620) (lf 1171471) (lf 1171471)) (node (lf 1116998272919339160) (lf 1135023662652096556) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 16040927463) (lf 7748515291257270468616) (lf 16040927463) (lf 16040927463)) (lf 3391789)) (node (node (lf 10268893321) (lf 6862945483724127797272) (lf 10268893321) (lf 10268893321)) (node (lf 15503909063) (lf 1080980466318344268) (lf 15503909063) (lf 15503909063)) (node (lf 16175194347) (lf 11140382740) (lf 16175194347) (lf 16175194347)) (lf 3514795)) (node (node (lf 4362346521) (lf 9150666008041444212760) (lf 4362346521) (lf 4362346521)) (node (lf 133605092925651) (lf 1004418175020449804) (lf 133605092925651) (lf 133605092925651)) (node (lf 1693423836756623464) (lf 11408998442) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 878307490654584856))) (node (node (node (lf 9740061028098481635332) (lf 1116999921649516590) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11068532865973856010252) (lf 7822347321140702724136) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 138553297944788) (lf 1062972121162809418) (lf 138553297944788) (lf 138553297944788)) (lf 3260675)) (node (node (lf 13892968591) (lf 6198808649475800924176) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860061) (lf 9150512897748741242926) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175145191) (lf 945832893064970252) (lf 16175145191) (lf 16175145191)) (lf 3178813)) (node (node (lf 14698111115) (lf 981868287690637336) (lf 14698111115) (lf 14698111115)) (node (lf 99740291233316286277107722) (lf 9298276019115222040654) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 945863679390810132) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3539313)) (node (node (lf 1368227) (lf 1080949679992438812) (lf 1368227) (lf 1368227)) (node (lf 6241820693) (lf 122608834625556) (lf 6241820693) (lf 6241820693)) (node (lf 16846315707) (lf 15838576690) (lf 16846315707) (lf 16846315707)) (lf 878294296783290396)))) (node (node (node (node (lf 1138823) (lf 92369915838504) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 927827290380402716) (lf 100617059360903) (lf 100617059360903)) (node (lf 712789) (lf 12819152934) (lf 712789) (lf 712789)) (node (lf 1153060609606910172) (lf 120960372670546) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10403029131) (lf 105558217089088) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 1116988373152940076) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1990887) (lf 747672307484622856) (lf 1990887) (lf 1990887)) (lf 3178773)) (node (node (lf 115459056910483) (lf 7822203192758487072784) (lf 115459056910483) (lf 115459056910483)) (node (lf 11806492703664705601568) (lf 927847081589702720) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943787) (lf 882782497342455820) (lf 16040943787) (lf 16040943787)) (lf 3293515)) (node (node (lf 990879889489084556) (lf 7822284261949826400280) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12249052438445024641036) (lf 1004393985495842824) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16980533461) (lf 14764703780) (lf 16980533461) (lf 16980533461)) (lf 734170311808974864))) (node (node (node (lf 4630618117) (lf 102265520603180) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 9298275991627431346204) (lf 1400875) (lf 1400875)) (node (lf 121510733439179) (lf 14966931530) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023663) (lf 990902974870536252) (lf 2023663) (lf 2023663))) (node (node (lf 42334217805837) (lf 136352529055820) (lf 42334217805837) (lf 42334217805837)) (node (lf 12953510041) (lf 116553870311468) (lf 12953510041) (lf 12953510041)) (node (lf 15906709733) (lf 108860778528776) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 14429659287) (lf 702645107706527768) (lf 14429659287) (lf 14429659287)) (node (lf 11953940561512599404548) (lf 8855401031261475225664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1135039063399416036) (lf 8117477196528920117260) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3178841)) (node (node (lf 1564827) (lf 7896161310237346398232) (lf 1564827) (lf 1564827)) (node (lf 16174932113) (lf 105012755988492) (lf 16174932113) (lf 16174932113)) (node (lf 8121147447) (lf 93469628776486) (lf 8121147447) (lf 8121147447)) (lf 734172511369134104))) (node (node (node (lf 13355835527) (lf 138551552344108) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898341) (lf 7822284270745919422504) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725718605853) (lf 122609640030268) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 8707908148962381332554) (lf 17249050873) (lf 17249050873))) (node (node (lf 5301739535) (lf 1117010368419266646) (lf 5301739535) (lf 5301739535)) (node (lf 67623924949035) (lf 1080983764853276716) (lf 67623924949035) (lf 67623924949035)) (node (lf 16040911047) (lf 8707773004689676255240) (lf 16040911047) (lf 16040911047)) (lf 3506479)) (node (node (lf 3959660571) (lf 7895963151853741735960) (lf 3959660571) (lf 3959660571)) (node (lf 15637995717) (lf 1080981565829988428) (lf 15637995717) (lf 15637995717)) (node (lf 16040943823) (lf 491540) (lf 16040943823) (lf 16040943823)) (lf 3342691)) (node (node (lf 532513) (lf 7084306414808068325404) (lf 532513) (lf 532513)) (node (lf 8929206034056162730178) (lf 1062954524816015372) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2040041) (lf 120957688315946) (lf 2040041) (lf 2040041)) (lf 927848735823216664))) (node (node (node (lf 10268778631) (lf 927848737836482614) (lf 10268778631) (lf 10268778631)) (node (lf 11142112669538808283150) (lf 9150539916047970631720) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1827035) (lf 1062972121699680338) (lf 1827035) (lf 1827035)) (lf 3326211)) (node (node (lf 1224988445433233416) (lf 7822122127965194256400) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723570745373) (lf 9150539919346505515054) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789388457) (lf 6272640659568023879692) (lf 132506789388457) (lf 132506789388457)) (lf 3408193)) (node (node (lf 33537051025429) (lf 7084333434206809341976) (lf 33537051025429) (lf 33537051025429)) (node (lf 129207314768011) (lf 9298122900026426048596) (lf 129207314768011) (lf 129207314768011)) (node (lf 17248952557) (lf 990902974870536212) (lf 17248952557) (lf 17248952557)) (lf 3449251)) (node (node (lf 10773096719422698307588) (lf 7600842270470639566876) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14832804051) (lf 127556167467028) (lf 14832804051) (lf 14832804051)) (node (lf 9298289549712696230074) (lf 14093533244) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878301993364799516)))) (node (node (node (node (lf 1204363) (lf 819747502097350696) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 1080949679992700956) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 712729) (lf 1004418176765280294) (lf 712729) (lf 712729)) (node (lf 1007727) (lf 129757136912476) (lf 1007727) (lf 1007727))) (node (node (lf 13624270987) (lf 963875884313002048) (lf 13624270987) (lf 13624270987)) (node (lf 65424633258023) (lf 102259682132012) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925315) (lf 882780298319003656) (lf 1925315) (lf 1925315)) (lf 3424537)) (node (node (lf 10182981046451145187346) (lf 7896071233846752313360) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1597507) (lf 1080969471202000960) (lf 1597507) (lf 1597507)) (node (lf 62129722712141) (lf 990868890009960460) (lf 62129722712141) (lf 62129722712141)) (lf 3457357)) (node (node (lf 270351) (lf 9150449835259330035736) (lf 270351) (lf 270351)) (node (lf 43435743043599) (lf 105012487667720) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980582613) (lf 111055640952868) (lf 16980582613) (lf 16980582613)) (lf 89619861700624))) (node (node (node (lf 9463472261) (lf 13086851116) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267570048622626) (lf 92364077367336) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 120410684874907) (lf 15570821224) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445859000902036996286) (lf 1044956066809086012) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 86321394720907) (lf 963883583041880142) (lf 86321394720907) (lf 86321394720907)) (node (lf 1581209) (lf 136347495530540) (lf 1581209) (lf 1581209)) (node (lf 1876165) (lf 127552476479496) (lf 1876165) (lf 1876165)) (lf 3326247)) (node (node (lf 14429642887) (lf 702645109854011416) (lf 14429642887) (lf 14429642887)) (node (lf 14295801989) (lf 9298140903429819285568) (lf 14295801989) (lf 14295801989)) (node (lf 138554371817700) (lf 8707908114877520871436) (lf 138554371817700) (lf 138554371817700)) (lf 3490139)) (node (node (lf 1826967) (lf 9298113859841822457880) (lf 1826967) (lf 1826967)) (node (lf 63228026200147) (lf 14966423564) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712130775) (lf 108862791794726) (lf 16712130775) (lf 16712130775)) (lf 878294296514854936))) (node (node (node (lf 7305658333200028598407) (lf 878307492130979886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 9298023796645367906344) (lf 59927477723179) (lf 59927477723179)) (node (lf 8389369933) (lf 1004418178778546244) (lf 8389369933) (lf 8389369933)) (lf 17249018049)) (node (node (lf 5301985295) (lf 1117024662070427760) (lf 5301985295) (lf 5301985295)) (node (lf 137451705688234) (lf 1135039055815114796) (lf 137451705688234) (lf 137451705688234)) (node (lf 15503777959) (lf 909804095509004300) (lf 15503777959) (lf 15503777959)) (lf 3277107)) (node (node (lf 85232590957988797898440714) (lf 783709901133545496) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1908933) (lf 1117024657037197388) (lf 1908933) (lf 1908933)) (node (lf 16040714415) (lf 14093533204) (lf 16040714415) (lf 16040714415)) (lf 3342697)) (node (node (lf 10805780625) (lf 9150341751067296202780) (lf 10805780625) (lf 10805780625)) (node (lf 8929206034056095482002) (lf 122606686879764) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389615675) (lf 8707809052178392956970) (lf 8389615675) (lf 8389615675)) (lf 981891931351760920))) (node (node (node (lf 10268778629) (lf 1135007172595253302) (lf 10268778629) (lf 10268778629)) (node (lf 131403384971431) (lf 9150548923247225389096) (lf 131403384971431) (lf 131403384971431)) (node (lf 843877) (lf 76974940848136) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 9731956877) (lf 8855193839290336739344) (lf 9731956877) (lf 9731956877)) (node (lf 1564735) (lf 864791189114060854) (lf 1564735) (lf 1564735)) (node (lf 16712016041) (lf 93467883945996) (lf 16712016041) (lf 16712016041)) (lf 3522881)) (node (node (lf 51131384569877) (lf 9297942723055982067736) (lf 51131384569877) (lf 51131384569877)) (node (lf 1053962173196812426) (lf 9150566962934502342742) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896947) (lf 1062970465587003412) (lf 7986896947) (lf 7986896947)) (lf 3375485)) (node (node (lf 10773348923200854310916) (lf 837755297698627612) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1761367) (lf 1564708) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 108864805060676) (lf 68726792364093) (lf 68726792364093)) (lf 89620667269148))))) (node (node (node (node (node (lf 155659) (lf 1080953531236483100) (lf 155659) (lf 155659)) (node (lf 30239724199943) (lf 7600923335263932383260) (lf 30239724199943) (lf 30239724199943)) (node (lf 135804116164807) (lf 122608700391460) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020088513050138345532) (lf 111063962566726) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6198790635083801870468) (lf 954870335869190202) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1071961176664260750) (lf 9298239969427482083368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 106994141370981130044981282) (lf 8707493781512778776584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244301)) (node (node (lf 1204243) (lf 864770297587662864) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 9298023806540972556346) (lf 1581247) (lf 1581247)) (node (lf 8255266891) (lf 107761535320076) (lf 8255266891) (lf 8255266891)) (lf 3293509)) (node (node (lf 85837127663780156267462668) (lf 7822257240352062128152) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 59929625469003) (lf 9298276025712291807322) (lf 59929625469003) (lf 59929625469003)) (node (lf 2056435) (lf 990885382684229668) (lf 2056435) (lf 2056435)) (lf 3539325))) (node (node (node (lf 1089541) (lf 1080956280485314600) (lf 1089541) (lf 1089541)) (node (lf 57727112241161) (lf 8855392004271011168284) (lf 57727112241161) (lf 57727112241161)) (node (lf 991257) (lf 1044940128319766570) (lf 991257) (lf 991257)) (node (lf 2105583) (lf 891820483057057852) (lf 2105583) (lf 2105583))) (node (node (lf 1155085) (lf 1116998271643877440) (lf 1155085) (lf 1155085)) (node (lf 16577388711) (lf 927847081589604396) (lf 16577388711) (lf 16577388711)) (node (lf 8929278100447367282850) (lf 93467615510536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 3691192343) (lf 1116971880478769168) (lf 3691192343) (lf 3691192343)) (node (lf 1614019) (lf 9150512907644345892928) (lf 1614019) (lf 1614019)) (node (lf 68726792233005) (lf 8117450174931155845132) (lf 68726792233005) (lf 68726792233005)) (lf 3539279)) (node (node (lf 1319067) (lf 981868287690899480) (lf 1319067) (lf 1319067)) (node (lf 13893198023) (lf 1004413776705437704) (lf 13893198023) (lf 13893198023)) (node (lf 16980418773) (lf 1044942872669356068) (lf 16980418773) (lf 16980418773)) (lf 878307490117713936))) (node (node (node (lf 1543577607) (lf 117660831105068) (lf 1543577607) (lf 1543577607)) (node (lf 129205167055019) (lf 1080956277062205480) (lf 129205167055019) (lf 129205167055019)) (node (lf 9224371956382669815962) (lf 122608834625586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067521) (lf 8707809066472044118084) (lf 8658067521) (lf 8658067521))) (node (node (lf 85771571798154) (lf 1080980469741125716) (lf 85771571798154) (lf 85771571798154)) (node (lf 16711688361) (lf 963886874261880876) (lf 16711688361) (lf 16711688361)) (node (lf 7047274535) (lf 990866690986704904) (lf 7047274535) (lf 7047274535)) (lf 3309867)) (node (node (lf 2214797333) (lf 9150287705672744402968) (lf 2214797333) (lf 2214797333)) (node (lf 12027736546106338197510) (lf 1135020364117164108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211023) (lf 111055640756244) (lf 7584211023) (lf 7584211023)) (lf 3440993)) (node (node (lf 4362346525) (lf 8855419023669752184856) (lf 4362346525) (lf 4362346525)) (node (lf 102158438002440724053245970) (lf 1004411577950584844) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 7305793449980110340134) (lf 16577650871) (lf 16577650871)) (lf 878301993096364056))) (node (node (node (lf 79790579942186610048679940) (lf 981880387217866798) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59927477723149) (lf 1080956277062467624) (lf 59927477723149) (lf 59927477723149)) (node (lf 121510733455517) (lf 1044943978019749958) (lf 121510733455517) (lf 121510733455517)) (lf 3195139)) (node (node (lf 13892706443) (lf 7822104113566684741648) (lf 13892706443) (lf 13892706443)) (node (lf 68723839311931) (lf 9298023799943902789678) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282160193960349040680) (lf 882782497342259212) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3522871)) (node (node (lf 12550627475) (lf 927825091356885016) (lf 12550627475) (lf 12550627475)) (node (lf 1663051) (lf 9150539936938691559502) (lf 1663051) (lf 1663051)) (node (lf 1657386792662171752) (lf 120952453562388) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3457393)) (node (node (lf 319523) (lf 954848888547016732) (lf 319523) (lf 319523)) (node (lf 51132995624981) (lf 14965768212) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 14093533234) (lf 16980599003) (lf 16980599003)) (lf 1134996726496591896)))) (node (node (node (node (lf 1204357) (lf 1134996726765027356) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 8855301932278463594524) (lf 100617059377319) (lf 100617059377319)) (node (lf 1108007568553951382) (lf 115461539381284) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050861) (lf 120959835799626) (lf 17249050861) (lf 17249050861))) (node (node (lf 2885902347) (lf 1116999922454822970) (lf 2885902347) (lf 2885902347)) (node (lf 63225878470707) (lf 95662612267052) (lf 63225878470707) (lf 63225878470707)) (node (lf 1876163) (lf 909801896485748744) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 5570453523) (lf 1080943082922672144) (lf 5570453523) (lf 5570453523)) (node (lf 1581121) (lf 9150539925943575281722) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 120955675049996) (lf 15906726091) (lf 15906726091)) (lf 3260743)) (node (node (lf 87971467575436) (lf 9297996766251510611992) (lf 87971467575436) (lf 87971467575436)) (node (lf 51132458639373) (lf 122604673466376) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980582643) (lf 13288128548) (lf 16980582643) (lf 16980582643)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 1134999476013858856) (lf 4630585349) (lf 4630585349)) (node (lf 15637749927) (lf 8855401011470265925660) (lf 15637749927) (lf 15637749927)) (node (lf 12765561280206010400794) (lf 13154902084) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2056431) (lf 1062957271447273532) (lf 2056431) (lf 2056431))) (node (node (lf 24740957921293) (lf 116559171977292) (lf 24740957921293) (lf 24740957921293)) (node (lf 1499289) (lf 1116998268757737516) (lf 1499289) (lf 1499289)) (node (lf 7315693637) (lf 9127215112) (lf 7315693637) (lf 7315693637)) (lf 3178789)) (node (node (lf 10268893331) (lf 8043744265628499492880) (lf 10268893331) (lf 10268893331)) (node (lf 1613893) (lf 9150539929242110165056) (lf 1613893) (lf 1613893)) (node (lf 110016824868412175078228012) (lf 8560181039900245147660) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293523)) (node (node (lf 1826977) (lf 7822347312344609701912) (lf 1826977) (lf 1826977)) (node (lf 8781650092016033906830) (lf 1004423672310235144) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135043461781422292) (lf 1044956066809085988) (lf 1135043461781422292) (lf 1135043461781422292)) (lf 1116999919636250640))) (node (node (node (lf 4765048839) (lf 136350381572140) (lf 4765048839) (lf 4765048839)) (node (lf 1053937981793255562) (lf 8855274917277769089064) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8389369947) (lf 127556167467058) (lf 8389369947) (lf 8389369947)) (node (lf 1056881) (lf 8707908146763358076998) (lf 1056881) (lf 1056881))) (node (node (lf 1140973579) (lf 981902379597906006) (lf 1140973579) (lf 1140973579)) (node (lf 33539064487979) (lf 1080981565829988396) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577798375) (lf 8117450172732132589576) (lf 16577798375) (lf 16577798375)) (lf 3457325)) (node (node (lf 10805780617) (lf 7084306412609045069848) (lf 10805780617) (lf 10805780617)) (node (lf 14430036103) (lf 1117009263874179148) (lf 14430036103) (lf 14430036103)) (node (lf 16175194343) (lf 11408850964) (lf 16175194343) (lf 16175194343)) (lf 3539297)) (node (node (lf 270361) (lf 9298239960631389061144) (lf 270361) (lf 270361)) (node (lf 133605361361107) (lf 990896930777956364) (lf 133605361361107) (lf 133605361361107)) (node (lf 2040055) (lf 107763548586026) (lf 2040055) (lf 2040055)) (lf 83567984271384))) (node (node (node (lf 92918464454791) (lf 1135002774548742190) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 9298086847040151207976) (lf 1433647) (lf 1433647)) (node (lf 121510666338460) (lf 990907379560972370) (lf 121510666338460) (lf 121510666338460)) (lf 3285391)) (node (node (lf 1187857) (lf 702640709660016656) (lf 1187857) (lf 1187857)) (node (lf 35738221912093) (lf 7896161322331974303790) (lf 35738221912093) (lf 35738221912093)) (node (lf 132506789404841) (lf 990868890009763852) (lf 132506789404841) (lf 132506789404841)) (lf 3277117)) (node (node (lf 14698373275) (lf 1080947480969183256) (lf 14698373275) (lf 14698373275)) (node (lf 99740291233317385788735498) (lf 8043744303011894837332) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194349) (lf 990899676335603732) (lf 16175194349) (lf 16175194349)) (lf 3424627)) (node (node (lf 1400995) (lf 1116978477548273692) (lf 1400995) (lf 1400995)) (node (lf 5704818709) (lf 111063492804628) (lf 5704818709) (lf 5704818709)) (node (lf 16846250203) (lf 13153894460) (lf 16846250203) (lf 16846250203)) (lf 89620667007004)))) (node (node (node (node (lf 1204359) (lf 92363473387560) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 954848888547278876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8120885333) (lf 14966636582) (lf 8120885333) (lf 8120885333)) (node (lf 1056891) (lf 127557442535506) (lf 1056891) (lf 1056891))) (node (node (lf 11476770955) (lf 107215269232704) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 1135002771930857516) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1892547) (lf 765686706262540296) (lf 1892547) (lf 1892547)) (lf 3277077)) (node (node (lf 46731190542357) (lf 7084387473004291375120) (lf 46731190542357) (lf 46731190542357)) (node (lf 11806492703664705601568) (lf 954868679756578880) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 891789696731414540) (lf 16846250155) (lf 16846250155)) (lf 3342667)) (node (node (lf 120956816408716) (lf 7896071238244798824472) (lf 120956816408716) (lf 120956816408716)) (node (lf 12249124504285601153036) (lf 860280996443275272) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2072819) (lf 15570108452) (lf 2072819) (lf 2072819)) (lf 878285499884830736))) (node (node (node (lf 2483200005) (lf 105564055535660) (lf 2483200005) (lf 2483200005)) (node (lf 32438747504683) (lf 783718697226567720) (lf 32438747504683) (lf 32438747504683)) (node (lf 121510733439131) (lf 14966997074) (lf 121510733439131) (lf 121510733439131)) (node (lf 2023615) (lf 1062960569982206012) (lf 2023615) (lf 2023615))) (node (node (lf 81000833945388945089052676) (lf 138549404860492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16711688375) (lf 117653516156972) (lf 16711688375) (lf 16711688375)) (node (lf 1908965) (lf 111059801817096) (lf 1908965) (lf 1908965)) (lf 3309861)) (node (node (lf 12282159251) (lf 6420169582758764707864) (lf 12282159251) (lf 12282159251)) (node (lf 11953940565910645915652) (lf 9150548936441364922432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 8707773006888699510796) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359067)) (node (node (lf 1826971) (lf 8043735262827291246616) (lf 1826971) (lf 1826971)) (node (lf 1974417) (lf 1004393985764278284) (lf 1974417) (lf 1974417)) (node (lf 7986667575) (lf 11140481062) (lf 7986667575) (lf 7986667575)) (lf 702645109250031640))) (node (node (node (lf 11208417415) (lf 819750800632234030) (lf 11208417415) (lf 11208417415)) (node (lf 24741897609229) (lf 7896071247040891846696) (lf 24741897609229) (lf 24741897609229)) (node (lf 6241820749) (lf 127556167467068) (lf 6241820749) (lf 6241820749)) (node (lf 17249050865) (lf 8707908153360427843666) (lf 17249050865) (lf 17249050865))) (node (node (lf 3154239499) (lf 1135024766928781398) (lf 3154239499) (lf 3154239499)) (node (lf 94905178124558541550665754) (lf 1117012562409111596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 8707908112678497615880) (lf 16040911015) (lf 16040911015)) (lf 3522863)) (node (node (lf 6107144219) (lf 8855193843688383250456) (lf 6107144219) (lf 6107144219)) (node (lf 13356277897) (lf 1117010363385823308) (lf 13356277897) (lf 13356277897)) (node (lf 16040943791) (lf 13153894420) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 10805813401) (lf 756690504405811228) (lf 10805813401) (lf 10805813401)) (node (lf 8043744303020015894674) (lf 1062972117002059788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249018089) (lf 127554758180906) (lf 17249018089) (lf 17249018089)) (lf 954870333587488792))) (node (node (node (lf 11342520455) (lf 1080963977066709046) (lf 11342520455) (lf 11342520455)) (node (lf 11142328850567594852390) (lf 9298113868637915480104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1827031) (lf 630578715964833800) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 1224996691971784716) (lf 9150287701274697891856) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 11658630518499585654812) (lf 9298113871936450363438) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15638241449) (lf 91268860657676) (lf 15638241449) (lf 15638241449)) (lf 3440961)) (node (node (lf 33537319477269) (lf 783709903146827800) (lf 33537319477269) (lf 33537319477269)) (node (lf 1053962173398212802) (lf 9150666041026793046100) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 17248952553) (lf 1062960569982205972) (lf 17248952553) (lf 17248952553)) (lf 3539321)) (node (node (lf 10773348923201055662114) (lf 7822203199355556839452) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14295916741) (lf 129757338238996) (lf 14295916741) (lf 14295916741)) (node (lf 2072701) (lf 14764703804) (lf 2072701) (lf 2072701)) (lf 837759151358033948)))) (node (node (node (node (lf 1335435) (lf 878301994170105896) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 1116978477548535836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8120885273) (lf 12819185706) (lf 8120885273) (lf 8120885273)) (node (lf 974959) (lf 129757942218856) (lf 974959) (lf 974959))) (node (node (lf 11476885643) (lf 963877535526600768) (lf 11476885643) (lf 11476885643)) (node (lf 11437512784544503578662) (lf 954865381221548076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1925283) (lf 909801896485879816) (lf 1925283) (lf 1925283)) (lf 3277083)) (node (node (lf 10182981044251920580612) (lf 9150449830861283524624) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 565315) (lf 1116998268757835840) (lf 565315) (lf 565315)) (node (lf 62129722662989) (lf 1062926485121630220) (lf 62129722662989) (lf 62129722662989)) (lf 3359055)) (node (node (lf 221199) (lf 9298023787849274884120) (lf 221199) (lf 221199)) (node (lf 1504262753983479878) (lf 1004410478170505224) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 2072825) (lf 120952453562404) (lf 2072825) (lf 2072825)) (lf 783715955024183312))) (node (node (node (lf 13221568645) (lf 113260637044780) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 927833887449907240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9224371956933029675210) (lf 15571083368) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105473) (lf 1062970465587003452) (lf 2105473) (lf 2105473))) (node (node (lf 86321394720901) (lf 1117005970372755534) (lf 86321394720901) (lf 86321394720901)) (node (lf 2040001) (lf 138546787221548) (lf 2040001) (lf 2040001)) (node (lf 1892455) (lf 129751499767816) (lf 1892455) (lf 1892455)) (lf 3424553)) (node (node (lf 14429905047) (lf 7822122132363240767512) (lf 14429905047) (lf 14429905047)) (node (lf 15369543813) (lf 9150666030031676768320) (lf 15369543813) (lf 15369543813)) (node (lf 138554573168868) (lf 93461307228180) (lf 138554573168868) (lf 138554573168868)) (lf 3539291)) (node (node (lf 1826959) (lf 8043744270026546003992) (lf 1826959) (lf 1826959)) (node (lf 50033483997203) (lf 105012756103180) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577880279) (lf 120957419880486) (lf 16577880279) (lf 16577880279)) (lf 89620398571544))) (node (node (node (lf 1122313) (lf 95668450983982) (lf 1122313) (lf 1122313)) (node (lf 59926403964941) (lf 927833887450169384) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241755165) (lf 1062972120760156228) (lf 6241755165) (lf 6241755165)) (lf 17248952513)) (node (node (lf 9731956875) (lf 1135043458626453624) (lf 9731956875) (lf 9731956875)) (node (lf 137451705688218) (lf 1135043453861691436) (lf 137451705688218) (lf 137451705688218)) (node (lf 9076870068535266164902) (lf 1044912086343385100) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031)) (node (node (lf 10537361555) (lf 819738698689380376) (lf 10537361555) (lf 10537361555)) (node (lf 1613961) (lf 1135039055815114828) (lf 1613961) (lf 1613961)) (node (lf 8855513644349823500462) (lf 14764703764) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244397)) (node (node (lf 12953329817) (lf 9297915703657241051164) (lf 12953329817) (lf 12953329817)) (node (lf 1744981) (lf 105014769303572) (lf 1744981) (lf 1744981)) (node (lf 8255332411) (lf 8707854088174666743850) (lf 8255332411) (lf 8255332411)) (lf 1080953530968047640))) (node (node (node (lf 11342520453) (lf 1135014320695902262) (lf 11342520453) (lf 11342520453)) (node (lf 131403384971407) (lf 9298122875837170237480) (lf 131403384971407) (lf 131403384971407)) (node (lf 942181) (lf 630578718649188360) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 9731940489) (lf 9150341744470226436112) (lf 9731940489) (lf 9731940489)) (node (lf 532543) (lf 9298023804341949300790) (lf 532543) (lf 532543)) (node (lf 9150666052579048063144) (lf 7305676342096147333132) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3547567)) (node (node (lf 51131384569869) (lf 819738700165857304) (lf 51131384569869) (lf 51131384569869)) (node (lf 8634058124478159274122) (lf 9298140915524447191126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332403) (lf 1062977062656868372) (lf 8255332403) (lf 8255332403)) (lf 3391869)) (node (node (lf 1368103) (lf 7822257242551085383708) (lf 1368103) (lf 1368103)) (node (lf 5839151175) (lf 1826852) (lf 5839151175) (lf 5839151175)) (node (lf 14020102025499227553884) (lf 111063828348996) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 107212853313564))))))
set_option maxRecDepth 524288 in
private def p24167 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69234fc6ad034919d635381a482bb1a7c0ae40098cea0022338c671001119b633680088cd719ac00446678cce0022331c66300110b5e18082d685b30c0416c436d86460db21e4c325079135e61f78d789e770c9c79d4f3788ea3cda794c3091e513a2e23a8e8a9e1b07b47864e5d864e397278bc1ef1e2d3c0e1848f029e67074c7704eb18ca63ac2767c32b1d9d3b461958ed09d730cac75c4e9789623a5a761c32b1d853aa61908ea89d1b0c347464e8586123a1273bc4691ced0a16186828485170c3414543af88f20eba125c1ef0495093e0f7824e849b07bc126443f88ea10fa1a0c32706810dfe195837e86f30cac1bc437786560dda154c30b05510f5619683d485bb0c2416e42db86120b6a10ec1ed043908660f68218843f07b410f425183de09421eec32d07b90f5e19683d6842f07b410b441388ee104a208c4770821103e23b840e84a707bc129435186520d421bdc32b06f50df6195837c87b70cb41ed440b88ee102a206c4770819111e23a8446888711d4221444188ea1102222c4750889399e1958e669e2b0ca47994f0b865a3c2a77dc1ef1df512962528f149e9b076c7724e9388ee3a4a744c1ed1d111a763ba869c850f085c10e84d7050d3d2e739821d09a60d927a4c039066d3d1e77483368d7f1dd435f4f1d826a3c740a846e18eea1b827a2c05303813d0e2a985789e8304247904f3f83b60c6a79ec1df06353cee25d83409e7314c429984a69e6f05b47454f3580a2016c1b242818c7a0a040e04f3380b613741a840e981d203940124337863e0cda798cd5f1bee05e46874f2f826a3c7a796c1c705ca05540c140df82da037c0e04f2b83921d3c0c186a58dfe1a92794c5e905b93c9e12382dc9e4b153c2a684a68ee71dd43b94f2389a613fa790c31f0072047c77483369e0f3c1c5088a0105c627ba78fc4770b860d342084f1d88ee39cc78685c308213c6e4ce898d05c625c278cc99d05ca263278bc32b0a32129a783cf07155e0b945504f15892e006c10e42df86120b7a364c6f10d913c4e009801b010d3c467848f0c9e1f005c0434f0d80a20872785c47508ee0f52784c4db09ae18f214ac1eb05293c1e17482ef16093c161338ce49e0717a416f4ead8cae3ab21ecc32d07b13c06262804b09d201b4389c75b0d071d0434146d183da134c10c46778e261b42264c0d304f50836264857d053a121c10686770ea90b8618482e09dff0c242f482e09dfb058c0ca4efb8a32028c1284289861a0a2277cccfd1a0a09746894ef7895613a277ac55b0aae129a214c3ff08510cce18f83329de307a404582409ddf0d941d683508d83097c3604d279dde3bc469383831a753bc67778ef1070234aa779c4ab066d3bc61c38eef9a6e34d41c68d229c930e241c28e489ddb069c0d881508d830e442578505063e07a4045803504821b0419c47078e821c1a775ce8f023d1a663a086989dd31c2434dc6f10d3517d624984950be939ce26e8e729dcf152418280d304f13b9632c831a9dc715242918568862b191c18a4ee18c9e11ea76fc1e106353b76258850503d2022c74b823f1cf21aba2ebc32908f211dc1a845d18ba2175c31e4edb812208fa36cc7790db13b660a48d569daf36341118dba85430c0c1504ed5882a10744d14eb185fe3ac2769c02f06693b4604c83789d9f05940b083789d670bfc3278eb31d763b363798ecb8f161b42764cd41044635320c0c47b03023b1e3a286a18f021a82762c5e50bc6129a55cc4511571032e289855e818f031c00680ca843707b410d4ec381320dea739c1ed1ce53b0625b85d509fd3afe0ab84329d7b15242b54ebb8a92080413d4eb981320df275bc1d51d623ad623d86fb0e971d343a54eb386063ac60ea83189d5f0c242f88ead8a9a18f2755c475061217cc31e419981c607840824197832e069c0cc41fb895a07ea754c4cb009e0d22753c2231d4b07e4751c06b0ef71ac433fc77b0cfd3a860f281fa9d3f1d7c3594e9d845207e274bc1e500663a5a74dc5030a593a6619a852f1d2b1c143afc7710ebd1b0674a86c09d2f09940fe4e958ef21c02749c5c7027e103a748c1211d1f1ad434bc7630d2d3a362a982889d17179c2214e8786563a1a744c4d3045e0a9402b821c9d0f1464051837a9d0b17c416e4e8388121722740c02d0056350273fc30d050d39f623c855d075d1af612e8d868cef19dc35e4e7b8c4215ac3c487138f161d92385c7790e251996332870a8e3b1da438e4e798ef21b023acc3871c011cb609a81c08cdf19bc3964715898a0d1a334c6690eb11b7633786dc8e1b19a43864283861a0a0a339c6730e291aee3bc86ba8db71b6c361c7710d851a3e07d853f8e9214ee3b4868e827b04e409e8024827714fc245853a826f04ec09b8024825f04c4097802486370c1c18d4e778bce05942214e7581a603e2739c05b0439068e0d1819f0bba0b64302867b8dd21e2c3be431785fe0c5a33cc5490c9e034c0e9847b0e861d2433d86790e6e1a3c3b3843301ee0e2c2b44e7199fa09946ec4e6f99ca366412f8d849cdb108c2108415138539ae0d481b1032939a64d5841d16ad399e0b0816506f939961c88e289cc70e441c68d1c83f307940fc4e618c56188c0b182de9cbf18ac314805300ae070272ec041068135e61f183eb1af1396e133825d19f9396612e82631b09) (q (ReplayFast.packedGroup 6 0x25cc3b4896e9ca73b7c772819901c6189c14481e1204a394c1558f0d09260654819c46d02ca063a818cdfb205a273c817c525135940b6293852313513bf64e689d112e2263429182eb1bf52c2655e8b5d161226ac5b085230bba0bac0e78f70832b065477e902b82c20942729c19901c6409472983b31d0d394e0cc835f1dbe197c32e8ee520563b9476f84730cbe04ec15e8e52a05711cc09d8d27157a2d745a78a1f16c2148c22d8e1ca053117422f84571455394e2138e531a4f3e9c6934e538842268a3b4cd270a421da472950278a46148455e50259cfe0a0c2ad82bb05563c32811c00b002a0322810c163031d407e1848163038140760b182e0a037193c29185db089e181280cc25717f9405e6c58d0504ae3732367c511049d1b2e2a482e3046e09ac36586cf1d961be413c819d1ed540560ea83109f3b058c7814e4988c6148432181c91f3a39247b85013838a190c0588fd6a01f02c4807501181aa403e0e2900d9f3a402e29f80f6a01304b42db81a50dca0a82353c6a701ed401e01e80c0a00b0f2c2074ff58aba3fd2801c1c91f3940062ed86049fff118422e8a1e9ffb1c8c3a446e7827e1042310c6e70c41068e11b81a29ee319147b84ffb865a0cac2204ff9879605027fbc41d16f93fd607682889fe71a7c3934ff182d207027f7c05f01f13d5e7ab80f88d4b05542ee86a5030939263a4861d1c913c460328f109fdb04d47534feb82b20b5a7a9c0ed1ea53fa634587089fcf19c43634fe58cd21c0a7f1c6330c293cee0208f3a9b8b331c6e282231b3d3ad60ea8eb49fc311ec29f8f9e9fbf1ce43a24fdd9ed23ac27edc0d501ed3f667c583369faf14847694fd58e9611ea7e9c65f1dbd3e560aa8f949fa3057c0b080249f9f04d42084f9585da3e52772c1e11dc91a9e29d86a69f9b1ce43904eff82c63bfa7e5c15f03253f261a183a49f5f152406987430e923b2c29d87551dce3ebc07b4fc78c4a18b430a4fc58a5e1d8634587609f87343c68383811a153f0611b8dcc9f7f0e147024fbd8b7e18f27ddc3691f73152c1d14fb78bda0b7a7dac1db1f67197c18d4fb18a9609e27d7c25f0ad13eb62748fab8cd21ac2733ce67075d3ea601a80ba9f4f3e9c1c783891bfd3e9e70083851c1d3e962f882e09f470f2c221862d081d3b4e06985491da53e8617983149f3f034c07b4f9d88c23e6e322847a9f33196479e4f978e921d5429d87431d96034c2a48ebd0992089c07c4f958bba0b627c9c51104991cb623b872c9f23191c18b86051f1f1d4c37a4f4b8c9e3d2c7994f8d85060a242ab82509f171ae43844f899d961a327c3c5e106d210ca1e8c3d11d153e1606e83a49f0711843be4f818be6111a3bec1c9015e3ccc3be8749033e14ec07b4f7f888e11141e584729efb07740824f658a8e3d927bdc0d31ef30c5c7b480f68f0f1db42b446a58c0a1a943c34f77835606e40a84f7580a2086a7b9c64508ba149c7b8cf4b08f53dbe0b284449d8f067c2a383a28efb072476341a38bba18140d1877d1d9609e22b6c16f0be611122b3c56d0c32159a7b6c1c908f53dae32883169ed31a4437d4f6781c639fa763cf331d8e061275ac6531d6a0c5a7b2c0d507453d8e29d80f89ec31d542b54f5f813203227aec1851d8e11ea3b6c6fd0ed93d6e23d8f598e961daa7abc71f0d193d562a98e7e9ea7157473f4f518a9609ea75bc0f91d6e15aa7a7c5db08613d2e3028f278ea61d1278ecf331e2314fc07c4f05844e365a347c1d301661a3c23d4ef38ce21aa2771c4b509fd3b763478f329db706943a84ed381ee15a475bc6930ed93ab600a80869d4f0d2c2084e9981aa03e273acd111c3e097c6eb4e498eaa15a23c7c55305091bae375874e8f1b32fc2578cb285030c34140478b863e3a6233cc44d0cf10a1e0f682868f1307b47a5478183da3c72106c1e704191dfe0f68f10830307240c04779805a3a9a3bac6431dc51dc617f8eb681bf11d406f476f861a3c9a3b4c38b1c911d9e0178ef28bcb1794756476384c63c12264c30509910c5617f83148e9b099476e4741863e3b4a39ec5091db51c56190871483f707940fd429383d60a4a0fac1e503e90c6617f831884f30c1413c423d83d208f2120c1e90481090e0f48242847f07a411f436f86460dba37fc1d11ce90d16190834486930c841a442a386060a8a105c1e7041509ee182827a84eb0c1413a429f86060a7a13bc30504ed07de0f281f683fb07940fe429783d60a5a189c2ff06250c4617f8310866b0c7c19a4339863e0ce21e3c325078d0d1e1908346878b0c941e2469f8dfe1a7a37ec6ff0df91bae37f86ea8dcf1bfc37346d78dfe1b5a349c6ff0d2506963a681a48d471d3435147258e9a1c92378c74d0e791a463a6869080131bc400446b98de21ae2345c6f10d151a1637886848ce31d0433846898e821a22397c7410e5d1d563b487668e471da439146d38ed21b4a367c7690d9d160e3ba85828e671dd439947538f021dfa39cc7810e711c6e3c0871a8d9b1e0436646ad8f161ab233ac78b0ce91cde3c587368e3f1e2c38f46e98f161ba236fc78b0dbd05763b1815c8ddf1d8c37746878ee21a1a243c779090d198e3bc86628e531de439446218f1e18823a8c78d0c411ab63c486208b071dbc2c144878ea2121a355c755090d1aa63a98486834b1aac0d246a78d52) (ReplayFast.packedGroup 6 0x11344e4467982b6178433c4bef805a07ea5f2c1bb035a05425efc015018924c6498841d11d52f163bd81f8972f0c2c1838b96976b012c262806d0cfa19941a483ff07ee2fc25cbc5a505992e2e0a4806c925708a40a48c450ce3042482743c98d5e199438a40aba0e206ec18481ad061618dc1868341001600340078027007e010410b821f0442124c24a84bf09e2094c5da837b06fa0e6c1d9842b082205441ec80ab17662f2c5e28b8b02920ffc1f289b4815718dc0dd841107b20f2419080ab17ea2e345ec8bdf17ca2fc4256804b03ca095c045810f0ce207e2055c32107b202ac0458bfb17de2e42055c32107b22e5c6128bfb07fe0f94055892a97df0c8412b808b03ea2fec3578ba90cca0ffc1a243c998ce30845f58c09188a318c2568257021216041f281f907921cbe39786b6976b06ec31b8bb517de0c8c0468c0d18022fec6338c211812311425681e90a12095c0fc84110d5e0f64243858118c5300619181bb0c6e2e445cb8bb1173a07942848257095a10440fc83d90d5e30045d44c0d864606ec31b8bf517b22f7c5f284ad03ca142412b841103f20f643578bf1180316042434bfb809630345fd8c0103d2042433181490cfa01b2606c04b03ca303433286630692042c08483fd07b2312a606c67d0d5e01ac0598f5c97df2fbc6308c23174a3034624832103d2095c045804b021219c47ae4bb597a62ecc5e28bbf17922e2c5da8bb9064207ac084804b012207ec338c6710d6d18ce31981b507ee0fe4221507186160c34837c4dd00b6087a836c30b061a41ae1bb8379092641a600a821ea0cf00540615065811a1adc34480baa0c73f640fe5061886a3ae282ec4bd20b92a6e1768a9aa0bf16242d7505d87f2397282dc50f0a691b6e000800304821b6c14b505986120c34828505786120c347c947618ec202ea82ac08b0175414e16785051de1414604b824aa09f047c74781faa09b13140258348a09700dc08f8e8f1d41410e2c0810f078d4106185830d205f014410b502d8a9215a2180c3010bba1ab236fc6df0de5409e3288f7983a23de27f7cf8b03f13ee60f781ed05093da62ee86049ebb00dc0fa4efd89c23fbc1b24e5f8362111a5c3c0dd1f712db609a81509613189431a85788f0b17fc7ea878495431d2c378847b033610ca4e3c06d13171dec750494582de17cc22149339ed20c6216bc1550bba0b5a352c645089e11ea2dbc1d31fb504b62db812d0545037e0f080e301be411c73f40df83c20afc07180df012e412415d80a71dca1a9415e82ab126607244a2895b0c8a1184550894a928b0af415f86a51dca25144c589c7205e25ca4e3c523138d262e15e82bf076e1a9477289cf205a25ba4a2c93302e60aac0f083b701c6037c04b904905763b947ae493385560af40f082bf0d4a0edc07180df20920aec77289330636025c0f089451292273c4d6813b170e25cc0b2818b0a4a272c2268e1c928b025c0f0898b128a3d74290893c9317025c09d8b8702ca058c0c582511dfa122c791898b205a25bc4e3c52112c9262e70f84e312de262c4e382eb089e38fa499c2ab057a078415f86a5076e038c06f809720920aec772895b12ae24cc4a8813b0636252c22e8521170e058c0c5894d05d638fa56bc4b3066d1a963528b091cbe0edc2138b6d039e078407180df20920aec77282ab1ffe025c56b89dd1ebb032409d800b007a366410e8cbf0452134c70f4ad78c8a025c0538aa185ea078418d8b8702a63d72352cb091cbe109c5b68645039e078407180df209209f415d80a713de1184352831b0c460aac7398abd08c2400c3a2871b072e0d9c1d78ac506d20b7c0b78ad68d4b2a843524b099cbe0edc2138b6d0286078407180df012e412415d8ee502760c6c1558b8702ca058c0c59027161240d62278b58a04f117470e4e5f876e109c5b6902715b6149c5ae4aa195420bb44f746a595421a944f74b878c46397c10e82df20692db60f08ee52096410c18d8fb3057e188c213813b039e2d845c48e5307662db48208e870ed6384c3a5836908f62e1c2248f6ea0973b94327864b057e0edc5c450438556410a824c289208f189c18d50438576038c0f0831b0c4e0a2406f80972085411609e8410a08703fc064800b00821e22820cb8916da2d8472985470ad106662da85cc81bf066404180dea07f049c2da82a2a07b34441328d9695b30fd422349f1a07a2b6422889f0a07b113c23089eaa077148c3045039827e104a81bc5db1ee140d62498250a057057c0c75025884e39a27fcc1130222070276fc41b1281394e292852115bd28c622e845f089a28c23b4c9730a4225ba0cad02d0a4a273a06fce530332038c76f86270512014432f865d0c52188c31281e1204a3b9418382bd05563c34249876901be06540c7902120550656238819481bf037c0b782de848b0f2c20540df9df6094400e809f01be3fe42234195832a038c14484a5027601441228efb06be109c6938b08832b038c1448f0d0926129409d8051089206541228efb06be109c6938fff16c11da607182891e1a124c3b48449032a40c6818845d08c224f2818c9ad08be2522122c1ef04891da607182891e1a124c73984a500a207bc3b48245848a0b7c0b3807900491da609d8efb04a2007404f81c106be050420583cb031e11c43b490310ec638723b4c13b12ca))) (q (ReplayFast.packedGroup 6 0x1447ba86c5004a2edc04b8e7ea0ef167423850759f5a41cc5f1847d0906042c01c8f21066e1c04394841d078d41ce1ef84c5098e2f3c60e906d87ca2f8a609c03b1825307623b8479183a3c546324b9588ee11e45d18f1517292ede23b8479176d418e1168f0ca0ab08941148b94a09f126c246853c9f8711dc23c8fc2a073025c127502584522e6a526c66514993fce3428710938f01244e34fe98eae19947544edd83a63b727f3c3f5179d3c060148f008ef301243bc4e9d895a3a727f2c4ad03f13f6628882509f87131c2628bf997f23c546054bed9fd20cd25e5c3f917950f0e33183c3090d2f7623b8479098e13145ee8f1517d93ec67f983a29f5b11dc23c84c7098a306660c8f1518b13eae23b847508f22df45b5836916ad3e9e1af8bae9ec311d423c8ed09de3199439483c7078a120c1b48344979741740d781b708ea2f2a775c42716d53a7e0a18477204919b6337866c9d2f0fdc5e74bd989122f6274ac41b16b139a623b847508f20de41bb801d09360f721bfc47508f2028c28c837e98e70e94637c61908f5319e3a9860098c7250c226893c98c303747d84c4f889a2d22625c36916912fbe5f7847a98933ba408d4bd597aa0c62610c64f1e662fbe7ac856a8cd71a1c3354bd59ec21be25e9cf8f0c052f3e2c48f0a9797063c237429585320a525dbcbc71e2a2eda5e1c47508f22f062878376977f17cc0b782e097730bcc17689829767140c2578c2097533e9c7e1457f99b2356c1c28d56852f15fc2ee829695ff3f942734931884e24c2105c04f04152b9e3578e968d8b09843624ad79d223a5a526c00506911f3e2f3843e8dbb144429c46c582f23a440fe46ab8a1e0dea2fdc427134517e6249821a8afb14641be457b88da0594239452b88da11cc0b2844688ff08a45f74347898a012c1a342fd8a0a097c77842f99dd63a5a17bc5c720710a4e019802d190108160878297040a07f2129c037059e042412086c51cf21b74357829708fe07f20aec01d0191023e01d8ad681132ff404783df185e00ec2598253177e2ecc5e0815d021207f435786b70d661ae436c86990ebe04840be8089179e0a5c1fa85811795094e61583df1891081636c86ae8407079c10182051de508f619c87090d7207f2104c4b3007607f2086c4b30076418a047cc2b17fa02ac0868bc3177e2ecc01d84b3021205740fe86af0d6e1ad435986b10d721b6434c87070dde1d7c3348209052e120c2bd808f17aa08f42e585d517a6089477b423d89722ea42d78bcf0bee05f417d408f8db239e404787cf07060fbc19c4209821202240bbc3ef0241022616787cf1772042418f830b061a0c1c0be82ed05ca2f3c0bb8bd50c262bfc573828f011105de1c185030a5d022605581e706120c3410482070d56198c280808904a5057612a82631772415c5ea410d97fa0574617408f8dde042405582fd059e14140bb8297052608f412085fb0bf215f414d820104e609c40478751149a06940e1810c82ef042405582fd059e141411e8241052e0be417d82930a5609cc138808f0afa15fc328817705363b6a0aecc4907de2f82086c2cf0dde0bdc0e6864706321bec37981a50d5a043404785db02b92936184830702320bcc52682c1130531266249059183d3126259803b04aa418a3bbc6fd0eed3116326831895470bcc5514c278916126c2d7473d9fce1cf2296c5050a59309600e800f0189308e007801d0185308619c8e950a593056223847098273f640fd4c0f87de0cda606c26503f1302635c81f697933a7c29646db859e1b6a3e7cbb90f9e2f225fac4c509cd1b1e363868920a92fc62c483d89257042c08f46d192563a82055cc150da202aa5c8c03b005e2e425f5c03b1fb207e25d0c03b17411b46185830d045e1b425ecc4930a792ed63418ba4971b124c29a40ab982a02ac5c64bb1897216bc24d8534975b12242498538971b41c45c68364975312e430985ae974b012c0364ba19fb23a825cec09704a52e36116904092571adc38383348f9f0c2418685190146094a055c4bd015519c67d584e6815702ac338472b8e1a40944d2467186be2e62319c70d084e2692055c0ab182a18cc3e7872b0ce11f3e016802b17b11cae02f8be506160c34110821700162e5c1a04671a0e20d7402f8be50ce20ffc1fe872b17ea2f6426284ad0f9e107c5d047cf976a3c0420b89a28e57012c1908309061a05244c289770f9e01b433f86b10e56304c627810903ea199c11b80890496309a395c1fb181e16241fb83d9001e0d02338cc6717d63024622802b029208a43388951082e0b0c4d5470d87fa106c734463380be2f9418580ab0c6e305483881bb08220c344d2870d06822d2400584250c66085a386c637182a41c40dd8411134a2e5c213863385862d5a055cc1501560d7c5f28b97182a02ac1af835d17ca18dc83881bb08220f7c4958bf117620fdc1fc8633175216945c6810b07fe2eb42628b9d0b020f1c395870d068a0e6c8368ba5085a26fc2138b7c97e302ac1af835d0b4a08845f283df07ee0fe43198bf10056012c0a4806d0cfa19943948c0d18e60ffc085834909060f1a606c4c506920ffc637841b13912fc6025822117ea2fc426283ff06921c4435c8bef17b13006337870e97f712b45d0cfad03f524ae60a907118ce2e845f5907100560f7c4958c089393) (q (ReplayFast.packedGroup 6 0x3d1286ac42714d1434e2138964830f045c0c350d188d23dba335c66b0175433e09f82a8a19b421c7c64f2b9e5611ea865c41d14f9432609c83daa18f109c4ab50c583620aa2861c06b0ccf19fc3334cd7888a10fc0b483d89317005466b40679316019a84bc48b0912425a5b8c41d16e1430601d83388e27012c3898bf4a17f108c2138aca99af0ab410f4cd399ae334c1c58c84a17b05bc0b383daa17700b43b7804b1d453026604875ca17300ec7504fef805a00cc643453f8ee61732265c03b1fdd03ce29f80f28417132c10550b7884e424285ace551a7a0e147254fef9fde3a4283ad07512dd066e16489ee8313108456d4187830e066c0c450b3816228f27bdc2bf1e4f252c2138a48970311848018f271ef527364e6841d170142c602b821ca15f02640624dada1362dda679cda919e60e146d650ad92ae108c53950ab969a148c5a850a98a462c825aacb5d08362d52853c41b1669429684d89cd08462dda851c99d08462cba6d2cda51b5a36a41c08db0a143016c10d508f80ae423a84fc04101914276291852514d5421e07290868dbf19340e686dea137109c21089b8a1330d6c20850978766157a833c00b20cd425620d896aa127138c848c971083a2b42847c2a5043942361c583a28dbf40fc36f8316a11719941a4508980563272843c0970505421623580c6a10706e408247138e2601aa840c55d077136ae56f842712e536966d58da5070e368a6d5c383071a36aa83fc16305bd41f65258521147941ee5568ab10a422a9283cc0e3050541d62138ada8ac71d542b1427d84fa157a839ca3b14960b9c51c4d159a320e0c68a5053a0a6368c1c58ce6a0a70e441c18cea9a3f0e1468f503d812e031281dcabf153a0b9c5525037834e06cc0824ff385c240740b580c89fe303fc7e1c03d01893eee0ec818e9f5b291c5338527150d3eae54382f114b12bfe57f83349f4f297417a89d49f43076408242058b02081256bc03315ad0be601982f88f1712bc3c54c138956304a362c0330d892ece1c18bb29f0f113c81b4f83a07a387a7bdc64320753dd60e88f7a8eff41043bf4c1783a6305a11ec4b3047930360198c0c9e9312ac7a44f5f84ba414a7a2c0dd1f753bde0ad8f869d7707447cf4e9f85ea3e0a74ec3051d753a462598e90847f097c11f470387be1c0a3b7c02d1d390a4e01d829285af0bb416b4767838e3e822f8c5f10edd0c7e18f87669cef11d473b4e9180760cd23a0c4ab0e8138d60208f5e847f022c282823e9c5b10d41be4e299f1a092a373c5c70dcd31c626684cf0c79313e2338c4e98d716d41504c63812e024c73f4c5388f63ff41d24c4f8796312a626c01d001e04040c680c2989705942214c4783ae054202ac05503810e8606a83a0983b02ac1118b9898373c2410e81311e891f6e0f6832909ba3b123ecc7d90fb6129a319c5cb0c65234e20e88d2983330641c683831c69306671683871c5115562aa84a6982f034c8058f328ee3194c3b84bdd8a46190c2b44bd181aa151c1d24439814210e41be423d807608f25e7c09704a12ebe23a8ff0974f1134799470387ca2f3a026c04d1d2e2e9c3818bcb18e11c0e5d38b950e06013414a83ff037a11dc0d781b717962f8c0c88bdd17a20d7c0a88baf029225025eecbe3037a11dc0d7835f02a22ebc0a489a497a32f4401880b11f4e012c0a483491fe601a25d3cb950e0606bc0db8449174e0ffc0c88bb7945a2eae23b847508be11445a94a2d88ee11d450c844d14592e9e2248703009a3a5c0d781b7179a2f8c0c8817b037a06bc23a835f02a22f745d54a71889e26b2381c04d172a3a5c61b84bd1d2e41743818be300820d047b083ff06be06f423b81af08ea05445388ba70292269422689be94e311dc23a842d16a626fc22e842716fe16747d5470397c63d840de8477035e11d423c8c7118d60ffc1af8151175e05244d289bf06d226c20a3c3ff07c22dba026cbe3009a30c45db84ab1e42041c0a384e5821604246264345883629c20a3c47708ea02de2c483dc809b305c60c8c31176e12ac01c83370e0619a4384868b08ee11d40268fe70b120f74007814701de03fc7348c3b177a2ea461a817b011a02da0a3c14300a20a540438221084e3bda026cb951836307460c8c31176e2e542558039066e1c0c33481470e02199414a8345069201346238005084e13942a3864f08f61d0c38f83a30ac20fec394847708ea312c07f8c4f16a60f141c28bcc989f06bc0db847506d23a7c2ce818f08e1312e23c83b8988f12ac14a847708ea109c5b784e50c9e151c23d87430e3e312c1d14c1d976e11dc23a844907f630746278b6e983b2e5460dc3ff186d30665ca834309c20d925fcc0371d223a825eec14918c52ede1f28bb707be2f3e5e783ef18b92ede5e583df179e0fb41f28c70974711dc23c8bf8972b11dc23c8c331e2a305a34bc47708f23062338c3df097a397225fce8f0d2d0d5e3388ea0852b41cc26284c708fa120c25f847708ea0d5c60e8bcf07ee16245ee8fad07ba00e40838017066e3c842eb87010292306c5d18c470db20a5234bc037023d0d5e83a83bb20e61314263847d090612fc0de81b71f862f7408a803702162edc08f86950d2e1b6435a8ea104522e541ab8c1b188e0a5614a9062976f00dc1938639037e05245ca8357007e306c62981ed045a) (ReplayFast.packedGroup 6 0xdda6ebcaa5226e278a6c0c14d0381304e1128c128fbf108c3ef44438362110a368c4b300761b42671cb1705de285a63dcce304b636025b8cd11044a33da589cdf91b1608946dc40cb876e032a26bc4d70431270678c894692ab264420e8b188f1b1e344dc841513811e362118b708e9b1d344ac841b12a91d3621390ca8abf446c895427d89ae09f2065cb0f019607bc87f855b1d824072065cb0f1f8a44a43c6855f227611242cf8c7b01963b9465e914109c61dc489740cb9dca1e347828b13225244ec224855f0f1a31ec8a086350b3e0ecc58785f701de135c847903701960d4c208874d221a453400585ab06811d3631786390c4e18d413782811bae07748498d9681971d3413780ca98f72c4c8948c7a8f1b157c894913b08922c3c3c690ff01be39bc8ac478d961e2c4c894913b08921e32737d1570a4a1dc452c478d9dca456473782591ce1157e2af8b0f0f1a3f162668ec08f1b44a43c5d15b1c3d157e89483b3227611245898b0f0abe07bc74390ff01be40741ae91348abf44a489d844916262c3c7728d131b32376412b91588197032c63e8cb30f1a3f1465340cb98f63c1426b855f019614048918ce51b1a414c014878aa2470a4c72581fd0452448c70183831c213f1601a8fc48e9b31ec3a68d8519ca32646c6850500520e443c5474d9bae31f43a68ca69f8b0e447e24dd7845234443a68dd698f73e0c737822918f543fe28a90fd21fd44d689a9156a2b732fc1148d98a2ab042417c4c7ba2aa31ea8acc7711475455e3b88a52a2ab097c1328c96a2a707748418150a2a3446c7b549d583aa07244ea514f8ee2428a88dc76d2249367655489e705ca2a7a67ac26104aa33d26cdcd9b070a367279bcf370d55434e25d90ec96270edc5894f8d82160fa47904eef84123e2c7484b138c5e189c8948b1320ba1852589c627225216a4587863b0c5e18e458986150b56167c8778f95076603f40808ee51dde02fc05e818b1f1a0704878911b025e3d6e72c90be9ddf3e54313862f0c2a11242cf85ab0b2e150481191311dde3bd487890d316da3d6a589c62f0c4e2c4c30a4f8d9f3a3e3284dc4af095636ca725c4ad096212cc7254c4b84aa426a589cb0f0c7618e426b8b1303b2062c07e908f03812c4e0f68c4b20462c4c8a6c4d70435452e2639149844a2fea751c2231d4532967828cbd194a3262782d1491e0a360a8a4c229044637028a3c1491abd0576007815c994b08a41128ca4a28b375c6fc82551b2d450e2d485971e4945063b88aaca27f193c5f74c7b98f6096463c4ea3809200b47518ea0a2471adc35987070ebe3a4429782591b9d437601b8c8ca12f12c47504fc58a0a097c0458fc501712c3e1db82c101062c3c07190dd212e18ec31786390c4e18d489181d9020a1854589818b0036008c87281c1227b0ab40a051238b56448a89ace051c260e146895123a24613dc58790dd0c4e425c31785971dea0cb41958c4b206e111c2378614a2472c3c86e901d9f2a2c4e2d48b129cb3396489e4ef99b2e375c12c8e1e961f167c31390970c5e3be430a84490b56076415d901d161e428a72cce591bb209546cc4ef98c4e0aec84b862f0c2a16ac224846f226a448a72dcef91cb6373412f8dfa9cb7096c72d8dd8a24743fc2a08f5aa13702441294f5ba21e42fc89e8f071cb2426c891864d1eb544f66e68dfb04b2362a89dc62f0c4e185289cc4511695434e3178627177e18542d5846e9e37434c55e4b0fa17e44e475a8f1b05c6108c58751399d6a108421382e3130d428e8519123884e448a89bc2e505de2a7289ac16f1e0544ce1748b008ef312c43bc51318022007c064512f963e2cfc2928aaea25b12d429c512b8ca20c62265c4b3099544a62859128a12f425c2858553225316a429c51278c9e3d6e7ad8568a24b19442b450978ade425a7accf590acd425e28590970a71229e45384270f95448e21089948da70a8c369827696e72dcc20e89ba936b109c21089b4a1fb3ca487e8f0296a7117c5a94f9586520c9c1b24b138b2e3bd2375d0030dd63e52500cb1305ce0bcc5004b13946a0b9458946e388ba11ea369c6d30dc544861528232a23f109c3cb4ffd9ffa11ea079c0f308f544761a586e698a719146294bc5978a01b22acc6350ab21552498c1431261446e24c849f0abd44663268316a22f114458d49cd939a109c20d89c0a22b13541a85113870a35ca7c3c5211f0d4446070805c9d4b00b4752510f83aa07240e7893aa10706a4841510d89124432822d0e520893bbe77784d506c94436245855ea217144c1bd5109812a024c0e051078a2a093a882c45f14c1440e04f81c0936b106c4da5101824a0aa287fc51504990f3e23383ce9523034c548501d82c6407287ec16b049d43ee22f8abaa1c7069c18d50bfa1c642fc4b850f9881643de1fb8364a03b18bc80e90f1031d43d61a5840aa1e7142c29b50f18a2a40e2877c4cd09fd43b628585388ab30d2c1e645558ab21552875c41b159d347e71b8d1f1c5d35ee6bd83e31ae5312e009802101910f3e1e78c4aa1d3106c55550e79ffa0e7a872c32d0652102a871c42121c342fc4b450df8f7e1f042534851909e214425350dd83de07b483c4d479a8e0e0c6a543cd879a102a86dc00b043d23c60e488f0a1931044864840aa1b3026c12750d7884e2a227e6cef71f9a)))) (q (q (ReplayFast.packedGroup 6 0x1af46d84ddf84aa098c6ef4f8982ca3fea630c5b71f1231828ddc427083a46ec46585bd118546ee20e90e5118539f60768e7ca373075c0c944eb891212542759192a35f076c0c950538a42449a679d05319e510ee31e843b0b153dfe25c91ae8b17162c1ed4da3839211447954a25889a117c22b8a249a473dfc2384ceb9a4633ac01a8da29a4700cc01d8d22a36f117422b8a76a36b142c286863ca367106c53151b188b229aa8d0d1a1063541260d481b920912fae2598bea94a3296c52882e7151146be77a84a70a2239fa8d6c42112a646ae2138a74a3530abc04350919fea442c74382849c970fbc5d04da98b120f6a6d3ce4b212236a42548da6a34f163c2cd84a6a1ab3fd47434a7d8842105453e491fa1aa254248ec91d0836247a126c511049946962108b16a347106c58c51a183560a224cac4ab098e2bfa13bc277132909367ec824d01360a225d0c4b31741467e0718288a32f0724228847aa19f149422f912698e7035463950bb8cae3d0a7a3cf470005409e3b18d9904c2344a388c5c7219d1b1e36382fc8bf3465c78a406987ca01a2242c3f5204d120e1be85f9078f15f47a98378864b02741d5837880d3052408583250062012c1ff83c7090a120c1a487110d361a14004811b015201a21e3c149021600c402583ff078e1cc434d8685023602c40344bb5976a1ada813c5891fbf10d41ed4fbd82aa0bb40c24f5f845242ea7abc19320ba063a573cf5f1cf22b9a4dec4771f7926ee27d8f42936f12e429c419d86d217840ad8ef70aca1cec0ce87230745261e1fc8981897a0d02473c40906a103ee0ec819281eb03d40ce80fa8f0703548134759889a0da42b2467781aa3d5c5e8456588f63f7c219456387061d6213bd1a3134609dc4738563137225a48d0893f0a4a117c7ac84e30576254a2b1c2772342239c49f8969015e07142b187490a7616dc1d889ae8ac7192c8cf847a84ef25a406f82bf137609dc11a91a1127e25e411b89871fa62efc4dc89b70c92152433b89bd0aca0bd429182bb2002254c3c184e30ac519de13b82351e5109b605a852704d909de15582771dca26f213bc27712d115968d091a5127d09de4c08fd313720aec4a985230c860afc06f89bb12f2138c100854904ee19dc2b251a588c6268a8d0d1a123470afc4dd455b81c641e473f81c10ab642c28d0cf4d137a25a48d0898705d6172c7da82bb1372254c2918dfb09c62e347718df8a343398479f4f599eb23cca7eac64f1fa9440e125809b2205467e213845f134545f610080d30a9213247c480f89127225c44980248fa71f4c3e880248457138c11541f7895a07da585c49f092214f254ecb0b157e0b9c54e4b0b85e20b8c5854e538a4a149c5bc44199ca62b6c2938b88882f467c20b8b57083226aa20bc41722f9467e4d18b49083e2d3a8cec493091613fa8cdc497091e13fa8ccc499092213fa29ac49d091e14d2891c1ef2245465e7498e72a32b3f440c751939e4a15e28c8c03102f202ea5e4c4b1179230326bdcd7b07de0f94723452f8a0a14ba8c7c17f19b205f4682518d942e11845a8504d87fe41328c5c0971fe1180632385230c02048a8c4c4bb20b5461e32f8578a30b16f420545918b4216442535183861a156c31e51818b120fdc2d7416982da05a28bfc09d06f5446609a8c469f1f17ac8b984448c07180c7c79118a2fb10944d2517b82de17cc16f51798b7a3a9a3bbc7770b9945de25b85aea2e70cac25c91728b0b161c2c485850376103a0b4c16900490dd61e583cd048a103431685c3036204f42538375088d45d62f384469f0305bc7c045eb8bd617bc25345bf899e16fc25351738a1e129a21bc6b908fd0f5e21b83db07ae16fc7e751718a060db28b7c02900d513d606e84f4854716c431a82a303fe0a222bec0a30af945b6008801f018945ae2e18410a2c7154c7469163050935ce6be8d73070235da8b4c21d1d19459e74380e506f5163670e8e0f0716343a2c5c58d0b1618f28b2c6ab1d0e03960728e7ea2c70394128516189a6087233dc67b0c05161e2c385850c79457e0e282f5015e061218bc2f1062d3d4606e8f50a2bb152c10084c88b7316ec2dc84a68c031874300493383a224ca8abc1d100ca24ce49980f88bc7179c2f1862d0b3a166c864834d1d893af6271864901a63af433b8e9ca29f187c2b551378322029c04451358b7a1042897c4d90c7944a677681909f733ee401280e900a20a22891c1ed0515446e0e89150816f02dc1fd510d83a20c5a27ac54b170e13d413d50ff926603da869c0371d4243467478118971b12245c650cb9c0238541f48d5ea16f32ec1c38cb6a14318bc31185788dab31845c384f58e4a1b52277c4ef09ea3b123c3c04d187d048e328878706250476085904a8007048c001811c97df193c0e48bee9c4b042c0848e248af715ec7dd847282ff05ec0bf8d54a137193c3228b40981f00ac607427d8a2a09f2849c56f21a54246259909a879b16fc1e64f858a963e12606c4b118190f3e2f583cea03b17b483f4fc58bce434278cc4dd21410f0e19283c29ce3424485b909491a716ac85f47e39ce2234c3f14e71884e106c3ec40cb876e032a737c2251b852c3e4b4841d158d25ae20a842312d5032e89485ab0b3e032c0408b0f1cde3b941664e6f8b3e032c040913b08920aac8a745138a26) (q (ReplayFast.packedGroup 6 0x11341b48f451f9a1c8438f88830e721d0c20987fb049e3bfa209cebf0c2e465a14cc3a3115a104c3ff88a10532029c08b8429114a21743d38023003600840098c17089a224a209c299014e10a445287a7022e21742248c16853310a445287a7022e217414c8449182e1e9c1d188ad065a12944508e77082512963d384a50856045c42e8429114a1e9c2248f330e863b2c7738235074622b444b846f0cf23bfc44144a5874622b42358413912e02c43fd4299885222941d188ad0ffe0a64450851b0dd6112c20991c68853008c00d80210026224c25284288a6b0cac1969174894b1e9c0e9811710ba0cac196883901663e7c630868d046e1c7c4418f4523850e8e1d188970a4e20e2214c3b111310e8e44b83a3114a129422e8645085211ea252c45d0c8a12948e787448853074c1db87a683470bac0d143a38bee158429a88970746112408b885d0a920c9c194832b065a414c6b18e0d1c2638640e784131af610a41ff810b1de21cd21d1c56107461fec2fb8f891142113c29a8e1c8dd7045c42e85490f4e19060e99126894b0cac19685dd2389104e20d8427113e377c3e643a38bee0e8c29a83b109490e8e20984a507460ed445244a58392191444b8463022e2174195832d113211ec3a187450e3e1a843a98f45170e22847c088831f7a0e2c8e644138392191444b846302e617dc010832700260cac19687a70186349c23d84710e8a3e04350871911050e8e44b811710ba404c1d987a6822f045c06f83a30ff6470444c8117039220e444b845f076e22942a38525224d0e8e08b83b7022e037c41c91c11132123c24e88a50746225c29c852506563f14450889706d2384a1d1d1c1022e037c44c88a51072008c00d848f00421274009832b065a22b429b85231bf6384c17588831f0247244504299864e0cac6938896822f045c1d184a50c820a647da82bb0fda21040a18327065208842138f13101a13e41b2429985321bac63791c10ec6050c20988011022202432182bb1e261fd43f6441398de112415f81cb0532006c24b8329065a3cfc68c82bb0c4a189c10e90490512104c066847b0e9214ec3de8825083620b23dec1cb00ca03e23b1cc6f0892470415f82bd0faa1f843f28547057621343de46eb857a1d8c7a686eb0f711d8e32c801b092e0c6c15d81ab22d11bae63784492382196418d82bb0dd51906252811718de20f432082ab0ec5190615586408feb072c03280d501f21a443b585470ad613847ca46eb8396076c40087ed0dd62022320c1cb23821fd443a887f03b60afc43d86410576207c03288551f6621e242ac0d50a8e138c75b483d822e20f415e87c6909b138c6104841857a1ee241ec2ab022d20a6153821c8ec73d343fa44a5822e12943b14819884e107445f91bd11791d8e6378763103202c441e4819a382210480888548ec731bc8e080af02e6008400980c10ec6230417a8d048ec702bc247849d064e0cac6858d07202222e429e83831a25129608b83a3057a31bc0b984a50042004c060844910320aec32c81c50036125c78982bf05560c6c426919b043a06ac3b18289194a15048938828903331bc25291c1057619640e284491e7a2062426c0af0efa31fc3f0806510512066250848f093a125c420884d21be2064375c0d51e223cca252c2bb0cb20c6c2a9830d035606bc3758e8d0c7a0a9c2524d3588361eba1d1c117074631be63782c90f2e108c2d287a898df1ebc20d87ab1bbe447a1d1c11718de0e8a68cc64b0c9e2372637cc6f064e0cb41fd4c6f9e9a346400d84971a6a087415b8c6e9a6b008424e8f3f0c4e398412882849a333d341638c6f8942123c2d743a3822e008400980c3074522a6311831a8dd7008424e862f0bd217fe1288e7e87471bac15d848f093a1c743ff85390cb217fc1d180230036008424e849722c609440b8821d1eaa06ac0df81b9054e0a022ffc021093a17a412885ff1f651ffe195832d0f9d1c76247849d0a791bae193832b1a4e1ffc193832b1a4e20f481380af1a0917fe0d58f54874719648718f02822f045c2a991ca822f1e9c44b84a1091e0cac19681d30dd611241d188a11f02220c08b88ad0c8a11ec3a286a10bfe1c643fd84670b5d1c660588fbc8bff472c27c91cb0dd611243d381d3022e22b4322847b0e8a1d4c196832b074622847c088830cb617fc28d8f428bff17742ff4117865a0cac1d188a11f02220c23a86eb08921e9c0e991c11132225c8e580d5061a195c73b85e708ca1fec31e8447113602c40aa81a703621c64454864b01e6060402f811702a21f3238cc5bd082a227a1d1c6eb08921e9c0e991c11132225c06a83691a32146c1d18ffb072d0e8e38c871d0e3e1d2463783a29a33470444c889706d21bac22487a703a6472c1958d3523aa11ec3a4853b107202cc69b91d31a31475631f864b1e8613e44544d358042004c06246eb8f4e225c8e58021002603148e0889906561bac450844d06d234d47fdc0b310711bae195832d1f023e247fd843f11061fec0d985e71eaa22b411a86eaa3a7099c2db51d1881a227a8e7c7530bfd47361768f68a39747041dc51c986d2224a8e3c89b0b3a22a28e0c55d2381471644185db23873e0445051c186520cac07683aea37f06c40d48192a37b16f48724ddf86520cb46d8c13508191af635e8e3f1bb609646cf46bd9bbe) (ReplayFast.packedGroup 6 0xca41968183022e07ac1c582a11a49060e194832d03060ccc1c28d3907fe34c2150c3ff1a4107ae193832906560cb4283411787220e0c08b4183864e0ca41968e4707fe390a08bc32906560cb469683ff1a6503660c191bd1bbe0364011801b0042004c3e984271169036e6ef91bd080103661508183054605cc19490e50c6a0cac196840d03720ebc0d8862d088e0bdc18181251bbe46f4224831d064e11bc1ef84a50386109c46c88bf06d233ac06c873b0e6e1c8c3a18b8708f621b4329811681b3055c0f58ebf085e187408790431f621cc406c80db001112960f5831d064e0cac3f287dd0faa192c0e4815706d2465c67587430e6e19d421780d901b6043c33690428547377c8de82a30803108c21087e485470ca4872863506560cb420681b9075e06c4316844705ee0c0c09285b11bbe46f422484010f721f5c3f287dd0faa192c23583690fd2176c55086e50ea2152c15187c48803109c19490e50c6a0cac196840d03720ebc0d8862d088e46f4224880d11b222fc3d387430e6e3bdc16f888e8307060c46182d78842235424e8497091e128421182c50fb1060e0c182990b4a2354250848f093a125c0c2c2bd084e1f620c1c8b305ae20142d288d50b56235c21382f3038e0f7c150844906560cb40c188cf1f0222242ee8f73108d060e326876702ae0bcc0e3832706561bec37a86a30ea6060c0c2900102120be46cd42d78892129423388d7119e176c2d288d70c8a1284247849d092e1eaa150c4490942123c24e849705420b5c2008805094a235c33d8467119e19142ed87a90f57235421387d903ae063c77681630102222415e87ab0532074c17386028f53169433d46f185e2211a33dc8c30942123c24e849708461f640eb9033094b11ac46184210b3e2352200c40106db129420d836c894b10544584413882a10743eb4401882a19ec200841b083a129446684131195129616b8401094a19ec20d841d0b4a1f9446f81d7031e058c378888e8e7301948be46f1857a0b9c14c467b88360cac16b84a51f8a11ac2248415064e0ca446588c5083a1f5c164829903aa194c33d84f906ca0edc1d8805f08f61ea445d874901aa3d8a33dc2990ca607544648ee10e861d2438f87370a761d5433d86f111763b1c39c46f1853207544648ee10e9214ec193832923820ecc43187a90a92034c77e8c208cf70da445d91c10766218c3d4902d07163aea252c4150836200c2d2880c88271f5c164829905e2210a199c32906560cb472883ff1c990b5e199841b05ad100620987bd070a1bc216bc3330542108432588c302e61124195832d0b56235c2388f8111120bb416b85dd0cf50db62d288b486670a84196833306da100420987bd0de20e1445883e31c4110060b9832b065a105446591bb0fae0b2414c82e50802221a1b6c17308921284247849d092e0cac19688c311aa108c3ec82c905320db4172888908033e04237436d893a125c24784a108461f6416482990ca60db420088cf02ae368a200c1c906560cb47c0888902aa3caa1b6c327065a0f941f78e2a86670a84224832b065a100419988cf1f02119444488d70bba0b5c32282ed0cf50cce20083df06661ef4010849d064e0cb41b683ff19da349408682ef04aa045c1278d0086db008424e832706523484674810d04aa0bbc2528cfe86670db419945079c8a0ffc720436d82f20f7c19383290a0e0ffc6a2836d1ad1141e1ef8179064e0cb46b68d4906db0984086433383920f7c2248413011a1bc401a838506661c04385836d22e2141c7b888b50b3a22e2378c32706520cb471583ff1c4d1006150815708021bc43d7842b02e641da3dec329065a345c1ff8d1a8f5f194c0e48449117e0ecc8e087af10da22d40588fe08de30724224811705321ef420e87c70fca21b445f83b3060a1bc406982b5201221ea3e3c0230036008400982c90f8a1f541d986f107621f4c39087e08f7b045c43288bd07661eac1d888b311a21c860588c168de31ebc1648796880310ac0b982a108921004238441386520cac1968e3107fe38ca200c15703921bc439084010b3a22d2200c1c902ae104c14c87bd0592100446a441386d207240ab865308f61d0c39b84130e3e1ce23dec11705320b244364739886610bc30e83ff073d1c8625080230036123c010849d092e004c3ec87d306d210043e281170ca611ec2b287430c3a1c7c39b839f07fe10ba200c369060a3d142a580dd0e423ec439c8401085d1bc620e84138b3a2352150c44906520cac19690e5081a46f42d8862d0c6a04940d881b9088e0ebc17b82a10dca1bc446c88bf0f7a203445a836908251ef68de8329065a103419590e5036218b422388d91bbe1f942d8812505ee0a84372874b0f4f108c0e791bb08d61a9446f46f186520cb46ef840d035206c421386f1031e1ee2378c44902e61e9a17bc329065a377c8de82f70f8e109c43d44138e961bc420947a7884e0ca4196840d024a377c8de82f70f8e1f943dc81c90c9611ec3a386e118d5060e195832d1e5a060c3b1c8891f02233a0c1c1c702ae060a39ac41d0fb91bae25990b88cf3058c16d453580121c5c1b744a5822e093a214c0b301e90e8e2268fcc85330a64011801b0042004c1d98893085222841d188ad0a6a06c43ff846511360ca4196841523a110a644c83a3115a045c42e8021093a))) (q (q (ReplayFast.packedGroup 6 0x437a06bc2ad10660b0c427864703da073418a86f70ee6035c11984e10331035e02f81cd062a1bec34886f70d3a362c6f182c3109e1e4411081f103c620cc09386df0296081c21281091eba00dc35786b701061b6433186990f3a0a5c06b812101e205fc199430181b220da048c0d9012220da15ac1ed03de36d41678db6812307c440a809101b2128c248849f03da12640f78853106a14243238db91b9a0804139883306261c4437d86f3108a0ad418081cd0b66437c15c88508a6f07540e787ca8a13181441b4453870e333a15ac1f1060a07b40f78db91b9a378c100827304e20b4c4198301034a05be2d8910082a7402c23d409181b207bc0b782dd05b617640a98163056a22ac46d880f012214242198453116d142639f82538dfa3ac2048c2b5105e1d8c43e81f1040207b40f78db91b0636d46db85090122094c6a642b583de0b6c0b187ef01b20ad41798836840b160436d820488ab080440a42b583de0b6c0b182dd0bb205bc06c883710921fbc22a833281b307bc15d878f01b21d4442986430a6e0b742ec82b48a6f1e3c3a888530c86036415d88350bba0ad60f888150402152418282bf057a213c3df85b50c4240fa06cc491093e03647e985370e6207b438882b50ea21efc42282b7083e213a3a8c491093e03647e985370ea11e3e248849f01b23f4c29b81ef1cb2212a3b1c1ed03de0b7416d862d21891d460f78e588e6307bc72c883281b30aec0f88491093e07bc06c85371cb22054429879d109619140e98f971e66400c35284490fde2124394c1db02ca064a06cc0d904771d4415f8427109d036611d872903e2006400880d9057a021c15587630f1e0804398882e8f1f21f417588708ec707b40f78c9504aa328a06cc1f1003e07b40f780110cf20b7416d80c10c5a06c406c82a90ec620bc100887c8ec707c439882f504021fca394c1ef0ec61e743d8878f05ea0bac394478f8f1e1e6a3b1c763057a1eec15f842710551d8e03287510f1e1d8c15e87e68f1f197c38e476385ea0bac3b182bd0f691d8e0f78679057a1f223a8c4a30922127c24c82bd21bd1cd63fb80af0f451cc60f7881505ea0bac41086790fd51ca63d186790f311c7600c81ed00223cf46c58db9010e1bc61118cb08477007c0088fb5018208e20f8c1f103da07bc83c823a8dcb1ed4213880a8d47128c248849f03da126438882af05621f8a33dc135226908ee0f8823b0cf60ee214ec2c10586229a14dc2d505360a7476d467b83da07bc3c7466d8b620aa2333c7cb083a2272304c0d51265181e0ea91268c0b0b9c41a432b86561fbc172883486570b8c17787f6851f212c45182e311190a362718302847703b42ae91228407151c89241f183e220c40f782390406396211cc1ef202d080e248849f040614e20f8c83103e2216c17182f110b21814437420383e2216c00f849f04061fc442f8b0b22da43f41da885910c20dec32981d51f8a219c0ad85e10eb1080e0b9913083e7117c75a41f190620af43e181f1084e21aa0f8c1f1058e206a0f8c2bf04420af43e18667003200440f886071fa618243cf41f18cce07bc6e681f103e61e4c19588590cce0aac42b823b047219b46f1828f051a080a336c66703da36e2333c32b10b220c417582e910de3d343f84609810e019464d4607903621ac434919909c63682195c1ef05b6069c45482dc82df05bc195460583de3ca2301c64d126516ee27184968a0f194c49944a58c12185c30344a1a1aa41e224ec2df05b6145c81c449783aa151c181448f8ade15d42c3434588420d12209c4b30956365a1b6c03906d910062dd84de87c300e4085836d98920cda199c64717a60c4a196d18f1e610cae0f785f305c10ca62308604864f111c22085e708e50c766858dff0722384a181c65117a90846108911085af074c76942a1816603da14cce1d0ac6383a0c1cc191c6e38bc1c08e3e822f199c03640db839a44aa06cccf518f5030e065919e80371ca48214013864e0cb4009801b1bbe030c1fd82a08187036c00dc0c300260c9c19684150836006c1fd88ca80370b1400d40c380260c9c19682d707f6230a010c3e11ad9006e08b801b0b4a0db200dc1170942123c24e84970fb2109c2d288d48027030c18e8183082a106c00988c90b4a2372009c01301b2029c22483270652008400d836500be020476e830280473f543b5402188920b243b882988037004c06182c12335004e061831d03060364011801b0042004c20e87e108020ecc19587d306661f02200c7e1014e11243cb8c17077247043e24333863a060c20980d9091e008424e80130a4a032429c833308ce0da439a436d883610743f2432b90321f52181c31d1a6a060a061c02101b2004c1db80c3031a3ecc181431da1ca1894194832d081a06a418d8303853206162248770830703640c182990942123c24e84970606061446a4303864e0ca416482c70baa0d9407f8f128307060c18185a5022d0c0e24e8497091e12840c187d9084e23520c1c303058a060a181c65303aa1124195832d0b4a23542d588d70606201417986030bba176c3b143038ca607542248467119e176c378860285ef0bcc75a42a38b5611c2150d1bb0fad060e461842111a9045e250848f093a125c20988c308461f6206cc0d90306045c309871d022d07ae328856a83070db406c4117864e) (ReplayFast.packedGroup 6 0x1c645fb8c7517ae31a41ff817b14591c6622481b7035e06441c98bc7179a0ffc5db46e588ba1dc236fcbb912720b9c49d43298c860bd429183288db7003400a809f010e053c6c046d98b46164c0cc46a38d4625e4369c42715e91a8e210842312f51a768d68a7508462562336cf190dcd199e33389b3083626c2333c41d1dd51886057900c8c0b0e4c70245eb88ba3ad22f1c1d301ed118e0e284630e3116fe22f87208b730f2c20645b38d42457a2c8c1b5035a44da2c2c12f02a116064b58b0e8acb26d47368b7280ab016402a45598c9e3db22aac45d1dc114de0578f788a5309cc0c8451981461464127451d8a8e14948a84513854e1722075c0eb004914260b28469237113be1778eb4820b408c08244eb83ae06c40c780bd017e04ba26ac46702ca46e2253d0bd1e05128e0ab81c90ac911560e98f1c876b026402080c50976143c1da853886eb126426984d100ba0092195cec31f010c560e490ce8603117482942d78b120fdc1ec42d580562e2a169c4d5225d004e0098f7e85a3004c8d342b5802613aa159c0130b210a7e0098f8e853b004c2f5429b80260dd214bc0130b7d0a3e009919282d3004c0b4427b8026465213ac0131f7109ce0098fd084e3004c277423b8026178a11cc0130b7108de00991428423004c2ac420d80261552103c0131de907ae0098f3883c7004c79241a580263b1209bc013026d04be009812e827b004c09e4025802600920ccc013094d039674383c70a2603920bfc4a30922127c24c87e282df0e2c1c88dc882b7190c7eb406f80de08420a5c54903d504a623b8584824f13644734125983a2ff2079c1d1225503c6329909a81d3004c13781f101d103660e980f281830bd45c0401f895e14a2008c1f103de004406c8fc101e20044060801f076a45b47da88371d6a02462248196803f0244060849f003e0dec7e28011107620fc42483691be503c60788125109600440938837202a1bec3a581d510763b84226884901820244234816501f5049e0a58125818202447a680111bc6049c06c81f1060a07b40f7879d109620dc069854903a219447b58dcd1b721bcc16982d50cea0a6c35681250cda20ca093c0d9002207c40f78fc081b307bc0488f2901b220d4008916d047103660f881ef01223ca406c888d029622042a48885002207548a88525106903660f780911e52221400880c1003e127c1da8fd306f622047e2888b089a3ad2008c1270f2207bc0488f29106a07c406c85490ac2004406083050922127c0f68539107604a416882cf02b603fc7a688370ca20ad46538d851bb2012411184b10a3a2054106823309c239ea0adc1ef01223ca4093883510760304008815b03e104a6093883b03de02447948835018200440f8812902b7065c224846910923f341d9883e8253127c24880d90ac214e40f780911e52049c41a801101de03fc6f68d89056a1de4657412781b21584078c491093e07bc29c8e5881b3004406081ef01223ca47a683b7051d00460b7817f002203c4171819902b607440f880d3060a07b440a82c101b21efc427864d06321bec0d28127025220cc3888844833305bc07882e301220304424846902ca46e406c88d281e30044078829d10450046078816f03e200440f1819910e5078e0f68711055e00440788666802305bc171817f03e2034c00881ed1d621bdc37d86f30dc21a4476581e30ee23aec2838449014e017c65280c11cd602440f685731f8e0aa441941e381a6080413a84c9059e187c14f419984020ad20bfc0f102de1e94171879c82df07bc0488f290f4620d4442916d0166055667e825519c9004606080911e9a0042078c0911e9a030200cc64f05ad00460aa809101e207bc79481f1003207b4008816f11020ad414e8823040232948d4887282df07b40b7823305820b0c02f853722561bec348817f03e2109c37f879482ff07c437f87ac82df05fc351816e82ff07bc0488f2903e205fc3d1882101a63aca0bfc1f105c6115415a416f83e207b43d0881d01a63c142834155812207bc79481f1111a055441382b504021a8c43b415581220b042d5815481e302442cf80f082ab1f7c46340f1a3320b0404885ab214602442d59199058213840f88537214a152418140d98b3e024206bd0151d9a09ea060c0d703de024479481f103da030441a87ef02aa07240b78de31b720b54139827101b220cc07888370cb23b94159871d102903660f8827104e60c14100829b102a194c06c416f83de0244794832b047620da078c1f1060a07b432990150df61bcc0d2816f0d59030606b81ef01223ca40f882370fee007c00880f105de095412d88811dca030467240f1a26208e206cc2bb106d035e048801f0022036406b8ee50f3a03043f781ef19fa02c441d40d781b207bc0488f2901ae20da06cc1ef01223ca4078817f01b222020bfc1ef01223ca400f80110296030439a8cfc81e307bc07882e91b99052e772809081e303c40f8814b100e15240bf82e30ff20af415f82bb05561ed440587eb0fe6080409385b50da505fe0f78dcc829707bc0488f291fa6035c3fc40f1803e004406080d901e21fe415e82bf0dc903c6174823881b307bc0488f2901af0cac6e64091812207bc5858e58812303640f7830110a6024428482f305b6058c3f7409190a60c0404884a30922127c24c80d70582)) (q (ReplayFast.packedGroup 6 0x127412546238c460b7a3dcc4db10511ed632b82370af11ec62ad81988f5f41bc1b247ad864e11ba13ac21d04e604dc0d74017802e09d23d5c1b30356064a3d0c55318c61e823d4c18d031606ba3d3c7a705e20bbc51547a796620bd45044685845e3c8a1b6c3ef0292303c1b68709000a1a123d2cfa705de0bc44ef47a38cbe3cf23d0c3b70ef51e6e25c86950a791e460eb872c8d2b14cc32b848f0c161a5225dc4bb0a791e3e262872e8f0f183c21b477f875e0ee23bdc04101891de6020903c8e6b10dc0cc472f89562bfa381c14f029a11d236dc14f029a06ba36ac2ad20dd1b06129821e8d2f11d4062469584a60662334c273035d199e0d981b9022912fe25f8f5c8c7b04246f346398e5e07e2318c13d081918a6132850317910a5e14b90448bcb106c21389be8ba3015c02981ae8b1708a45d0405589663d02009c5990025006e00d805485a7006c169458780361b6a247c01b091d156e00d91b48877006c21d44f58036162a272c01b220511e600d855a88ef006c8c144758036442221bc01b0b0d0ed600d8c1a86ff006c63843778036407a14ac01b1ff10a0600d8280851f006c2f2425380363c220e0c01b0efd06fe00d85d0837b006c75741b7803618f20d7c01b0381067653e8a7482ff02641da86aa828f10544cb40d9946210da00dc01b06c605fc06c83ff09ca30fc0a38c3b1fce1e1c0ce8c1082ff06dc61f8b95035e05fc0ce8c0a835f0d6c00d419d98261e6a0bfc79b028e30ec1f181ae81b306f406c8c3508ee094c14a81b702fe006c314847508f22f0c1bb848b09360674041828f0771067623c84750f3611dc1298295036e051c1bc8015001a1cac7b08bc306fe30fc73681bd01b2006c31c81bf0e9a021c1db8e7f139a193c2a384e316fa2be40ce86d518861b045de429580360d8c0a18c3f17c61e6c2558295065e1c0c7a48f21149a1c021cec20109e9094e0a38477057e16942728771165506f623b8479037a0b144d884230b4a2d8a0dec47708f2006c0a38b6b037a192c040892903a611ec15e874f04a62c9206cc477073a0364318872b0036017c23b8081124a0af42838b188c630e7406c84770b4a2d24272c79b065e051c61d83e30e063f9c5f940d98f3611dc23a838506d203645be84e5058a26fa272c47708ea108c2d28b6e81b311dc23a801b00be051c325842701b226fc040892e837b11dc23c8666836f0d8c00d41af9fce3192026c6b10cd22fd200dcb9b009a06bc1ef801a835f06f423b81af02a2159200dc01b009a1e840a38c3b0c6211dc0db84e5138605245ed85ab07f22e145f382df17d21e9458844e5809a1e840a38c3b0d2a1e3c34b8bdb180e3f9c0a484e48d2f10740a38c3b0c6211dc0db8fe70b5627443d182df0ef61a5c4c64695828e0fe461d401b8836006a272c4e518221e443bc8f210d2a12ac3328735187d1a5e3a682eb0446043434b47a585d6043200dc1471876109c1fc87a1028e30ec3c787a51fce30443bc8c0300361a523d2c147187618c43148477035e06dc7f385ab138a0b7c4c487a305ce0c6c4cb47a398a231545f384b31f191e860de81af02a11a5e62e83ff0d2d1dee23b8e6d04422e846184227891a13fa026cbe30ef60b0c16281490baa30fc02685a5044e254a3bdc14718761dec7f3906d18211dee5f181490e060d743bd479f805a2fea3cec02d0446271a3bdcc3f0f0e1dec23f46858d0a0b523cdc14718762f2c61847999e460aa23cbc2650722132a3bdc77b005a0124111806c8e6b1cd41ac8c0a8f2b0f943b1479391d2106c475479198220ffc5d1478f8f1e00e40178b8e8f1f2fa40158b9e8ef330444958bda8ec70ffc39a8c012085081616782048ea300e47a3473587fe3aa2375c6eb09663e2c86047219446106c514422783fe41541138b928c6700dc8a4444b88362dea1eed1171409051e1ee86330e6a051c23a844b0b4a1c82319c14707ba11dc31943dd889206dc8dc83dc8e4340d45b0471d9636113c590471994d6113c53243dd8e3a28b40a383dd0e321674390471d828e11d40b9842d08a22eac38e83dc8897051c23a844a8e7f3b544d2842316911cd60a384770b3e1caa225c73508b2112c5ad473596a2113c5a5473194e2269a390c41b143d1c762ce8e948e33051c23a8437885a28842278a1a885b11442308b5a87bb051c23a8347868e116c89c43479436112c50b41e78936123429c4147828e10dc61a414787020d1c0f3835918b20e1c62f84b507ba11dc23a853909361c647858c5d085a051a38cc38707020d1c62f83dd06d716ac09d434786ba079e21b8c35070230c40f383531865079e0f3835f1735079e21b8c35187e0f743c38be31d2e00ac11381e700960c8c23c83b901de01ac33e8665068e0dac27286628baf1a0c16a443788ea11e45e185d706ed0f7621b847908ea0f741bb8c34886f10dc1c083870c7218a462f835d0af110de1c085610ae61c6461f8437204a2ffa21bcc3f052a2e6c5ff84ad09ce10dc3ae471986be30c21eec7190a1e0f7461a449f80162f7a1eec389177a1c64249849b093e07ac23b84750e3a0edc612835307ba30cc61b842d07fe11745bf471d870230c238cc6290bae1c6438e8c6d0702317a38ec38d070e316a38cc48b093e126c1ae828e8baf124c23a84791cd23b441bc80150bae11240d781b70322) (ReplayFast.packedGroup 6 0x39bc6cc47e58822102c09c8484870b0d7c0e0880d034e0d8c1c287e49147146472d47e59f061f92113c495044d22864a682e712b508e632a823890b3131c112863317f600cc66c48219b7e386c1128d94838307043f3c59f10411b662e986d883d71f9c70141c183d6070477288209057081c14447ef806a33922f4cd8b0da237ba0e0c1eb055620ac0f581a7112e1b3c7ec813b0bd219640e087ee9057055478d48299b163bbc6f745398972183c29c4821834e04ea3f3cdbb044a36323f2ce031dde365a0f5c2cd034e07aa3efcb61163e0bcc50f41eb827616ac0f584168f93003c7874385957628f42718abc83d70d6c37341a7876e07ac0d38363112e0e140f5836308021aae1ad880d10b11006008882a870b197c4109186850f04341438d9083d7069c2b783b706c60d6c44b801120ae3f641c282b103d610043f287cc870b069c82b83b7112e1b3c288856f0aea00443cd88a123420b32143c10d070a33920d3c1a70cb60d8c0088829034e0d6c1b1856f056207ac200828702aa16942c042878cb6004489a81bb0db107ae32d8011208201443f3850d0f35069e4518287076e0d8c1ad82cd0f92069c584888f0821069e1db889706c60d7c1d882870f92228c16686ab0ade1f7c183801103d6413c7da88a50c5a05547d98f1b034e348c5d448a5860e004432f855b09720662451c28711430edc1ad86e706c61f2673887930e9a1cac0598838850f014482087c9050e06ac7d982cc8f930d6c37387c91cb639c23e4c2a7208200442ba855b0f351e7e0d4818e8a6f08a43cf44a385de14da228c45109450f861f483e084f7004413d44d989b23a0a3e1c54f0f9117b61db87c2885b117c21644eb802213aa136c2f504d912362f682dc824f0164093437d886a0fcc245837d003a12341ed407f80fe01dc44fc01100492276299853100220662129c1ff04a514d6191853488f30c3423c460185e21802303c5470c0d15a632785688d8f074c639425f84be1b1a1ebc2651791044e08983d69137075c8944899884e2d3a44bc00d1d59217642e8aaa90af215c52448939b1a38141328d06810f00f45ef8086911f06a47d9488d9ce20f3485f4587a3462c7a04dc09b0b0d222e590846114092226223844507e611ca331c6630e020cda1d1c999130625d41d18992910f2d2420d8b4e910b036475a488382ce1fca440c49b0a2e20740db487f87961102168c1cf13210ad632b82b50af21534168487d90fa320c1c18c8690fb0e441c28cd490f732ec6df82231b2921e64ed82f314fd21d6814887490ef0a5427a4875a31a116422d8a2090e7117422f8a128f0b19143c2487188ba115c5b441eb8a66195c0f581a513791f863f081b690df196c15a4869826a16e242fc85f12c51bc64b1885f10d117466c586f11b7108e611c860b036d086e2e8821a90db35041128d4c90d702f405f802490b7216c4b1486990c23ad2433c1c7063121961728aa290c7179c0db486192e611744b2485f92e60b9c4b0485d93d20bcc569485b92e60bcc49a4859859a21563738e7090a7214c42a841515a1214e4298aca90af106c52148518b4e2142129c0ab04a52156210885388362b1a428c59503c5213e2cd81e28cdb19b4388484d92ca107455b42e996060ba4504484b82d21102424cd9f198e08a471e425b99de096c6c3484784c20954681484585c60bbc4fe46d98b9e1b6212bcddb1a3a095c6cf4843803a1aaa100cecb04011b662ad86d8908329fc20e895a840308047a84347944a0d1a41fc83d13ae115c4ec483d88b6441241dc4370b5d137e2e184de8fbf170c3ef483996e2339241bced7196520c64188ca080cf00b4033483580b204d41a84831906232b22fdc5fb169d1c4e256871284b3096464b825d1935096612c826319511c4e01687129067122424a85ae8e2708a4389483184aa332240dc13d026e2072408c811103627ec1758a12905b145c0db4825904a3452415c65b10530ad42bc854d0db1209e5dd8c4104ca2ff2412c38b1cc9208e22f877090433d0c883481f9b1637e41148cb0903b133c2e4481b85c60bc450148198dbe252240aca9d16020bac590481185de0bd41748b068c67131c319480f983e09545fe4155a02e0554130825b1b09202e82b880a901b409c6c58d0504ca37ea405cc1f20322eea404c0391a81201e3b88b16900b451c65d480383723a24144480186b21b9a3ffc09f04a11fee1bf8ec08fc702641d745398ab614e20dec309036e06f43f147f98cae15e23fbc6cf0a2243642c347c98a9a0aca1a2c0150f91006e00d8350843f3cd410f419d868a06723fac5d1042d05c63f9847502e11ebe11982ad0f5d1fce08080fd035d1fc62e081b6802f005400b47ef9fea0ee23f6ce7306c91fae1db813a8fd3435c4ad47e784a6087208ac11500491f9625c850d0fc717b40cc40178016005a3f0c9bd0b8606620a3c14704ee107459547df869a137a0a3c423028d1f761b283b11e291f660e788e28faf0a541ec47d5a22635da2e2ccdb19c20e0c66e45c18b8a17040cc479392621e4a3e9c24703311f362e785d3036d0a1621389b8849b093414247cb8a2206623e4c01d028109c613886148f8f0bd44cf47c58aae081c80e82508f87032c87947c183ae063a311c62306351efe48b82eb12411ef681b8fba80bb0d6402e47bb812e))))) (q (q (q (ReplayFast.packedGroup 6 0x8122e1c01110550d362e1834c88ef0c1c23b43178c8e0c5a405c80b104d126624c886e91db0ab447649ff8892349a3e5c1ef0f9509d60f6827482e304040b8479b83da1e6a440c51511011fde82b87f68d2b07b434a47c58f8a441a009c01100250a7e25c829e896b12d4423c4f10331096e213893484af211c12d8256827b06c40dc813c85c70b8c4ff401b97ca006a422c8451bad2436058890c9403144487e8f9290b3260c8bd885893fb0aac1d64409881206ba00dceed06ca2db400d43ad86ca0ee41d6834b119127ee0a6807d0d2d211e423825693eb03a41038e7e939711344e549db80fa276603a802491eb189447a48f183a623c21a7c34f0c61271e1af89c6869b0d3420549d197060bcc51740a582c2029226bce731cfa135a4e3c35d046527161a986e6874700441a983a307711dfe1a9877e8ec737c46dc8df50ec6378a48bc2c3122d270e7018beb1b2d05a60b48446937f36346ff8d57189637924dece030996365a041c083136f020400b48838612220a4dacd41047a355a4d9c3f520bd26c60258ea522de11f623e908b0cf9267676c8cb293333ddc14447fb8c161fea4cbc60b0c1e1fea3f6c7ed1949264e544846113b9263e652874c931b3c641b249899aca410c6b649839ea615f473e497b805e00e464449759b1a380c1148cb292c732940ce46d58daa3c621e4c76f00960f22445c3ef17d521ce439888a92c335340bc8cf6929f33945f58d06929b083c119493b836606ac0c748a79b2a386c1148cba908705247c645139166144a26bcf19042e135c02983ae8747039c1d740eb8ee2229c21383a281cf039c07543d99e6e2f021eac3d507b2210c66b473983961ce21d5c439075504f6052813c92732e3482d84468f330dfc77145c18b821e62390c54716d1112e22584610e411db63b6912a9253189449449339d261592498c4e30acd24be1d98a149257059422049298c5a18d43f049259e6a085a490c0b101e91db63b685669233001c8c84917858a005a47ac62d0c6a18dc3f048ed855e005a225c44b16e9111e14e844691d346c45304845908a44cc502462183a61882228c5e108a109c632b827091a33edc46847c78f8e23a449d47c785de1f1a138c01104e10eae1d581ae91d702ac62b914b180923a6178894891ab3a6454880f8906323544eb80af11f5096612c88308fc7024c3f141038146040a416d059105a2f3a473c45d0f091e1e3c3860b05a62272471c9e10162241a3dfc7bf05e224841718918902b205481d48cb9196267c17589828bf717ec21184211355230658f8427132116562ca85a7033120f64ec8a55107a1dc2450c8a1129d206621b91768dbf1b9c46042e58dbe20644cf82e5131d1f9e50087e691bf41f452348dd91ba02d405988f491bb285c057892287030e04709421b84a6086a46dcbcf1cb1236609a86e722d6087246bc359075d04be04b812e91ab02d405988ec85171574076828a91a33e940cc48cf97423262466d0311d69232e17882e3131d23260db82d30b91231e65f8c9904ca31f245bc8b71351231625b84fe918742a458e48c1a162104245fc45f1dc122f6488842711c122ee06a8c528d4b113c35284550e86067c39b8f4e8047008c2b348b9860228f245bc523135922d630e8c668c033ac437a87530c0122ce7498e730816103426d90b0916342747d647e78fce2c141768b42804335e486583ed004122b62cc85ad040d0d5e2568225098e0d5a454c5bd0196195411d81b6914f2c9c5728b3b1f9a2c12431c771155120a62a4854713e91fc639b842e8f4f1e9c5668aa905e6279a3f3ca011421069e307860b034d1f564cb841b133910be0ab842e8f3f06c43cf463381562f8461e863317f91f2608683c79b1e360c1e38d88810f2fac6ab4017802e03fc04346ab9cb239c2302cea70ac9021e04380168b8b17143ea838b072235aa2f9ce2d09363f7a2f7c471016d168e2d18d070c0a38022d1c5a3071a0e3c68945a39c3a0e44687431d9d0e01e603c831c8aff362c5f58dee8a330fbc1f18d5c88ef1964431403f807e261a140c477211e0a021e3c7631b250ea628b85150f990e168ce912c850f14e409d401786be005a0b7cdcb02de33e20e0c61d1f21069e18587f08207424428c4071a192159200bc07105560afc0e08363115a01e418e801701be40bc28c8e5b217e3c9c1ef8102802f22b40e08079063a01c41ad82bf034e0d8c1558897101a0ee473890bf1e4e0ea41ef8017205e040e0f588b1021a366200bc3c71fea005c3dc824480f30e147df8d1280e31aac143807100f207043f3835b0206203413d859f0b4a229c2398dfb1cc637ba1c2c38311510a1e1ad83630d56172c41487e70b4607043e4889700220ac40d385f3205e0e142e985cf0b4a164c40682870afe08342c0843b081515fe885837b06f217bc3e642878afe0c7414383ef115122c61c8810d19c917ce2e588290b4600442e785a50b26203410387cd1162145c12885f321921602458cf5307710a1e18e8287115238123f3c7e70d571aac456c1c1034e04ec4558613175122ae28789b691530e2c68348599ea63bec73e47ef80761fba414c0ab187a21645fe43859c3e358c6cc86331b8507061af835b070a07044068829114f0afc2e7859f0b2616942c09135219206c40d4917b031e217c2118d9c914b) (q (ReplayFast.packedGroup 6 0x5246b043a98c960ea2127c0211e35092e127824b0a2e41fa153c1b7054e1b021d4c64f15b505063dd816320a1016602c814086e7394c85543278a4a2d02190c79f09ca1e7c1bb425188322d842918b5c832b00841db819500420edc45b41dd881a39c2098ca9b156104be04981490b890206190804b2185008604083730041028e0088584813f027c1d482508043020401081bb03ba0542010c02106ba00841af82af058a3ddc01082c103ba0544776812f03ba05440988b6d0146085c4b1419d897a174c1d48734825f09bc0f8813303ba3df423c8041025d008604083b705820674162919d044e0abc1d980a303ba454c07e90231d8645845b68eed0fae0c9c2378347004221ec0de419d8582028c0ee82af0fda0b145b6819c89d73f3c429409390fa024a26fc08d22e1028e04080a306e713ac62340a3855e020405142f99d0a0be20d3c62b1fc5028e15e81dd16da028c160837320461e240ae83b307be0edc16285ab0bde198424685290fda1384113919d103a3b0c26f856d1d5611242a08771034e2fbc8538b3e89bf204426f45298f4a215a246cd8b1bde17445d044419aaa362c6f780551bc50dce04091528667209468f42058a0a081217cc48d0331028e0408eed07f203ec2d580a301023bb419e83f907ee0f7c199894508820b141db9189010207740a18827057a00443f385851c7e367c7118e391ace026408782f91a390cce2d580a307f20b1406c808103ba2db415e8373163e2d645b087df0bb60cca1b9c0d906e61dc40d34373876e03641b98b3f17120bcc442437383920cbc1db8ee10e8a1c6c09d84191afa38fc0bc839881470774040815102623bb45b6833d07f20fdc25e83b70b9616ac20d82c1057a46e4008858501462cd453d8b551706274422e88491e463712051c011083614a449c884b0132028c1b98e5b15822aac2dd8a428a53106c06c85930836192c2e585291dc216440ea81a68a53138c294459393aa295c53f8a6314f221e47c343dd87ba117c3e245918ab2465c5a945298e8e1d243b98755229e1732169c1d505a5142e70285019742366227acec91915137e42e841b1e0d12d60868e2517f10c7618e8e5a88a728243ee898e87b333141c68cc286d733442298cca82530e341c18d7481273344665838b1901004e009821f02520214161836b1762165c1ad8093217d0f562098d8d095a380a094c56107b2004c10f822d046200441ad85750ade137c25a83d5097204a444e85ae87ab0f64009821f07fa08b4118822100220f7c1e6850b097245cc0cc87cb0a020f542098ba11b1e13d46c1450b9b2e2e8470144f59fd22fd225ad1350b7a12e409481bb0f6110fe500815487b3004c16183d8812712e40088bad077243b436e917302aa0ebc0498ff087b3087c00980850aca16ac00982c302762f6400982ad0ade15d410f8085002212e400d80890e561e4c0598e70875b203c615420f841e3fd210fc3ad043e004c16182ad0b2e184c305860f0b5612e400883d909261444285850f077210fc2c891bf032e3f1400d8c2509ea0d2c206443f818e1e8a1ecc4b50332094c11943ad843e04ea1c2c71d08ba280a169c1d30fb1087e00982c3002613ec008821f0a6214cc2b7823306ca195c3ed83650fba41c43f0421f802613ec2b7857506ca087c11990710ccd087e00982ad09f60ec42b7857506ca413c5ec822100220f7c1198a0920e21b541698385036e101c25c879b0f96087c2808043018e05cc18583ad07ab37bc4df8dce875b104c5d0836d1a810e1600984fb06ca08cc838850d0f3506f60de8e008617233c65942d3a2ca143c834837a837b2e846ca401380261754009859f0026245c00982bf002204ec15887ed0b26173c2e984b90b9615bc5ec86d90f9606f46178b9111d6203c8394257868e095a0d3ca110836282a052cabd08422ad200dc4370b921ec2009c01b014a004c30782d3034e2f943fd42d380260294309801b03ce12e40088bad070a1b748b9883a834f029400d80130c1e182c157859717ca0eb2009c0a50026006c0088017059a0c2c25c860b0b56183c2cb879906ca0b4c0cc855b054e329434e40a58276006e0098011076215d42b7857300360294309860b0b2e16ac44e8f2f04a60f541ec843f034e053c03a807d070a14a41a390cb104220f20d3c36517ca1e1a052c01b0a6614c42b780130022069c166401b8ae615bc2ba83b100222f6482784b922e614f42d787cb0a1a1964157801b07f602941c2883b832e1e8e0aa832d1752278a052c50d06ca2f942ad84071191006e00883f5003601d403e83850149006e00d8eed03ae305232cd04f097214f42d785730aea004c00b82cd172e156c15385c7131d0e160a780a7011227ea009c013060e0e1409d81e70c1619647cc801713f9004e18385750ade15cc7d98fb50f4606ac063801706ca12e43c3848f0b5e14f45ec80130a220aac4928155194a3c9a333c4b91075087e25c80130cce27d20b4c169043d209e7ff882716c10fc603a858484e7154c8a64169a1b60d0208acdef1aaa0fc46fb40a582d211c43cf80a504e60452504c4fb0fba08ca501c71d089a2cf24efc45d08be277a437c149196120ae76f8946904f3ffc22f8a34827b04f420647c5889a2832052c93b014913a62568c0909d11a56298869483df07bc3e2420584aa) (ReplayFast.packedGroup 6 0xfbc4b0905d1b7503a61108ca5002e0b14652811301d20884652801703f620841f68021002218d4456816906b644ec7e7815f0895044e0448221194a005c008827b04fe1b6c14488ad0442329400b81fb03d60fbc1ea814306b6044c1204289807e329213dcca501d30a24589835f0442329400b81fb03d60fbc1ea81431e421d44083817901d200f441c42419f1a18f479041fb90da35820ddcd0702f237ba0dac10902f204620d6c1d704f5069e1af8ca4800f0e3c0bd800680030b3c25885fd0a0a0bec37686ef1cf21ad4120800103f901ae016806a831f2374286819a82fb1c0c6d9405d86c60172092c4b1095a387a055c553210102260558bfd011208940928c3c811302245fe818f034e30f42568be11852042461581b5084a2fe4362817d035906d6615808917fa2f846148037034e30f40fd86b70d3212b408490d30b261cc40d6cc3920ba2eea0d3cbe1011206ec18481ad036a0c1c6158f5706c22e640a8814905ca16ac1868f3b20ba069a186c80b177602240d681b51eae1e8a0c7cbe1011206b40da86330baa30ac7ab8361173206ec18481ad060e05440a489c0824b02241b08124827b0edc09e408981120c240d681b5061a30ac60f8f9320b231045dd8267031d022611a81ad036a02241d680a7031f063c3d1c19b0e631cc45f047a18ca2219a3cec79d04c609546a8479d9a96097469f4799876e00844ab479387de3c823c3c3a71d851e161c58e9a8ed3071423d43d987b233023b0c9990599125e4dc89af092e09da39ac1c718891cc60bc8c2a8e3b26dc17e471985fa0312152c2a50fe90c8649d83208ab7117c5144495892a0abc10e41a5833206942ad86148be70d4c705437d86fa0fcc1a0800d001e17ca102c4b104091bae28d87031f0638441c1838b0e0634a437584b119be0d7c1a98c851a5e052402584e502fd1c0e70883831c06417470883871c35019e825800500cd1bae3758e11070e36ba375ce110706380c708838b20ba33c236ec883184506560ca8021076e1da236cc6c10fed1b0e0e6831884e315cc13846c1876e1a5a289c1d5221e008447844db89b6144a2e1c01111a113de3e3885a8937252c01088f887b727c443d43359062066c85988f8864b13dc42342a781c6170a08dc221002d001e01883350e121a6c153800702350a56830843509360c941ed8c4d05291a5e25c86dc80af00f4857405383fe02ac833805300ae1ea225dc19709751a560cd845f15711a1e70086eb1b29199e0cb819a8cb31efc4894381871a0e0231dc8cb10bd14e6398845d139503ae395853901d518de11880168bbf177c1488fea867300e40908ee9067118ae5e787ff031d0fae1f783eb1abd183e0eb80110f8240ac4ed8eec82bf075c0088193032e3bb404a815f007a27622f7c041215d179622687188ba70e2c74d808d0ec1102620481b68247151c09145d183721a5c01e8f768b9f24a42054061800a018486945c9845a005a2ddc1790335164e1f6817d000511f6476906280d70ffc0258ea508fa01aa026c4ad045201343b74575895a08a4025817e8a5f10d42be42fd8e06225a176c3ef04123a3c00140bb81161b0c343875f05fa02ec176852e8a7b0e9c1b24539889a17947fb89c88a6f1844306859f06fe13fa1bac1b302be0dd2094cd73025235bc1c38d6a83f318d431d8539227500ce019906503f1144632f8f428a1b243455a44bb82aa0cb40cd43898a8e1524576419b8336144212dc68d0e3e3d920cdc19b0a6e27ba0cdc4bb126a0084477819b13c2074412d89ed22561bec3a586510712106c30489e913ca04d41a585b913c62e9c4f5425b833627841c484bb126a008447786530c120ec44f2419b897624d412d819a871312ec49a838913d2106c2864389897624d41c48511026a16e402f815103be27843b885ab13e10e2625d8935026a017c01088ef06860d2c4f2815103be278475887710df61a4439285b707120e8229bc5a50a23279c25d89350842143616289ee8977109c4f78423097504f609e8578897716944f3448f8abe1bec3488725211a03da1c4c38913c5096e15e825a887f148418083338c3a1e12130c09319e60ccc111826104c633ea1d1c0211ce10e76282824085a3259c4af839d12b90a9e01a8bed1f5109360ea82d083f300cc0fc417f805a2f120b4c169027b04f405581ff00260d7c1268f3b138e05fa126c13d037618dc009835308220d7c05581ff049a202c6528c3d17322ff452184c70a6e12b420f879c849b04f400980ab03fe271a0bfcbe5172d04f609e816986ba004a09ec01b06be004a00dc011097204f4063849f184a004c1a9905d21263cec0bf8041237e16ac2d283f70746311c5ec853d081a15d43d0850d00360a9c156898e827b12e4008824d055a0b0c0098353212608cc0b48575091e1a543cd85af17b21444287833d07ee04f400d416986a612e41dc813b175a21642d58168849b12e425d85ab0c26183c30581970026424c1a081b700161ee41268ca5087e0cb44e944bb897200440098353209e424c25d813b17b21434288850f0aea1b640db81550b5e0cf41fb8513027a329442b447988f232f22c8cdeb195e08a46c445859ac208a4645424d8c5a1ee4144824d03660b7a294cf3b002513966728c7d04523442193c8c30a4e0c9a082c8b111bd0386070810488f3))) (q (q (ReplayFast.packedGroup 6 0x62c160823708d21844612830700b21eec2cf846b1eb501660c5818d01da260c107843708120162183c0fb046e0c1c3fc83b8860f13ec1dc423781f6004411b83b90b2e0c820c8c191101236320c8c03b006e355a09bcd571ab60e0c6b140ff9ea60392039ce6b03ae05440c881b300e503ee07f80fb02ca125c00881d91f9621ac05e80bf0b3e16ac6d4801100420d3c2b240ff892e02f405f801101fa10dc23580cb026e03fc308860d060e167c2d481b7103613640ce449781061ef2225c4c51b790fc6211849a86830edc0b4432b83be2db2044c0891fe1015e0418056864316a4106430f8166066a186c44b230a309a150c29b06810a0e132876e850323d4122427d86c6009211cc7b90501064e0b18192802b002c00a83f0840700dc86881fc83ab074487f407b8f8205843074073802201ec03980b8828f075457182bf028d075610181470472075213bc655047606da11cc5eb15d1080e0a38a9305e207562cf8af6839b14cc2988238828f051c57186d3057a25e20cece5d06c9051e35180e3122a074457a8eb10df61a44574877108be113420d89f715e22bbc0b28321019a0a84549400789c2001a071c0e3028e00840e6819d12a6075453b859f235507561db8a7305e2148c09183b314d906760ce8147039a09dc13e81d507660a0c178872104050a0e75a812310e22d1213ec3b704f9080e1db827d0abd06762cf8021028e073413b8eb104061be43aa819d1261080e75886f90eaa2d3c292820307662d9a13ec525215509de1db81470042429413b859f16f109de1db82478dca2d320e6c147076e2b24328802112d21b0c37d874b039a091c56685551569091e2cf8021217d038e0a381f104ee00841db828301c6091c2ae827d0586032c5d8832a848f3d9c16186c10442142c11ec021076e429485f819d8a4a17ea071c2830426020c0718021076e12f4187823d040e06640ce82471cba3e84171830c861f12f41418213061e0edc24b8f67033a0c1c2cb8660892f0a0c1db855d04fa0b0c01085ed0657396487042838106467c2ab8233064a16241ae8233096e138407182830d82467c2ab862f1fea0c3c24b90cd210e0cac25082df031611ba250c62f0c4e07bc30a87a70919125e1db8ff50042125c0e6919f0a82038c7d0903709421eb41818ba916990b8e1878d9d05de0b8a186c30f221e42942fd8f6b0df61d2c18684270ab63b82186c8bf127d09de5498277061a2ba213bc14705e209dc57b430d876e2bcc0a3802112f2073428e83b315d509de2cf80210d45051e0f88537061a0afc01081470766109413b8b228b27148c8934277876e2cb42a38b31004209dc0e78301162d14de010842704ed0c3659780df15e904e62de855d1d4e0d2c73e8139061a4612296c64d0eee1cd2275c4eb217d071e0cd81c7038a241a287c47f005a2ed2286c6d504650226044871c852b022414a42a581120a920d2c0890349123e04486da8813022420444838112174223ac0890a6d112e04485ce8037022400d419d8112067204fc089013d110e0448996875702241d5443b8112206221bc0890f51086e044821a884b0224454441381121f5a143c089050d0f860448876876b022444043ad81121f8211cc089047105c60448170871f02243f9437f81121f321b0c0890fe90c86044879084eb022413a430d811210ea184c08908e90c1e044843685fb02245d742fb81121cb2176c08907690b96044837e851f022414741b7811206da0d7c089035d0a2680283cb088509fe0448011051e165213dcacd084625ca098c811026109060e8854701aa123c079413183362194098423d840e3d9a0fdcd9704c6387a0dfc089037d07ae7db84f309da1f4c2e141a781120bf4803411f81362afa089c5970b520662074c33d008502e604481d70cd1026e23082f680a720341968666806300c43758e1f002600c43758e1f0112014a018c0311c06026c70f835f197a358405c88a7072617bc68840b986a6382c1be8e1700d24174688409b811200c4701805386be006a018c0250062387c044850f0f3622aa018c413004a08841c8838d1a22386c02980990906358421a8e170062210c65e40318132005c803814302e60f82012c0890442329400b8021000e026c70f802506be07ac1c8883905fa00c2012c025000e026c6cb8ef903f6069c0f583ef047900c61108ca5002e07ec0038d97004a00840a18b13228a0bb40b98179200e20e2003c02503f6088465280170042050c02f81131072047c0d381eb07aa05a401883370e0a1d7c384868b0e0239e4074808b1cb622940038391047e14b405c822581a6115208fc1fb194a0fbc1af81ea82270224652803d0442005c010871881d336d41128d84813708846528017011f00840b4402583f6009401b808e804b02240748b130442329400b8021013607ec0a78d9702261b3c0128839064205e4813819a804b329401e81fb0442005c008814300ea009408381a70f2607aa089c22109521b646cc408f8112044c0748b130442329400b80210136089408f808f0db2049208fc2630d9e387a047cca503fa1adc383835f03f607ac1f7808e822702240748b130442329400b8021013607ec6c18dc1006e12b408f81fd0d6e1a6408981091b6d047e13186cf1b85044e0fd8d83006e088465280170286164c08f81191042) (ReplayFast.packedGroup 6 0x8ec2c7859b03c606da1ecc7d1135a14e422c89a30b420f2c1a6830a84ff13e44c886530fa226ac75886f70ee613b427987710e5617ec13f830b8a720f64818427f89da1384185827e865b1f8c1dc40fb81f64532149c32d032e03620adc54901a6056c07b86910ed6052c2b58649168506fe28a8517037d00d601a8293193a00a4673400b801e002c160913c87c30d7c2bf428b89f60a2a1ecc29d189d07ee0fd8df881cb0394835427184e23672187c0b1061d0f4e001836487431c0c6bf4379807625ea01cc039006e42221b5cdf31bde0e0c6fd4347826a3e8a1a2c5f505c90d06184912106890ba62f28a6508ba2a0a171d1b711d109c617182e8827712e409d816906821a5c010815504e10d062d58e5c854f0edc1138f23054d0c867028d571bca36348aa8d06856f13e4145c65b04ef154c09e403389620994019427588e242844444005a0961adc00285d683b708a4287419383b6064a124c35910a908664e28e70839b073415a41df844213e424c8f430432009201ac035005e00ec63c405b89ba016c13a416b826205ac7db819904923e92079c1d91f960044435819681b303cc50c841b01b103ce06c80f303be109c49e40f381e60af449e40f3884e03663fe8a1f06822874079893d039e10742118a19142e03643b5874b06d63b8206cc321143e0d04079893d083a28642118a1704ee16843fe834713ae16f450e864f0ad613842ce80d90ee2281415b828a864309dc1a08a1d0a8e24ba145c0830b7a43e47398ca484ef287c1908341143a23cc50f80f3127a107450c85bd0846285c3fe806504ee285406a845505120a2a13bc0f3127a01941a08a1d143e107450c85bd0846285c0e787fd223a43d44fc83bb07961ce450d89f30d4a157413b8a2086d70a242de828b8b3a0362144c48909160aca06cc44901b20a241e5834d053903ce50f8341143a0dac50280f3051628621b5c2c9143d0d061a082bf143d0d061a083b114290d061a083478586287a1a0c3b711e60354502865313ae455c49e81df1432287c145c41505150c8616189d68517169450b41df940a0a2c5028341143e077c1904341940a172c1a0864d004223cc0e883190dee1dcc6d88fcf0842285c18584e121ed0c2e2d885cc851700844798075010a017c09a830b142a45e47f6834b143e18d446c802111e607441858a150ca60c6437d8691026a141c37f8421019a27cc50b83af051616e42be41df826a1ff40a88eed03be28143b8844906d6285c43a83470842179c74583d3143e213c1bf436b826a11247d185ab01b10d0650f864d004223cc0e883190df61c943a583430696285418583a10d8e017c21083670892285c77685ab10fe0362190ca1d01e704d401088f30cf60d0c0799179142903ce5e887270dfa03ca185c1d101aa182474c86030c321a3450f871f1f9219ea17dce050ac637fa176c887084210545ab42a985520f941f78ccc855332341f18c9084731d0c3a486e90a760b640cf80f8833b0d9425e819c841f13e40c1c341080104a61db823880070edc00180c6804f0fac1f68d5680070d4c1db801307620d641ad82a90ac242847da82fb08a6000c110850d0aa63d0c6318e61002605cc062802707fa369c000812907be16b4627837903063c6c37882ed1366083c1858d430c722622185cba11a8d083e0a484b5193a327c5d98ca08307086c18581490c761102001c2a906b60d641a983b1076e0bec2298fb50026369c8508001161205cc166907f06421b542a98c63018a009c0c18975027e3a4c09483df00062054107886f088104a661388db217d000e1ef900507ea0cdc1bc81290e121a6c0014183859a04fc749891f0d3a40141fa8379030622842138a5086431c4416642fb85520d6c1ac835307620edc24f8013055e0b0462391191ce620d488a8ca51332124c42b90391cb10bb678d81291b4a0524086836a859f196c09e42a986820d642004207829205fa001c0030242052410342398002031a10fc02d21b9083e10d89b4840f04241ec420588423c1a101c79d04aa0fa46ee41f1899636620d2c981001e2fc207dc26f03e2081a02cc4b10212080a000c05901f616ac1908001002e069479d821e834b08148df8fc700b2000400b83210b5616a42cf859700223d3416682a9041e18540d287db09a60672107c2051f8e167c00085ab01f6195c107421b9a82358c1318d54840b016400083210b56167c07d8f4d0c2218340c6818b093e0b3410287110ac9081611c821a80030c842d580fb0a523e74157850903ae050c19085ab00b205cc1028611237e1eac7e583091b5200045e78e2909263c3462342059f3a14240eb8143064216ac0b982ed22763f1c3d583e1105a000672c8205059e364c6fa8e191bce00046e942cf9cb20f9c17d8d411b1636141678d8887cf358c6fd8ded1bb20b3e1f382cf153d0bee25882fb1aa635540008d4e85f7042c10142059b2a385470e8dd51bee08146f442ed864203ec157805903ae167c2d58f9d03161834176848305f64334828834f9cb2214a190c07b0642184c0cb43218b3e0c1e40688d284e3167c469405980b2184c0cb805901f616ac29440598b56016211bc7d5083a109c59b405980b208dc18382710ff10c1e02c8fc70b3e03ec160820fa37e18141dc4059858211ac02c859f101a42fa02cc0fb0c1a)) (q (ReplayFast.packedGroup 6 0x2eb414388ab06ca049c0f3902302e20d4420387ce83cf020c1db87eb0c26079c5d6801103f240dc14f41f9876e1fac305861303f20dfc00086c1004216ac120417182ba05c2120c257217d08763f585d501061b041db80ef0002184c22185ab1e520aec110822f043a12ec6c58cb11b723cec75185e9091a0cc46f7421d9e0e10841384115822a12320c4c21d1592062420a8ace843b169456d90eb03130a2410e8ac90b3e062210ec2890002090412e896f05120084487819b043a119456a8abb051a16f41d491970e9214ec490805f06564502146c19b04ba25bc010890f0512087455d846515aa09040e9813508220d0c1528fed158508760cd824104ba25bc010890f018e0874687424185120004120428984ba25bc56e82890892118422c844f03362b241758ad4851309744b78771057a2ab212ec14320ea108c2d28ac8848343ec0cd421d861e02bc55d418586e60612101c41904050616564816586e62b342908ab482a3138c14683190c3e1dda07dc0fb000246dc22e815101f611241748165235e0614543821d12b6109c2d28090843b0bac53f841b041e02420c2c18512b60bac53f841b058a02420c2c90102861fa40a18a5d10820f2c2de90f5048229ba0a8c0fb00420b8c174845d105e256c213884101220f2c627834d05120a7207dc9df0b5620fa004c44922b200240a884651482108407d809082a3066c52590030e8a1a840a888f9001228f4231917b14710546004819b03920edc52381511496037c51b8549117105462328a4101de0fc2004c449001223e40108f7b22b10026004846e81f7108c07d400981de11c40cd8335018e0024325859d012103ee164894a801328f41ef80ef148a055c0e48813102e11240c0847b0e8e1d0c3a287490e661cdc38d853b01ee03d42db80cd0342034406980cf1d0228fc51b855d01f60d9c73e81510732061408580090e120c7c7ac83b1148d06161a1818482a30d0c1b3844902a20616218861b080a0d2c52141518a3628f4409881702160ec402f877f025e045a07dc1c908f61d1438d87430e6e055c0c083df085e0e541cb810b095e198a047c4270121010e8ce85c0802b39f487883ae802744741dc400b82be01f488c81d702a2002c1628f77001a00541578013204203a4021833f011e061412e821d092a03ec24985fe830b3ddc7148e5b10a5004e03e911903ae054400582c51eee003400a82af004201040098789030a0004236917b1c520d3a0c2c07d2232061422482bd058a119c235877105f2074c18b841b16762c7c1858b42862f074c58c8b3316720c2e2ed852711cd0be68748aae830b01f415e9119058a00840c2891c802b004400a42f786c20092175c165068d099e13385ba85b32a2c54b82e715190a961b48157054a1d6421986190e761c8c1cf42a58c2e1874873919680670e2c019428989220a220d3c9b7034d09760d882a4843f008417541a583620b62031c3f7034900ee01d821e80c3018c03040bb84ba02ea175c1ab09050b660b0837484ff004417c423b861e244405a88f68407094455e41c1840638ea0c9c1c122a1024652480910326264c54489dd04762a141db88ff0c42400c0cf85b30e8908ee0c98a890122277452482f51c9229a20c9c09113ba2924534845f09de296c15e89590b56108c53a409183260244534823b150a292429382bd12b2073c180861d11cd093632286e284773ed40c9c001151229a43728a5a81230004544401b847626b40c989910036036481882f6803708ec4d6819313220c2c00d81931d6a264200dc091046a064c4c882ff003626a411d89ad0c86112429c8459134609341cd85471d0e3dbc495856d0bb20f2c4c289a505ce405437d86f30e4a1ba435682d90806067c1d2424d847626b400d89a9079e064c4c8823b135a0c2c00d89a10766239411d89ad032626444d48643202a446c45a86f481230bac04883d9032609344c8801b1352181c4d091270a9209fa175c01b135208ec4d683cf032609344c8801b13520bac4d08547075a4542175c0a7032609344c8823b135a006c4d48f5312ee259417886cb062e261437a875320362efc4d3419392ca08ec4d6801b13520f8c4728e9f01b2148c0c9898505d617747a584490e5214e20c9c965047626b400d89a907c6239474f80d9066611240c9433392ca08ec4d6801b13520f8c47281d30a460ccc2c943e38576037c4a8823b135a006c4d4896512ee1dd43b28ecb0766268406e8e9d055625fa1ecc23b135a006c4d483cf8a4625921d6c23b135a0c2e178896484ff3d4c4bb423b8b3e078e2d585fa83a3109439f401b83a2006c27c85fb0e560aac2d5897f04fe13e44d585b50c9613841db88e503a611ec29f87468037078c4a881d1076e23940e983b113420afc15589ab0e5617ec4bf864b0b5609fc23d87430e923b2c29d915d1d3225dc02f801b0a21078e15d81d193223ac437d874b0ca60edc47281d103c61cac2fd823b08f609fe3e8853907960d342d6830a8477078c2fd87d110a209fc0f1872b0cae1f442bc86570a6614c430583ac83c7264475886fb0e96078c39f859d13223ac437d874b03c61cfc11d8449206214e41e781650fa21f0c32d827f0af22f6414f423b8df61d2c4c88653076e23940e8847a83c7264432983b711ca07443e881e307b211ea0f1c5bd0cb6) (ReplayFast.packedGroup 6 0x10e156800581d2175431b8011096e0b34052800500860a9c0d887bb210503a6052800501d213c425b85d50d0a0f7c31b800d0b5609fc098848d06aa0fdc3b140e9896e1754342907902760b3433686aa800b001400685d50276031c4068e70800b0f7c31b805d001a175409d80e910020b34110822f0b56031c002814187f2014a002c13b001a031c40685d5096e05044d983590009050602990af02c503a631b800d018e03a208ac011096e16640cc84d1099e16ac15d800d0baa04ec78f834d048a26cc00b811500a62e7472c83db1e4d01c600884b70aca23d40a081130b2e01c20a0c4b70b5e417c113888f081d01c626884cd08ee01c208ac1a9208e200a02ec3590baa078c00885d5096e017482f830d082d017625b85d5022a460402e83df001a036439586e7079610b40528141059a0884343414186c6003406c842d0baa12dc15d8f2310f6247a08ac05d06ba0fea02ec011001a175425b89b308e21cac1a683cd081a06c474484471e2e0fe41ef85d5027612dc1b180a509fe088472c800583220f1c5f58e051aae0014659401586060e242968828801b00341ac879f032e175409d84b7000220344d981dc801b00442ea813b096e1384053816509f608c411782bb00020d741ac800d0892062c4d9801507663fd41698171061a43d420683df042218b40dc832d05be38a472c848d03123c6c45e815b05b100560b28001096e175400689b306b208bc27d813b0772004405e80bf0c6200548cf81ef20f100560a08e59074500361ac835d02ca0aec117823109f600442ea84b7237e1eac02e800d077207647e5886a801b1eac110801102760ecc7fa800d215e0ebc00a820d1cb22232006c0010276003412586791cb204540138f1b0c7606f4285838d1339059605285d5233a12dc79190ef09fe0d8c1ac8011027605940ec80bd017e467c0d2829702d105962ea919d096e43bc27f835902760ee40d5816508ea06344d98833069a119c75c8e7d02d3127431586aa82cb00448df91af00860b320a9c79d1aa900e601c8d4281eb088c5d083e9038103761fa829481af03d45bc859f16ee035c51380dd125a06246d682bd165a0bbc326910d0df61d2c0a980dd125a035c3b48a2682a7117c03940d781ae03d612380f48297074c0a940f581ea2cb20a3c13522f103d615f8b77057a0a1206ec18901ea049c03980211372038c0e7800116f20dcc1d9864508ba11ec5b28e1d0e86152c06e846d1d96068c13c8b0d046a2efa07ac0f5165a008415f90a481eb00843c680f5004226e40088425084e2dda07aca2701362de206bc00116f1030640f85e880e72ad44578073169a035c06c80c116a203d4010801b03a2226207ac073169a2ad406b8923031e03d400382c10bf503d606c80c116a2193c003865501ea2c5c67187831eea2d140a3813905961cfa07ac2c7000d035e07a8b1700e62d3455a80010c022d42039cab502963ed458b83b71246001c27d800107622d444038b450c8e0bc422480d50c123de402f80a700e617ec15b81470a96035c0ff823282970edc4918ab501b2063c0e280f5162e338c18886fb0d2203dc06a83b1168903d615d800680a301d403e81ac800f06fc00b800700a2052c2cf8b171d621bec3488c9902ca248c0b48cbf01ea099455a4165876e049c0b28b4c82970afc028400780a2001c15f8b16800f29840df801b00ca248c1db8b4d01c6036c37c8755039a001c0a541cd94c206fc00d806512460edc5a680db0de63b2c07181ff1ea20ecc5a241bf858a01420a8c2b50ade0732028c151076e248c5a78a6107622d1432580d500a20d8c0df405194c200940f3805106b6005c46c82ec83cf29840a883b712460ec45a280d5169e192c0dfc1bf00ca006c15e8b1703aa0bb409a8c47031d06fe5a7864b07622d141db89230bf60af43048b1682a32d3c5a6864914c217ec010892303a606fc0a88b16837f0af42fd416582ca32fa0d5c1b31ccd009e1f580271c0105d60ba86a6800b12c40a48005212d058e14c838105f5023e0b1808f2159058e0478a73058a1084048408f8b562a1c0c4808f14b23eac0b1408f811e024415e90c682c717ac533408f8b562a1c322808f11fa074c0c48a67020a03ec059824d0e8a1b343a9816304d640047b4823515022efc5274163857e3eaa047c16314b207843cc831b0cba023a0b1ca6701f61dc2087c1f704123d746b840a586ba0edc08780c70149043e7da810f0ae6058c27d84f904920b32087c57302c606ac8df82c509f63a240a6813509da0ec441a885706ba214c41b810f07ea1f220d5cc4703ae01ec184807b076e3f0a0b1c80d1cb206ac81c8bcf076e0044063816303d506ae72c880d0a9a145c0d584fb076e15dc0db849f0f7106ae4068e59012e0edc0d5824b018d06ae1b18e8d101a0edc0d587ab018d06ae2248e8d03563ecc72c81bf0a9a203427d821f0ec21c440b8c771046d043e41b83ef09e9029600884fb0baa04ec0b880010cae2034029860d05ca044c2d5859706c60a3c2378009021e10d403c80a4821f175426d88370a32043a0b8c4b70baa04ec02989b30aee15c421d83df021e36346ab8d070376389456b8e04821f04ec406810d1a82362c6cc8d931b1233942578391021e05e419c413b82d2049e36087eb0c160b743098001043a020c1db83b30276)))) (q (q (ReplayFast.packedGroup 6 0x427c04a8e3504ea04020cad0b7197d004600889da800f001c45e4193800e4212009c0070025063e003823a831700441504187800e071a0c2c011050100c6003803082f7001c19a40b9802202e2055c007015505c6003865881cf0044073416f800e238a0b5c007093d05a6003877a82cb00443e14163800e1efa0aec0070ef1056e003903c82a30044159414180220a6a062c007018904fe00388f8825f001c47d4127800e2382091c007120d047e0038904822b001c4814113800e242a086c007124d040600383b881fb001c48d40f5800e2422079cfef1d4103c656c844481df001c85740ed8022054205bc1cb1e36019421380b7158a2a5454c82010d19038e09d80a500221ed2070cc471e35037e27d80cb82762c22063c007018d0326133817b1d69030600385ee816f10a446a40b583a63f7474c409f82763e0a027c04f0e29020e26284c71b8d016e1ea89c309ce1d6c3ae87070d720cdc7f28d8c80431e3c4ca8dbc802b00bc19b4007824e00547728006802b001c2cf8021013e0b3400285970b56032c02d8015010602d407e810102ba02dc25384131b52171c09f85e7036e0e3c308843d02c6211406040b7800e167c010809f059a16ac49940b5800e167c0108306813f0aec04f84fd09c2016c01083b7221e02d411e90a30eda429205ac5ab000d008e2928022813f020c1198007024e00842d5859f1eb6020c00a83b31d0e1ebc003859f0b5607b477281270442016c00a826f0426038c08985f1040a0dac2f4405d931a0092003c05d00b6005404180ef013e001c05a81e101be02dc291813b055638146cc8cbf01c212cc75182171b8502de02e83b7011e02d40f0805b0106038405b80df0556085a05bc005004902d6003809f00b602d417a900308c21d1427787530192129205ac021221e0edc05a8a0f01b20c042a380f4816b0bc40768eb4800f016c01080b5016e001c4a48427146a108c2d28a2a816f0edc05b8b40800f016c05a8021000e13dc466899e800f02d404f805d0846109c1d9800708be0c5427785471651001e5b085a5000d02d604f82bf00b6008405a8949084e28d205ac0df00420edc05a80f1139d02d606f82bf016a109c57d8549062a2d8205ac2bf0169027e02d8021033603cc4b9811f15620afc04f40f380ba016c0cd90030e9e1bf43b387490eaa03cc552819b20061d3c37e876703920edc0c483010a8e0432079c3b70312020c01082bf0276093c793852122b6159a02ec2bb00b903c6010897d0a920c5400d40b580420edc5c48427139d027e2138ade80bb016c02e80b501e2008488780f3013e045408fc823157d0456177812303e60ecc5a3409f80b60084887805d016a03c40798949084e28d404f877081e703cc0cd80d905e211740c940f388c20bcc0c940f1876e03c4010910f10e611ec89387450c3a151c3a980f301ea0ca4086c3b3154d03d61d98a0681e70ecc59440b580ba08841db818900b6008405b8a0f1682266c17a900308c21d1458e86a10d9a1c6c05a839904da061c5d040b7876e062405b82f11d6a1184076c45d01b102de1db8a33016e07cc5af40c9876e0c9a04fc5a510e901761db805d013e109c12885a50846061204fc3b70042027c0c440bf823e2a9204fc2c30179016e1db805b013e000402e81050586109c10140bd9e3614846d5409f8276016c0b980150106366465f8e0509660db46b1407b8ee22ac202dc0050442076400a8083092e03f405f80bd004a016c1b2406f9b2208a465b4015802a16ac25e8353024e020c0108e5d21062034033c07b217d005625e8127002a39742bd8052802b049c04180151bf63554437805c802b0f7c1a9812706ba020c01083b701de050408080150636189432e90f9139a1cac738852504361e2c65f8d99029204940334015824e050408080fd07ee0cf41a98083004201bc00a85a50d55005600884bd002a0d3405e816a80df0fe40108097019203cc8df824b1eae44441bb821500de027c16640e98dd642d2061ccbf0292358a05bc3b7031228cc1778b4080f744d42c0407189f60f4a02ec021032a006a021c06514790056186833d0c61003607688d6800b003425b85d5014a00141608475044e16bc1fc83df09fe0af4010813b002a031c00584d5031619841a2903d05b500560a1844100f62034190819b021a35040bc8ce4801b0014010813b00a6057c0634005802a16ac052835d0086175400282bb233a017400a800d027601c469380c3016e03a406f8b9d0d5503a60638d26816f0fec8bd80b702221b72061c5d5000a0aec25b919d118a1a1400a8f1f022a06c40d4862280e300542ea80050576231426884cf233a12dc34280711e3e045412281b10afa0b6a038c13b00e1010e2ea80050576467446284b70d0a01741b1801507be003409d83f507f20d34021807182061aaa021c9cd05761d34238917b0276010c7388525179e370c6cc8e051ac603d465f404384c2024c09785c519e6043471284bf044605ba00ac0050baa0aec03880a5233900161ac8005002200342ea84b709c2443c2b290a30dce0b3427d822f214a010c00a83b91fea0c0c2a486a2802b4294851910f0766030c181861f0029010e82f830c800b175402e8011001a04ec074800509f608bc08180430b3216ac192851706ba0d6433083b502c60fd42388e5f0819) (q (ReplayFast.packedGroup 6 0x441d88021005200d409d8da7038e18fc0e682210ac22acc07a8199157e03540ea809b00d6174c6c8406b8996341c3148dfe80530d4c1af802b005212a402b826f044215841d8809d00d601f463e409d9a12363c1328c0d0d5e1acc73c875f047e1e146e88e871c0d01f6254822117ea1d7435c806b08fe3392035c4c500f900a602b828b0056088409d8561197e344c7068d990052131402584ad0e2601345fa80b30eae1d6c332868306922e940a1870c80af00ac110813b0ac2008402b806b06a638346cc84ad17ea1d7435c80f280d701ac010802b013a1314050809f1a11028601584c50442158404f8e07071618a46c7409f89f6143204ec02b0952015c01082210ac2139c1a987570cca01f463e8d09209a012c1a48d0d07fa018a03ec2210952139c3ae86b90eb61a0c6068d8f1932012c16a8d4080eb131c225406b804213ec1d88233038201ac09e82531316442a035c13b00ae008427d83530762228c11980cb0cb613ac1608e71138a09140724057804213ec3d74027804e01ca010c35f07620d6c02b802b044204ec2b0822d063a224c3f7802080af0d6c161808509f6032c09d8f1b00f2168c3f28e70805b1bec37987251d963e147548f50805700ac03a806b09f604ec038808500ae060c0168f1a805701ac001835f005501d627d813b03f501ae03e806b00ea13ec046c221137901ae03a806b09f601f415d835f010300441a987710892226c00d8f1b109a108c2de90f900e501f627d809e80eb0ec427d813b00fa01d4743802c80fb13ec68884fb00fa0e4404083531c05020627d807d0726386c27d807d07221bac701837d05820b0c73880df081501f627d813b1c3d01ae03580d900fa13ec110813b0ac2387c6888e110a060f5c6cb407d876213ec1b38e8700ea2acc03e8b87151e06b40e680be80fb1c7c3a1900301c62afa035c07d09f6088409d86eb035639540748d3d06a6023418780291b66393c0f28081020e3e0c4d8806b07fa0b5c72b407d876213ec743807d035a02ac7aa9167039a06cc7d281311bf101f61d88e8700ea0d9c27d807d1a22022e0cd81c901620454089865308be3ff45c3407d87623a1c03a807d057605ba03ac4fb027639d2015c4fb014e00ac65e402d8dd6387a015c4fb1bf20d94110813b00560574060867f0d6201d40be86eb005a378412a81f480eb031c7da816902c2057409484fb102a0704170402b89f604ec03e815d041e0b041108075029200ac0d1407d89f6344203ac07502a63c6a03acd1101820e82036c1790d321a2448c811880930e2c26f401388720eac8bf81ae802301b458f91a500da2c7c8d1804900263bb407e801100da2c7c32583b1162a035409a911901b201d4057814a80eb11247d183dc802703f400885ad00da01241d88b1503a6017c1ad807d1d3216ac29d858716421d240a0818f1f350046024801100262b8458e864f01fa074c0368b1f0b0e469409a911901b204041a5809d1b6239f42dc847b07760d9c58d87f10e8501b616280498036108c039801b084e169458f401381fa074c18280d300da006c0098693009203e40a2869e802701b407e8b1d12aa004c3938074809301b400d80fd112a224458e842300e623042a480d30c9e074c36b86931dce13242f180f901160124014859d164202843a18765200640b45ee825f02b219aa050c06d01fa2c744aa80130e3e01d65e88b15069601d2036c143163a152407e80d304de193c0e98891112a028402f81010152027423d814b184219043a18faf1f2e12a476586e91dce1324263804900d902a60eb8c4722323bb40998587000a0b2c17b8a528143004c58e80fd03a6089433b8449162a057c04ec0d910e60f7422d81dd00e6077c2c340138686027405080130201028604e801122320b142c3409d868601d600d8b1d0a9203f40e988c112aa108c2de8073048a167459083850b262a92009c143163a03f400985cb028e2c6420a807300ea167443940758a92034c32781d308f611540a58c210c823e5c0ec40138286036407e80d3060a2c7432781d31122225458f8587234a04d400985b915fa2c6c1ee8ebd232e055c22a814b0e8619d4014804b015204ac08b406d8a0a022c014806d022e19f43408e79090e02ec2ef839c802301f403a8b1d00be03f40a680b9029a053c58e864f00be03f40e98891112a0364008810703c6079c24782fd02ce2c6c1ee8b01108a465c76e8455044a17843be80ad0152034439e82388023027403e8b1d0022028424780e70201028602f80fd02da0f7422a822501aa2b8458a835b1cf9027658e80fd06ce07840f380110142027424741e781b205340a78b1d0c9e017c0f1848f05fa059c58d84511601078e06c80fd019a06cc22a844908b621cc1ee83d100e507860a6807d00ea017c05cc0b9019a1154224815e815f02bc55241df869621a2028c051113507762ce807283770fbc0dd41d989523c020e8c15b1fe506f632d81bc801b157400641cf897a46020e6c13b2175071e09d89ba838304ec85041bf827612620dec13b03bd063e2fb8384821b063c06c8abd015e04320d6c13b0a2106ae669835f01d106a632d813b0572077a021c01b008603d201dc2bd002d00e61bc803b0071069600080c6824b012c0928206810f021c6a041a3974a382a0ccc1f11c09065e09d83b106ca) (ReplayFast.packedGroup 6 0x396404b8ff10436002c00480250a4e006c010814904c63262012c03b1cb2025c7f880090016010410d804b19320524012404b8012002c020826300420092005c13b101a031c09d880d1cb2025c02581d70016028a025c13b1cb2462c4064049801e006a020c13b0002031c4064025804a149400d403f801e168a01ec57d01fd000e001808e806b000c101403180060622015c0030209009600189ce802704ec03c85a3004a17240a7814d0026124c23e4025800604ec2d1844900f2002400280250056062429080350062066c0008105057601ea01ac0030276002403c802b031214840028025006a00042cf819b007e29040bd803c807f021485f403d8376336201ac003020a021413d403187be021c4a7817907c100ae0818e5a801f003c09d8008801f00c401f905d007a003c6a08cd919160e2c1418d5b0d5e0d4c1be86651ab241346ae400f8062261c007803f06ba417401e84a9008200ac01a838b00920134028837d1972012c0a4822902fd01461c58051196e012c103404d9b2612146c840498a36099472d8d930a5e364201ac51b101a00d2015c03120ba00ac0188987001e0e2c1a98e09090a381a020c00300620fe401f905d007a12a408583e501ae14941a980411b1e34243628df080830f94085803500d232643628cb0806b31f401a8ce4807b0d7401885f31a221bac1be8e17007e35840348cbc80630d7402480410a360d4c1af804d007a32f46b08d9700620494705403d809201041af835313020fdc1ef84a9007a363c65a8d591c1208a40a4811c807b0124020835f13020fdc1ef851b009a00f464c8d951a82364c085904d07fe1c3c226866f078901360ad8e58807b146c024835f01820654053803d1ebe15d402683c9070e072c12d8fda8093146c029403d86be32ec4028574806b05242ba402b86a63422013c00320f500864378d54803f000c08040098012358c00f8e051b32007465f83ef0b15007e010801d1b320d7470f8cbf03b6007a010c01d0185007e1a98e0c803b0d7c6b1801f1c0a0fbc00e401f86be050c6b18d991c0a0fbc02a8dec803b005c11085008013001470f400380060d7c1d8802b00be007c00e813b00f220340104003803a04ec40680090cbe000c0138029807a28f2013c003004e00d4004865b0cbe012400f801d027600943c584e5055e014426b802880a300c41c5806e809308641664009806a07040658003004e06dc1a9804900a2015c51e8003003e007409d803d01f616347da800880af153c0658003004a423c36f8e7102ca019a028c049006a009c1a980cb0006007415e8fcf00a228f40408ab70352139420d810c80a30af40248035019607040db85510a9e09dc001801d027600f4012878b09ca423c1c58c47011605ba024c01d007704ec406403586ba009e01384f9004e0adc0df865b0276000c00f801d00f204f407685410aa215340a8836506863c64012812f14be0b8c53581d31175009e09d8003003e007403c83b1004e04bc51e809114be03543258035123e46cc008911909460362013c005004a009c00280030276007c00e807906ca0ec42fc83f50525009e00280030276007c00e807906ca3c640e687dd0382009c2fd9119003e11cc2388eed01e100d615e8003123e00140d6805c8057000c01d401f8762007c00e802900560af401a844908be01440cd4035858a1dc45538123155e0354325814b061e3b3c3e0402b803e00a4001802b006a00f607d9158806b00d415881bc806b000c01582cd003e3c9c00b8029014a007409d878b09ca0e4410c897480570294001801f06ce0afc15581ad0056109c168894a8057001c04880b712e100a600180290036010c2138021057e2af2014c2bd058a00440108abd08421dc402f841b00e6112455b815f026a3bb47d186948043004407a80b51565007e00f801d02a9007e1d88e86803b00740018088803b02941e98029004205ac0ae802b003a00d440f82cf006a05a404a815d000604a409d81cf05b622cc31d801f00ca0964738403582ba000c09d820f1e4e247c82e80fb0d7900ae001813b030639640128f2680533ed4063402187a641740af80c6803f05c40b1811f05ce048a00ec2730007007c0018021003a13ec0ce4021803e0074107812909f6032c0e0813b007a000c03b80ef005214ac0108111113e025c72c84ea8043007427d8085041e032c0104029803e0214063801d041e13ec06591bf004342642b2401d80420f7c00e801f005613ec110813b0ac2000c1af807f0322025c11680751cb2016a00ec01d00423fc400f4021803e031c014801f00420ec4001801f09f6032c8df8411188e1eac7da8041038203bc7b7801f0082083c27d81c102ba07447aa80ea805300841f9801f0052063402084fb0196000c20580c505820d02014c01f025213ec0018196804301c400fc4fb004208cc02b894d00520a2c0e681ad02760ec400f831d00f2168c0728e8708923d540668771155e048c558900f0842066c2338862803f0ec40108057051613ec0e681ad0276004400f8e871eaa396c0dc8abf01c2026c06c401f89f6015c0d6801105fe00840148035038e18fc0158221027615840358893204e231c3a0872f06261c0438487050902130c26086f30e161ae43af86ad08fe04ec2b08d9119ca366402485db003d01ae27d8057035a))) (q (q (ReplayFast.packedGroup 5 0x4fc0c3819b22561bec3488921147900461b1802700460aec1ad835f122e002c0088031027600742908013018e00046d5401386be004a008c0270046002c08786af0d761994116801100361b4401d808d006a00bc06d802b083e00b201dc00b045a009c368808d1bfa013c6dd4035804e1b44005822d032202341ab8dba805f1b446fe820b1b7500ae04184e8804f0884013800b0062046c0a7802100be0abc162802503361e8437b86bf0dc209f4018822103fe1e041158ad1025a2a62013c2bd0235008e09d8027004500a60058028804f167c0058f26804b002c0188001004a04ec05e8008804b00140058031027600240008019027600240a18173001635846f580591b2d008e01580088043009c2cf80250042002c2108aa88043002c5578027002204ec010846500450086013801102760084011c001018e00fa010c0210046138c013844908d6144c89f85490326004409d800b007600f454640278276002c01380088047002c51d401f838a070c0264019806a138c015401580360036010800b009a074c006897310c210fa006c001009a007c017800d0a4214944b9819b12da16fc4ae801512e2015c1b883a71ce242fc2d38184802b167432a81390b010036017804d018e0c3c00f813b0032008c0cd895d08be15643a2871b07320e5c19783671cfa00341a5835b01d2024c255896b002a1c2435c876f19e5008e026802308be0102011c01f0276250c01184492062115c49f859d128e012c1dd8e8b036201443e78d2b074e0cec19e818b1055014600f802302760cbc4ff83a7083610344a0404b827634e41e5882a8047013400c89370f660e6c0e9864f1e66008c347864102961d1c3a2861f0a8a150c0d080cf01a23a04399871b07320e5c255836700a239f41a1834b080a2502017c04d061e074c327844d174e1d0c3a287490e6e1c6c29d875500a6066c3d987b70a4a008c347856901ee0e64255802f0c3a15142a1819f019e0344025843080a701345d387450e360c3c2268c170c9e055c0c080530a4214944b9895d0b3e25c402b836700aa0e5202bc525003e39f41a5909480ab147c5d387430e6e11341c18f8d085d014e026830f089a10ac063813b1a760a8c237404d8016049a020c64f03a63ccc3208f5901661a3c3a387430e8a3ebc30f861d0a8e15142a1814b0e6e1b3438d819f019e0344740839707320c8c255804d00a210c41b785350e2e19cc02086a90522160a028c32300960dbc29a870b0ce61c0435483c1066d01360f281e904d1012e1e18701066e0efc1de8ef280831b2435c824308fe09a201dc00f00f100960058aae804300c4005c13b0076) (ReplayFast.packedGroup 4 0xaec15e8022800304ec00280090962002c00980030b22006c01b810903fa1adc34c8001018e00740b9817712e9000600580090962006c01b81fd0d6e1a6400185910212207c018800d09ca099c0da80110d8a00043cf847907de0f9400c8cb319720d4c89a8062803b031c0b986710241006e00185848027003401182bd0051003609d8009002608840018039212e1adc383800d0036007c00e8e910706392c00982210006324c64780dd05522e8200fc01b0006004c659401b801a088400180130586006c002801f034a1b44375809917420f7c613853d06f5007e001801b0442004c01c90970d6e1c1c2588c0f0036162c1ef82c3001a088400180130072425c35b87070e820694613813b000a0d943c38136803b1adc383838d1d21006e160801b0292013400680a70442000c0098039212e1adc34184b105aa01140238061003e37bc6168174801b08840018013027600344638cb1003a222c001879718ed00761108003096232346608c8102122b9c0bc86c5195600cc1f682a9199614bc667400d8442000c0098039212e1adc38384b1001a303c3cb8cd8801b088400180130072425c35b82c10016006c0a4800d1a0e01b46f7401b9aae004e16082c30016003c78d4011829206d2001c02700be245c00882c1057a000c0058021004a)) (q (ReplayFast.packedGroup 3 0xaec0018017003a019400a4005857e00060028011001600c40108001001200940cd800d09c6208c55e400d802200a2004c0110016002400e82c5001a003c0214009802204ec004800b0042245c012802b034e066c064801a80230b04002800b0276007c01582c30012000425490bf0b5600b46d5822d06b617f400883f5004d004601580190046004c3ca8010801b003448b82b105861fb2016c01d07be0524024802d1e42042401140018002365a016c0011b1900ae0008d40804f00046ca40238002362200fc0011b1500760008c988037000467240198002360a009c0011b1d00460008d92801b0b0c16280228007) (ReplayFast.packedGroup 0 0x1057a002c0018005000d000e00082bd0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24167 : (runProg 6 (evenMask 217) (s24167,get4 s24167 0) p24167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  intro h24 h44 h48 h86 h88 h90 h92 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u92 (R u90 Z1318 90) 92) 122)
  have u94 := (R u122 (R u92 (R u90 Z1327 90) 92) 122)
  have u82 := (R u122 (R u92 (R u90 Z1329 90) 92) 122)
  have u74 := (R u122 (R u92 (R u90 Z1330 90) 92) 122)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s24167 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4160,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,Z5136,Z922,Z922⟩,⟨(R u44 Z2193 44),(R (R Z6182 u82 82) u89 89),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3199 u58 58),(R (R Z7527 u24 24) u88 88),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u100 Z185 100),Z4470,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1174,Z5304,Z1174,Z1174⟩,⟨(R u49 Z2514 49),Z6721,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3353⟩,⟨⟨(R u104 Z394 104),Z4783,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6940,Z2700,Z2700⟩,Z3632⟩,⟨⟨Z693,Z4984,Z693,Z693⟩,⟨Z1929,Z5860,Z1929,Z1929⟩,⟨(R u49 Z2932 49),(R Z7173 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4206,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R Z5164 u102 102),Z970,Z970⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6314,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7582 u89 89) u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4536,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1364 u28 28),(R Z5361 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u113 Z2537 113),(R Z6762 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3452⟩,⟨⟨(R Z484 u26 26),Z4858,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5724 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2767,Z6992,Z2767,Z2767⟩,Z3682⟩,⟨⟨(R u15 Z735 15),(R Z5021 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1999 u40 40) u47 47),Z5994,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u122 Z3005 122),(R (R Z7245 u82 82) u94 94),(R u122 Z3005 122),(R u122 Z3005 122)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1048,(R Z5201 u86 86),Z1048,Z1048⟩,⟨Z2343,(R (R Z6394 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u63 Z3265 63),Z7733,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4648,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u92 (R u90 Z1434 90) 92),(R Z5391 u86 86),(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨(R u49 Z2595 49),(R Z6808 u89 89),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3517⟩,⟨⟨Z562,Z4915,Z562,Z562⟩,⟨(R Z1763 u102 102),Z5751,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2806,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2806,Z2806⟩,Z3756⟩,⟨⟨(R u79 Z757 79),Z5044,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2093,(R Z6058 u94 94),Z2093,Z2093⟩,⟨(R u127 Z3057 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4060 u86 86)⟩⟩,⟨⟨⟨Z146,Z4338,Z146,Z146⟩,⟨Z1093,(R Z5278 u102 102),Z1093,Z1093⟩,⟨(R u48 Z2364 48),Z6570,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z331 79),(R Z4735 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1497 u94 94),(R Z5455 u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2647,(R Z6899 u74 74),Z2647,Z2647⟩,Z3575⟩,⟨⟨(R u79 Z646 79),(R Z4940 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1860 100),(R Z5816 u102 102),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2859,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2859,Z2859⟩,Z3817⟩,⟨⟨(R u79 Z792 79),(R Z5077 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z2137 44),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u63 Z3140 63),Z7486,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4180,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5141,Z935,Z935⟩,⟨Z2235,(R Z6198 u82 82),Z2235,Z2235⟩,⟨(R Z3203 u58 58),(R (R Z7533 u24 24) u88 88),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z194,Z4492,Z194,Z194⟩,⟨(R Z1180 u88 88),Z5312,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u113 Z2525 113),(R (R Z6731 u74 74) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3378⟩,⟨⟨(R u1 Z414 1),(R (R Z4790 u86 86) u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5678 u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z6950 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3641⟩,⟨⟨Z697,Z4996,Z697,Z697⟩,⟨Z1933,Z5872,Z1933,Z1933⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R (R (R Z7202 u24 24) u82 82) u88 88) u89 89),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4244,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z986,Z5176,Z986,Z986⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R (R Z6350 u24 24) u88 88) u89 89),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3251 127),(R Z7689 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z249,Z4548,Z249,Z249⟩,⟨(R Z1393 u89 89),(R Z5366 u86 86),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u49 Z2542 49),(R Z6782 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3464⟩,⟨⟨(R u15 Z519 15),Z4877,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5731,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2774,Z6998,Z2774,Z2774⟩,Z3697⟩,⟨⟨(R u79 Z743 79),(R Z5026 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z2006 104),Z6006,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u122 (R u90 Z3009 90) 122),(R Z7255 u82 82),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩,Z4024⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4294 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1069,(R Z5206 u86 86),Z1069,Z1069⟩,⟨Z2348,(R Z6418 u89 89),Z2348,Z2348⟩,⟨(R u63 Z3269 63),Z7764,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4664,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u92 Z1439 92),(R Z5400 u86 86),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u49 Z2609 49),(R Z6837 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3525⟩,⟨⟨(R u44 Z580 44),Z4920,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1789 u36 36),(R Z5796 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2815 63),(R (R Z7047 u74 74) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3761⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5049,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z2108,Z6070,Z2108,Z2108⟩,⟨Z3068,Z7354,Z3068,Z3068⟩,Z4074⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4358,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1099 u24 24),(R Z5283 u102 102),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2384,Z6596,Z2384,Z2384⟩,Z3320⟩,⟨⟨(R u79 Z343 79),Z4745,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1508,(R Z5474 u102 102),Z1508,Z1508⟩,⟨(R Z2671 u36 36),(R Z6908 u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3589⟩,⟨⟨(R u79 Z657 79),(R Z4945 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1873,Z5822,Z1873,Z1873⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7128 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3830⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5082 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2145,(R Z6132 u74 74),Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R (R (R Z7497 u24 24) u88 88) u89 89),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4188,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z949,Z5146,Z949,Z949⟩,⟨(R Z2240 u108 108),(R Z6212 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u122 Z3215 122),(R (R Z7543 u24 24) u88 88),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4517 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,(R Z5319 u86 86),Z1254,Z1254⟩,⟨(R u113 Z2529 113),(R Z6742 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3397⟩,⟨⟨(R u65 Z447 65),(R Z4797 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1627 u24 24) u28 28),Z5696,(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2733 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3651⟩,⟨⟨(R Z719 u74 74),(R Z5003 u102 102),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1943,(R Z5962 u82 82),Z1943,Z1943⟩,⟨(R u122 Z2994 122),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4254 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1016 92),Z5186,(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R Z2318 u47 47),(R (R Z6364 u24 24) u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3255 127),(R Z7697 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z262,(R Z4596 u102 102),Z262,Z262⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5372 u86 86),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u49 Z2548 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3489⟩,⟨⟨(R u79 Z543 79),Z4892,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1729,Z5737,Z1729,Z1729⟩,⟨Z2781,Z7007,Z2781,Z2781⟩,Z3706⟩,⟨⟨(R u79 Z747 79),Z5030,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6018,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z3018,(R Z7288 u82 82),Z3018,Z3018⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4308 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1074 u86 86),Z5256,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u48 Z2352 48),(R Z6496 u94 94),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3273 63),Z7806,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4684,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1454,(R Z5406 u86 86),Z1454,Z1454⟩,⟨(R u113 Z2623 113),Z6846,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3536⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z4928 u102 102),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1817,(R Z5801 u102 102),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z7080 u74 74),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3765⟩,⟨⟨(R u15 Z766 15),Z5056,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2116,Z6088,Z2116,Z2116⟩,⟨(R u92 Z3106 92),(R (R Z7402 u24 24) u88 88),(R u92 Z3106 92),(R u92 Z3106 92)⟩,(R Z4086 u102 102)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4422,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1141,Z5292,Z1141,Z1141⟩,⟨(R (R Z2398 u102 102) u112 112),Z6660,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3325⟩,⟨⟨(R Z374 u24 24),Z4757,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1515,Z5489,Z1515,Z1515⟩,⟨(R u100 Z2683 100),(R Z6914 u82 82),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3613⟩,⟨⟨Z669,(R Z4950 u86 86),Z669,Z669⟩,⟨Z1911,Z5840,Z1911,Z1911⟩,⟨(R u104 Z2891 104),(R Z7134 u74 74),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3854⟩,⟨⟨Z876,(R Z5087 u86 86),Z876,Z876⟩,⟨Z2154,(R Z6146 u74 74),Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4192 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z965,(R Z5159 u102 102),Z965,Z965⟩,⟨(R u44 Z2246 44),Z6256,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u63 Z3234 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4524,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R Z5350 u86 86),Z1341,Z1341⟩,⟨(R u113 Z2533 113),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3418⟩,⟨⟨(R Z480 u26 26),Z4848,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1631 u24 24) u28 28),(R Z5719 u102 102),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2745 113),(R Z6984 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3671⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5007,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1950 u40 40),(R (R Z5974 u24 24) u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u122 (R u90 Z3001 90) 122),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4272 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R Z5196 u86 86),Z1031,Z1031⟩,⟨Z2330,(R (R Z6386 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u127 Z3260 127),(R Z7719 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z270,(R Z4620 u102 102),Z270,Z270⟩,⟨(R u92 Z1430 92),(R (R Z5385 u86 86) u102 102),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z6800 u24 24) u88 88),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3496⟩,⟨⟨(R u79 Z551 79),Z4909,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1737,Z5742,Z1737,Z1737⟩,⟨(R (R Z2802 u86 86) u102 102),Z7025,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3735⟩,⟨⟨(R u79 Z751 79),Z5039,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6042,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3045 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4052⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4322,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1083,Z5265,Z1083,Z1083⟩,⟨(R u48 Z2360 48),Z6536,(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z315 15),Z4704,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1471,(R Z5411 u86 86),Z1471,Z1471⟩,⟨(R u113 Z2634 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3553⟩,⟨⟨(R u15 Z630 15),Z4935,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5809 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩,⟨⟨(R u79 Z786 79),Z5066,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2133,(R (R Z6102 u74 74) u82 82),Z2133,Z2133⟩,⟨Z3124,(R (R Z7409 u24 24) u88 88),Z3124,Z3124⟩,Z4098⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4460,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1153 u24 24),Z5298,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6714 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3335⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4768 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1522 u26 26),Z5497,(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u100 Z2690 100),Z6922,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3617⟩,⟨⟨Z688,Z4959,Z688,Z688⟩,⟨(R Z1919 u102 102),Z5851,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2907 u88 88),(R Z7159 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3866⟩,⟨⟨Z887,(R Z5118 u102 102),Z887,Z887⟩,⟨(R u122 Z2179 122),(R Z6172 u82 82),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3186,(R (R (R Z7519 u24 24) u88 88) u94 94),Z3186,Z3186⟩,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4164,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,Z5137,Z925,Z925⟩,⟨(R u44 Z2197 44),(R (R Z6184 u82 82) u89 89),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3200 u58 58),(R (R Z7528 u24 24) u88 88),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u100 Z186 100),Z4472,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1176 u88 88),Z5306,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u49 Z2515 49),Z6723,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3357⟩,⟨⟨(R u104 Z397 104),(R Z4784 u86 86),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5656,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2706 49),Z6942,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3633⟩,⟨⟨Z694,Z4991,Z694,Z694⟩,⟨Z1930,Z5861,Z1930,Z1930⟩,⟨(R Z2935 u58 58),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z2935 u58 58),(R Z2935 u58 58)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4210,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,Z5172,Z973,Z973⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6318,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨(R u127 Z3248 127),(R (R Z7584 u89 89) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4542,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1366 u28 28),(R Z5362 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u113 Z2538 113),Z6764,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨(R Z485 u26 26),(R Z4869 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5725,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,Z6993,Z2768,Z2768⟩,Z3684⟩,⟨⟨(R u15 Z738 15),(R Z5022 u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5996,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u122 (R u90 Z3006 90) 122),(R Z7249 u82 82),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩,Z4002⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),(R Z4288 u86 86),(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1049,(R Z5202 u86 86),Z1049,Z1049⟩,⟨Z2344,(R (R Z6396 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3266 63),Z7739,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z295 u102 102),Z4652,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5394 u86 86),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u49 Z2596 49),(R Z6814 u89 89),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3521⟩,⟨⟨Z565,Z4916,Z565,Z565⟩,⟨Z1765,Z5752,Z1765,Z1765⟩,⟨(R u63 Z2808 63),(R (R Z7043 u74 74) u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3758⟩,⟨⟨(R u15 Z759 15),Z5045,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2102,Z6062,Z2102,Z2102⟩,⟨(R u127 Z3061 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4062⟩⟩,⟨⟨⟨Z147,Z4344,Z147,Z147⟩,⟨Z1094,(R Z5279 u102 102),Z1094,Z1094⟩,⟨Z2368,Z6578,Z2368,Z2368⟩,Z3317⟩,⟨⟨(R u79 Z334 79),Z4740,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1502,Z5457,Z1502,Z1502⟩,⟨Z2665,(R Z6901 u82 82),Z2665,Z2665⟩,Z3577⟩,⟨⟨(R u79 Z647 79),(R Z4941 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5817,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R Z2880 u40 40),(R (R (R Z7093 u24 24) u74 74) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3823⟩,⟨⟨Z811,(R (R Z5079 u86 86) u102 102),Z811,Z811⟩,⟨(R u44 Z2138 44),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3151 127),(R (R (R (R Z7490 u24 24) u88 88) u89 89) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4182,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z5142,Z940,Z940⟩,⟨(R Z2236 u108 108),(R Z6200 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u122 Z3208 122),(R (R Z7536 u24 24) u88 88),(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u1 Z200 1),Z4494,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R Z5315 u86 86),Z1181,Z1181⟩,⟨(R u113 Z2526 113),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3380⟩,⟨⟨(R u1 Z415 1),(R Z4791 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5679 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3642⟩,⟨⟨Z706,Z4999,Z706,Z706⟩,⟨Z1934,Z5954,Z1934,Z1934⟩,⟨(R u113 Z2952 113),(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4246,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z995 u24 24) u28 28),Z5177,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2295,(R (R (R Z6358 u24 24) u88 88) u94 94),Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z7691 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z251,Z4550,Z251,Z251⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5367 u86 86),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u49 Z2544 49),Z6783,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3465⟩,⟨⟨(R u15 Z524 15),Z4883,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5732,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2775,Z6999,Z2775,Z2775⟩,Z3699⟩,⟨⟨(R u79 Z744 79),(R Z5027 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z2007 104),Z6008,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z7268 u82 82),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4302 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u86 86),(R Z5207 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u48 Z2349 48),(R Z6426 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7766,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4668,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u92 Z1440 92),(R Z5401 u86 86),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u49 Z2610 49),Z6840,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3527⟩,⟨⟨(R Z586 u28 28),(R Z4921 u86 86),(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R u100 Z1796 100),(R Z5797 u102 102),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2826 63),(R (R Z7051 u74 74) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3762⟩,⟨⟨(R u15 Z763 15),Z5050,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2110,Z6078,Z2110,Z2110⟩,⟨Z3071,Z7360,Z3071,Z3071⟩,Z4078⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4362,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1100 u24 24),(R Z5284 u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2393,Z6616,Z2393,Z2393⟩,Z3321⟩,⟨⟨(R u79 Z344 79),Z4749,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1509,Z5481,Z1509,Z1509⟩,⟨Z2678,(R Z6909 u82 82),Z2678,Z2678⟩,Z3596⟩,⟨⟨(R u79 Z658 79),(R Z4946 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1875,Z5826,Z1875,Z1875⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7129 u74 74),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3831⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5083 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2147 44),(R Z6134 u74 74),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u127 Z3162 127),(R (R (R Z7498 u24 24) u88 88) u89 89),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4189 u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z950,Z5147,Z950,Z950⟩,⟨Z2241,(R Z6222 u82 82),Z2241,Z2241⟩,⟨(R u122 Z3220 122),(R (R Z7544 u24 24) u88 88),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4518 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1256 u26 26),(R Z5320 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2530 113),(R Z6744 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3399⟩,⟨⟨(R u65 Z450 65),(R Z4798 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1628 u24 24) u28 28),Z5707,(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2738 113),(R (R Z6957 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5004,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1944,(R Z5964 u82 82),Z1944,Z1944⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩,Z3915⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4262 u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5191,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2319 u47 47),(R (R Z6368 u24 24) u88 88),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3256 127),(R Z7706 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z263,(R Z4600 u102 102),Z263,Z263⟩,⟨(R u92 Z1425 92),(R (R Z5382 u86 86) u102 102),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2551 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3491⟩,⟨⟨(R u79 Z544 79),Z4904,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1734 u36 36),Z5738,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2790,Z7010,Z2790,Z2790⟩,Z3719⟩,⟨⟨(R u79 Z748 79),Z5034,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6030 u74 74),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u63 Z3024 63),(R Z7290 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4049⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4310 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R Z5259 u102 102),Z1075,Z1075⟩,⟨Z2357,(R Z6500 u94 94),Z2357,Z2357⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7813,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4686,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1464,(R Z5407 u86 86),Z1464,Z1464⟩,⟨(R u113 Z2624 113),Z6860,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3540⟩,⟨⟨Z618,Z4930,Z618,Z618⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5802 u102 102),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5057 u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2121,Z6090,Z2121,Z2121⟩,⟨(R u122 (R u92 Z3110 92) 122),(R (R Z7405 u24 24) u88 88),(R u122 (R u92 Z3110 92) 122),(R u122 (R u92 Z3110 92) 122)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨Z175,Z4426,Z175,Z175⟩,⟨Z1142,Z5295,Z1142,Z1142⟩,⟨(R (R Z2400 u102 102) u112 112),Z6662,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,Z3326⟩,⟨⟨(R Z375 u40 40),(R Z4759 u102 102),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1516,Z5491,Z1516,Z1516⟩,⟨(R u100 Z2685 100),(R Z6915 u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3614⟩,⟨⟨Z671,(R Z4951 u86 86),Z671,Z671⟩,⟨Z1912,Z5841,Z1912,Z1912⟩,⟨(R u104 Z2897 104),(R Z7135 u74 74),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3860⟩,⟨⟨Z877,(R Z5093 u102 102),Z877,Z877⟩,⟨Z2167,(R Z6148 u74 74),Z2167,Z2167⟩,⟨(R u127 Z3166 127),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4194,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z966,(R Z5160 u102 102),Z966,Z966⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6260,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨(R u63 Z3237 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z232 65),Z4528,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1355,(R Z5352 u86 86),Z1355,Z1355⟩,⟨(R u113 Z2534 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3420⟩,⟨⟨Z481,(R Z4850 u102 102),Z481,Z481⟩,⟨(R (R Z1656 u88 88) u94 94),(R Z5720 u102 102),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨Z2753,(R Z6986 u94 94),Z2753,Z2753⟩,Z3672⟩,⟨⟨(R u15 Z726 15),Z5009,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1977,(R (R Z5976 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u122 Z3002 122),(R (R Z7238 u82 82) u94 94),(R u122 Z3002 122),(R u122 Z3002 122)⟩,Z3982⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4278 u86 86) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z5197 u86 86),Z1032,Z1032⟩,⟨Z2338,(R (R Z6388 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3261 127),(R Z7721 u94 94),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z272,Z4624,Z272,Z272⟩,⟨(R u92 (R u90 Z1431 90) 92),(R (R Z5387 u86 86) u102 102),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2573 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3498⟩,⟨⟨(R u79 Z555 79),Z4910,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1752 100),Z5745,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7032,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3738⟩,⟨⟨(R u79 Z752 79),Z5040,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2083,(R (R Z6046 u24 24) u88 88),Z2083,Z2083⟩,⟨(R u127 Z3049 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4326,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1084,Z5266,Z1084,Z1084⟩,⟨(R u48 Z2361 48),Z6540,(R u48 Z2361 48),(R u48 Z2361 48)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z318 15),Z4706,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1494 u89 89) u94 94),(R Z5415 u86 86),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u113 Z2635 113),(R Z6891 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3557⟩,⟨⟨(R u15 Z634 15),Z4936,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5810 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u127 Z2850 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3799⟩,⟨⟨(R u79 Z787 79),Z5067,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2134,(R (R Z6104 u74 74) u82 82),Z2134,Z2134⟩,⟨(R u63 Z3127 63),(R Z7440 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4100⟩⟩,⟨⟨⟨Z181,Z4464,Z181,Z181⟩,⟨(R Z1154 u24 24),Z5300,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6716,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,Z3341⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4775 u102 102),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1525 u26 26),Z5508,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u100 Z2692 100),Z6930,(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3618⟩,⟨⟨Z689,Z4964,Z689,Z689⟩,⟨(R Z1920 u102 102),Z5852,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2912,(R Z7161 u74 74),Z2912,Z2912⟩,Z3868⟩,⟨⟨(R Z888 u26 26),Z5127,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6174 u82 82),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3192,(R (R (R Z7520 u24 24) u88 88) u94 94),Z3192,Z3192⟩,Z4148⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4168,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z926,(R Z5139 u102 102),Z926,Z926⟩,⟨(R Z2215 u47 47),(R (R Z6190 u82 82) u94 94),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3201,(R (R Z7529 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u100 Z187 100),(R Z4478 u102 102),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1177 u88 88),Z5310,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u49 Z2522 49),Z6728,(R u49 Z2522 49),(R u49 Z2522 49)⟩,Z3359⟩,⟨⟨(R Z400 u88 88),(R Z4787 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5661,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2707 49),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3635⟩,⟨⟨Z695,(R Z4993 u102 102),Z695,Z695⟩,⟨Z1931,Z5862,Z1931,Z1931⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4232,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z974,Z5173,Z974,Z974⟩,⟨(R u44 Z2258 44),Z6326,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3249 127),(R Z7591 u89 89),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z244,Z4544,Z244,Z244⟩,⟨(R u92 Z1375 92),(R (R Z5364 u86 86) u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u113 Z2539 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3458⟩,⟨⟨Z512,(R Z4870 u102 102),Z512,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5726,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2769,Z6995,Z2769,Z2769⟩,Z3686⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z5023 u102 102),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5998,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z7253 u82 82),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4290 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1063,(R Z5203 u86 86),Z1063,Z1063⟩,⟨Z2345,(R Z6414 u89 89),Z2345,Z2345⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7742,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4656,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R Z5395 u86 86),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨(R u49 Z2597 49),(R Z6816 u89 89),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3522⟩,⟨⟨(R u44 Z574 44),Z4918,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1786 u36 36),(R Z5789 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u63 Z2811 63),(R (R Z7044 u74 74) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3759⟩,⟨⟨(R u15 Z760 15),Z5046,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2105,Z6066,Z2105,Z2105⟩,⟨(R u127 Z3062 127),(R Z7349 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4064⟩⟩,⟨⟨⟨Z158,Z4348,Z158,Z158⟩,⟨Z1095,(R Z5280 u102 102),Z1095,Z1095⟩,⟨Z2380,Z6580,Z2380,Z2380⟩,Z3318⟩,⟨⟨(R u79 Z340 79),(R Z4742 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1503,Z5462,Z1503,Z1503⟩,⟨(R Z2668 u36 36),(R (R (R Z6903 u24 24) u82 82) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3578⟩,⟨⟨(R u79 Z648 79),(R (R Z4943 u86 86) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5820,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2881 u24 24),(R (R Z7097 u74 74) u89 89),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3826⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5080 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 Z2140 44),(R (R Z6118 u74 74) u89 89),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3152 127),(R (R (R Z7491 u24 24) u88 88) u89 89),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4184,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z5143,Z941,Z941⟩,⟨(R Z2237 u108 108),(R Z6202 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u122 Z3209 122),(R (R Z7537 u24 24) u88 88),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u1 Z201 1),Z4502,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1247,(R Z5316 u86 86),Z1247,Z1247⟩,⟨(R u113 Z2527 113),(R Z6738 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3392⟩,⟨⟨(R u1 Z423 1),(R Z4792 u86 86),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5690,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R (R Z6953 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3644⟩,⟨⟨Z712,Z5000,Z712,Z712⟩,⟨Z1941,(R Z5958 u74 74),Z1941,Z1941⟩,⟨(R u113 Z2955 113),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4248,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1004 92),Z5178,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2300,(R (R Z6361 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u127 Z3253 127),(R Z7693 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z258,Z4552,Z258,Z258⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5370 u86 86),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u49 Z2545 49),Z6791,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3467⟩,⟨⟨(R u15 Z531 15),Z4886,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5735,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2776,Z7001,Z2776,Z2776⟩,Z3703⟩,⟨⟨(R u79 Z745 79),(R Z5028 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 Z2009 104),Z6014,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u122 (R u90 Z3011 90) 122),(R Z7270 u82 82),(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4304 u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1071 u86 86),Z5247,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u48 Z2350 48),(R Z6428 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3271 63),Z7774,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z300,Z4672,Z300,Z300⟩,⟨(R u92 Z1445 92),(R Z5402 u86 86),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u113 Z2621 113),Z6842,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3528⟩,⟨⟨(R u92 Z599 92),Z4925,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u100 Z1799 100),(R Z5799 u102 102),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2834 127),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3763⟩,⟨⟨(R u15 Z764 15),Z5054,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2112,Z6080,Z2112,Z2112⟩,⟨(R (R Z3093 u28 28) u58 58),(R (R (R Z7400 u24 24) u88 88) u94 94),(R (R Z3093 u28 28) u58 58),(R (R Z3093 u28 28) u58 58)⟩,Z4080⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4364,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1102 u24 24),Z5285,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R (R Z2395 u102 102) u112 112),Z6624,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,Z3323⟩,⟨⟨(R u79 Z346 79),Z4751,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1510,Z5486,Z1510,Z1510⟩,⟨(R u100 Z2679 100),(R Z6911 u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3598⟩,⟨⟨(R u79 Z659 79),(R Z4947 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1896,Z5837,Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7131 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3832⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5085 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2149 44),(R Z6136 u74 74),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u127 Z3163 127),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4190 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R Z5157 u102 102),Z960,Z960⟩,⟨(R u48 (R u44 Z2243 44) 48),(R (R Z6238 u24 24) u88 88),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨(R Z3227 u94 94),(R (R Z7553 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4519 u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R Z5325 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2531 113),(R Z6748 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3412⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4806,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1629 u28 28),(R Z5717 u102 102),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2739 113),(R Z6982 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3668⟩,⟨⟨(R Z721 u94 94),Z5005,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1946 u40 40),Z5968,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u122 Z2997 122),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩,Z3974⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨Z2326,(R (R Z6372 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u127 Z3257 127),(R Z7708 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z267,(R Z4616 u102 102),Z267,Z267⟩,⟨(R u92 Z1426 92),(R (R Z5383 u86 86) u102 102),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u113 Z2568 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3493⟩,⟨⟨(R u79 Z545 79),(R Z4905 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1735 u36 36),Z5740,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2800 u102 102),Z7012,(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3725⟩,⟨⟨(R u79 Z749 79),Z5036,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 Z2066 104),(R Z6034 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u63 Z3025 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4050⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4312 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1081,Z5261,Z1081,Z1081⟩,⟨Z2358,(R Z6512 u94 94),Z2358,Z2358⟩,⟨(R u127 Z3291 127),Z7815,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4688,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1465,(R Z5409 u86 86),Z1465,Z1465⟩,⟨(R u113 Z2632 113),Z6861,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3542⟩,⟨⟨(R u15 Z621 15),Z4931,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1847 100),(R Z5804 u102 102),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u127 Z2846 127),(R (R (R (R Z7084 u24 24) u74 74) u88 88) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z5062,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2130,Z6094,Z2130,Z2130⟩,⟨(R u122 (R u92 Z3112 92) 122),(R (R Z7407 u24 24) u88 88),(R u122 (R u92 Z3112 92) 122),(R u122 (R u92 Z3112 92) 122)⟩,Z4092⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4440,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1150 u24 24),Z5296,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6668,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3327⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4761,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1520,Z5492,Z1520,Z1520⟩,⟨Z2686,Z6917,Z2686,Z2686⟩,Z3615⟩,⟨⟨Z677,Z4955,Z677,Z677⟩,⟨Z1917,Z5842,Z1917,Z1917⟩,⟨(R u104 Z2899 104),(R Z7148 u74 74),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3861⟩,⟨⟨(R Z885 u26 26),Z5094,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u122 Z2168 122),(R Z6158 u74 74),(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3175,(R (R (R Z7516 u24 24) u88 88) u94 94),Z3175,Z3175⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4202,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R Z5162 u102 102),Z967,Z967⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6272,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨(R u63 Z3238 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4530,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1356,(R (R Z5354 u86 86) u102 102),Z1356,Z1356⟩,⟨(R u113 Z2535 113),(R Z6754 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3434⟩,⟨⟨(R Z482 u26 26),Z4853,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1659,(R Z5722 u102 102),Z1659,Z1659⟩,⟨Z2756,(R Z6988 u94 94),Z2756,Z2756⟩,Z3675⟩,⟨⟨(R u15 Z728 15),Z5010,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1990,(R Z5978 u89 89),Z1990,Z1990⟩,⟨(R u122 Z3003 122),(R (R Z7240 u82 82) u94 94),(R u122 Z3003 122),(R u122 Z3003 122)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4280 u86 86) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1045,(R (R Z5199 u86 86) u102 102),Z1045,Z1045⟩,⟨Z2339,(R (R Z6390 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u127 Z3263 127),(R Z7727 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z275,Z4628,Z275,Z275⟩,⟨(R u92 (R u90 Z1432 90) 92),(R (R Z5388 u86 86) u102 102),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R (R Z6803 u24 24) u88 88),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3506⟩,⟨⟨(R u79 Z556 79),(R Z4912 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u100 Z1753 100),Z5746,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7034,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3739⟩,⟨⟨(R u79 Z753 79),Z5041,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2089,(R (R Z6048 u24 24) u88 88),Z2089,Z2089⟩,⟨(R u127 Z3050 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4056⟩⟩,⟨⟨⟨Z139,Z4328,Z139,Z139⟩,⟨Z1085,Z5267,Z1085,Z1085⟩,⟨(R u48 Z2362 48),Z6548,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z320 15),Z4724,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z5416 u86 86),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u113 Z2636 113),(R Z6893 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3559⟩,⟨⟨Z643,(R Z4937 u86 86),Z643,Z643⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5814 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u127 Z2852 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3800⟩,⟨⟨(R u79 Z789 79),Z5071,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2135,(R Z6108 u74 74),Z2135,Z2135⟩,⟨(R u63 Z3128 63),Z7477,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4104⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4466,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1168,Z5301,Z1168,Z1168⟩,⟨(R u49 Z2509 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3351⟩,⟨⟨(R u104 Z383 104),Z4781,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1553,(R Z5599 u102 102),Z1553,Z1553⟩,⟨(R u100 Z2693 100),(R (R Z6932 u24 24) u88 88),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3619⟩,⟨⟨Z690,Z4965,Z690,Z690⟩,⟨(R Z1922 u102 102),Z5855,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2927 49),(R Z7168 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3873⟩,⟨⟨(R Z889 u26 26),(R Z5129 u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2189,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2189,Z2189⟩,⟨Z3197,(R (R Z7522 u24 24) u88 88),Z3197,Z3197⟩,(R Z4154 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4178,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z934,Z5140,Z934,Z934⟩,⟨Z2229,(R Z6196 u82 82),Z2229,Z2229⟩,⟨(R Z3202 u58 58),(R (R Z7531 u24 24) u88 88),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z188,Z4488,Z188,Z188⟩,⟨(R Z1179 u88 88),Z5311,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u49 Z2524 49),Z6729,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3375⟩,⟨⟨Z406,(R Z4788 u86 86),Z406,Z406⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5662,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2717 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3639⟩,⟨⟨Z696,Z4995,Z696,Z696⟩,⟨Z1932,Z5868,Z1932,Z1932⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7198 u82 82),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z3879⟩⟩,⟨⟨⟨Z35,Z4242,Z35,Z35⟩,⟨Z980,Z5175,Z980,Z980⟩,⟨(R u48 (R u44 Z2261 44) 48),Z6338,(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨(R u127 Z3250 127),(R Z7688 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z247,Z4546,Z247,Z247⟩,⟨(R u92 Z1376 92),(R Z5365 u86 86),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2540 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3460⟩,⟨⟨(R u15 Z518 15),(R Z4874 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5730,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2773,Z6997,Z2773,Z2773⟩,Z3688⟩,⟨⟨(R u79 Z742 79),(R Z5024 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 Z2004 104),Z6000,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u122 Z3008 122),(R Z7254 u82 82),(R u122 Z3008 122),(R u122 Z3008 122)⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4292 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1064,(R Z5205 u86 86),Z1064,Z1064⟩,⟨Z2347,(R Z6416 u89 89),Z2347,Z2347⟩,⟨(R u63 Z3268 63),Z7757,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4662,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u92 Z1438 92),(R Z5397 u86 86),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u49 Z2598 49),(R Z6835 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3524⟩,⟨⟨(R u44 Z578 44),Z4919,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R Z1788 u36 36),(R Z5795 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2814 63),(R (R Z7045 u74 74) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3760⟩,⟨⟨(R u15 Z761 15),Z5048,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2107,Z6068,Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z7353,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4072⟩⟩,⟨⟨⟨Z162,Z4350,Z162,Z162⟩,⟨Z1096,(R Z5282 u102 102),Z1096,Z1096⟩,⟨Z2381,Z6590,Z2381,Z2381⟩,Z3319⟩,⟨⟨(R u79 Z341 79),Z4744,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1504,Z5463,Z1504,Z1504⟩,⟨(R Z2670 u36 36),(R Z6907 u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3579⟩,⟨⟨(R u79 Z656 79),(R Z4944 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1871,Z5821,Z1871,Z1871⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7124 u74 74) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5081 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2143,(R (R Z6128 u74 74) u94 94),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R (R (R Z7495 u24 24) u88 88) u89 89),(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4186,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z948,Z5145,Z948,Z948⟩,⟨(R Z2238 u108 108),(R Z6210 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u122 Z3214 122),(R (R Z7542 u24 24) u88 88),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u1 Z211 1),Z4508,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1248,(R (R Z5318 u86 86) u102 102),Z1248,Z1248⟩,⟨(R u113 Z2528 113),(R Z6740 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3395⟩,⟨⟨(R u1 Z426 1),(R Z4796 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1606,Z5691,Z1606,Z1606⟩,⟨(R u113 Z2732 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3647⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5001,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1942,(R Z5960 u74 74),Z1942,Z1942⟩,⟨(R u122 Z2992 122),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4250,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1005 92),Z5180,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R Z2317 u47 47),(R (R Z6362 u24 24) u88 88),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3254 127),(R Z7695 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z261,(R Z4594 u102 102),Z261,Z261⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5371 u86 86),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u49 Z2547 49),(R (R (R Z6793 u24 24) u88 88) u89 89),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3488⟩,⟨⟨(R u79 Z539 79),Z4889,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1712,Z5736,Z1712,Z1712⟩,⟨Z2778,Z7006,Z2778,Z2778⟩,Z3704⟩,⟨⟨(R u79 Z746 79),Z5029,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2029,Z6016,Z2029,Z2029⟩,⟨(R u122 Z3012 122),(R Z7287 u82 82),(R u122 Z3012 122),(R u122 Z3012 122)⟩,Z4044⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4306 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1072 u86 86),Z5255,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u48 Z2351 48),(R Z6438 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7794,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z302 15),Z4676,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1452,(R Z5405 u86 86),Z1452,Z1452⟩,⟨(R u113 Z2622 113),Z6844,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3531⟩,⟨⟨(R u92 Z608 92),Z4926,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u100 Z1800 100),(R Z5800 u102 102),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2837 127),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3764⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5055,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z2115,Z6086,Z2115,Z2115⟩,⟨(R u122 (R u92 Z3101 92) 122),(R (R Z7401 u24 24) u88 88),(R u122 (R u92 Z3101 92) 122),(R u122 (R u92 Z3101 92) 122)⟩,(R Z4085 u102 102)⟩⟩,⟨⟨⟨Z173,Z4366,Z173,Z173⟩,⟨Z1129,Z5291,Z1129,Z1129⟩,⟨(R (R Z2396 u102 102) u112 112),Z6658,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,Z3324⟩,⟨⟨Z353,(R Z4752 u86 86),Z353,Z353⟩,⟨Z1514,Z5488,Z1514,Z1514⟩,⟨Z2680,(R Z6913 u82 82),Z2680,Z2680⟩,Z3602⟩,⟨⟨(R u79 Z660 79),(R Z4949 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1897,Z5838,Z1897,Z1897⟩,⟨(R u104 Z2888 104),(R Z7133 u74 74),(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3837⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5086 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2151 44),(R Z6138 u74 74),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3164 127),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4191 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R Z5158 u102 102),Z964,Z964⟩,⟨(R u44 Z2245 44),(R (R Z6240 u24 24) u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3232 63),(R (R Z7554 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4520 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),(R Z5326 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2532 113),(R Z6749 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3417⟩,⟨⟨Z472,Z4838,Z472,Z472⟩,⟨(R Z1630 u24 24),(R Z5718 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),(R Z6983 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3670⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5006,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1948 u40 40),Z5970,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4270 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R Z5193 u86 86),Z1025,Z1025⟩,⟨Z2328,(R (R Z6380 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u127 Z3259 127),(R Z7710 u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z269,(R Z4618 u102 102),Z269,Z269⟩,⟨(R u92 Z1427 92),(R (R Z5384 u86 86) u102 102),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6798 u24 24) u88 88),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3495⟩,⟨⟨(R u79 Z550 79),Z4906,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1736 u36 36),Z5741,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2801 u86 86),Z7014,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3733⟩,⟨⟨(R u79 Z750 79),Z5037,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6040,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3037 63),(R (R (R Z7307 u24 24) u88 88) u89 89),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4051⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4318,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1082,Z5262,Z1082,Z1082⟩,⟨(R u48 Z2359 48),(R Z6522 u94 94),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3292 127),Z7840,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4692,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1470,(R Z5410 u86 86),Z1470,Z1470⟩,⟨(R u113 Z2633 113),Z6881,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3543⟩,⟨⟨(R u15 Z622 15),Z4934,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u100 Z1848 100),(R Z5805 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2847 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨(R u79 Z785 79),(R Z5064 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2131,Z6096,Z2131,Z2131⟩,⟨(R u92 Z3115 92),(R (R Z7408 u24 24) u88 88),(R u92 Z3115 92),(R u92 Z3115 92)⟩,Z4096⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4458,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R Z1151 u24 24),Z5297,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6713 u74 74),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3328⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4766,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1521 u26 26),Z5493,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u100 Z2689 100),(R (R Z6918 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3616⟩,⟨⟨Z683,(R Z4957 u102 102),Z683,Z683⟩,⟨(R Z1918 u102 102),Z5850,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u104 Z2902 104),(R Z7150 u74 74),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3864⟩,⟨⟨(R Z886 u26 26),Z5095,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u122 Z2170 122),(R Z6164 u74 74),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3177,(R (R (R Z7518 u24 24) u88 88) u94 94),Z3177,Z3177⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4204,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5163 u102 102),Z969,Z969⟩,⟨(R u44 Z2252 44),(R (R Z6294 u24 24) u88 88),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3241 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z237 65),Z4532,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1363 u28 28),(R Z5356 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u113 Z2536 113),(R Z6756 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3446⟩,⟨⟨(R Z483 u26 26),Z4857,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5723 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2765,(R Z6990 u94 94),Z2765,Z2765⟩,Z3680⟩,⟨⟨(R u15 Z732 15),Z5011,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5992,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z7244 u82 82) u94 94),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4282 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5200 u86 86),Z1046,Z1046⟩,⟨Z2342,(R (R Z6392 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3264,(R Z7728 u94 94),Z3264,Z3264⟩⟩,⟨⟨Z284,Z4644,Z284,Z284⟩,⟨(R u92 (R u90 Z1433 90) 92),(R (R Z5389 u86 86) u102 102),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2594,(R (R Z6804 u24 24) u88 88),Z2594,Z2594⟩,Z3510⟩,⟨⟨(R u79 Z557 79),Z4914,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1754 100),Z5750,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z7038 u74 74) u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3741⟩,⟨⟨(R u79 Z755 79),Z5042,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2090,(R Z6050 u89 89),Z2090,Z2090⟩,⟨(R u127 Z3056 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4058 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4334 u102 102),Z141,Z141⟩,⟨Z1086,(R Z5277 u102 102),Z1086,Z1086⟩,⟨(R u48 Z2363 48),Z6564,(R u48 Z2363 48),(R u48 Z2363 48)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z328 79),Z4732,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5417 u86 86),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2645,(R Z6898 u74 74),Z2645,Z2645⟩,Z3572⟩,⟨⟨(R u79 Z645 79),(R Z4939 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5815 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2855,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2855,Z2855⟩,Z3813⟩,⟨⟨(R u79 Z790 79),Z5072,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2136,(R Z6110 u74 74),Z2136,Z2136⟩,⟨(R u63 Z3137 63),Z7484,(R u63 Z3137 63),(R u63 Z3137 63)⟩,Z4110⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4468,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1171,Z5302,Z1171,Z1171⟩,⟨(R u49 Z2511 49),(R Z6720 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3352⟩,⟨⟨(R u104 Z392 104),Z4782,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5607,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2695,Z6937,Z2695,Z2695⟩,Z3620⟩,⟨⟨Z691,(R Z4982 u102 102),Z691,Z691⟩,⟨Z1923,Z5856,Z1923,Z1923⟩,⟨(R u49 Z2930 49),(R Z7170 u74 74),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3874⟩,⟨⟨Z917,Z5131,Z917,Z917⟩,⟨(R u44 Z2191 44),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3198 u58 58),(R (R Z7523 u24 24) u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩,(R Z4156 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24167 ok24167)
